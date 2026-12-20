"""Read and link pinned public inputs. No changes to theorem types or proof terms.

The two external problem files in the catalogue each have a placeholder.
They stay as given, apart from narrowing A194443's imports. The verifier
separately checks that neither placeholder is in the resulting proof.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import time
from email.utils import parsedate_to_datetime
from urllib.error import HTTPError, URLError
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PINS = json.loads((HERE/"pins.json").read_bytes())
ROW = "statements/oeis-a194443.lean"
TARGET = "statements/oeis-a194697.lean"
GUARD = "tools/oma_guard.lean"

IMPORTS = """import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Choose"""

PROOF_IMPORTS = "import Mathlib.Tactic.LinearCombination\nimport Mathlib.Tactic.Abel\n"
BLOCKED = re.compile(r"\b(?:unsafe|sorry|sorryAx|axiom|admit|native_decide|run_tac|macro|elab|"
                     r"implemented_by|extern|IO|run_meta|run_cmd|syntax|opaque)\b|#(?:eval|check)")


def validate(text, label):
    # This is only a source sanity check. Lean kernel replay is separate.
    plain = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    reject = BLOCKED.search(plain)
    if reject:
        raise ValueError(f"unexpected proof token {reject[0]} in {label}")


def download(url):
    """Respect Retry-After on rate limits and retry transient transfer errors."""
    for attempt in range(5):
        try:
            with urlopen(url, timeout=90) as response:
                return response.read().replace(b"\r\n", b"\n")
        except (URLError, TimeoutError, ConnectionError) as err:
            if attempt == 4:
                raise
            wait = 4 * 2**attempt
            if isinstance(err, HTTPError):
                if err.code not in (408, 429, 500, 502, 503, 504):
                    raise
                value = err.headers.get("Retry-After")
                if value:
                    delay = int(value) if value.isdecimal() else parsedate_to_datetime(value).timestamp()-time.time()
                    if delay > 600:
                        raise
                    wait = max(wait, 1+int(delay))
                elif err.code == 429:
                    wait = max(wait, 65)
            print("Transfer interrupted. Retrying in", wait, "seconds.", flush=True)
            time.sleep(wait)


def obtain(roots, fetch=False, only_local=False):
    """Search local roots (one or more checkouts) and optionally use pinned URLs."""
    raw = {}
    for entry in PINS["items"]:
        name = entry["name"]
        if only_local and name != TARGET:
            continue
        if not re.fullmatch(r"[A-Za-z0-9_/.-]+\.lean", name) or ".." in name or name[0]=="/":
            raise ValueError("invalid input path")
        data = None
        for folder in roots:
            path = folder/name
            if path.is_file():
                candidate = path.read_bytes().replace(b"\r\n", b"\n")
                if hashlib.sha256(candidate).hexdigest() == entry["sha256"]:
                    data = candidate
                    break
        if data is None and fetch:
            url = "https://raw.githubusercontent.com/" + PINS[entry["source"]] + "/" + name
            data = download(url)
            time.sleep(2)
        if data is None or hashlib.sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError("missing pinned input or hash mismatch: "+name)
        print("Input OK", name, flush=True)
        raw[name] = data.decode("utf-8")
    return raw


def modules(raw, only_local=False):
    """Map each Lean module name to its complete source in dependency order."""
    files = {"OMAStatements.S_oeis_a194697":raw[TARGET]}
    if only_local:
        return files
    if raw[ROW].count("import Mathlib\n") != 1:
        raise ValueError("unexpected import list")
    files["OMAStatements.S_oeis_a194443"] = raw[ROW].replace("import Mathlib\n", IMPORTS+"\n")
    proofs = sorted(s for s in raw if s.startswith("proofs/"))
    reductions = sorted((s for s in raw if s.startswith("reductions/")), key=lambda s:(len(s),s))
    if len(proofs)!=12 or len(reductions)!=6:
        raise ValueError("wrong dependency tree")
    nodes = {}
    leaves = []
    for path in reductions + sorted(proofs, key=lambda s:(len(s),s)):
        text = raw[path]
        validate(text, path)
        name = Path(path).stem
        if path in reductions:
            # Make the two previously file-private results accessible to DyadicBridge.
            if name.endswith(".R2"):
                for label in ("basic","wallDerived"):
                    old = "private lemma "+label+" "
                    if text.count(old) != 1:
                        raise ValueError("missing reduction lemma "+label)
                    text = text.replace(old, "lemma "+label+" ")
            sub = "R_"+name.replace("-","_").replace(".","_")
            files["OMAReductions."+sub] = text
            children = re.findall(r"(?m)^def (H\d+) : Prop", text)
            nodes[name] = ("OMA."+sub+".main", [name+"."+c for c in children])
        else:
            # All original leaves have the same solution name. Scope each
            # separately, including the absolute paths to its auxiliary lemmas.
            tag = "DyadicProof"+str(proofs.index(path)+1)
            pos = re.search(r"(?m)^import Mathlib\s*$", text)
            if not pos:
                raise ValueError("unexpected imports in "+path)
            block = text[:pos.end()]+"\nnamespace "+tag+"\n"
            block += text[pos.end():].replace("_root_.","_root_."+tag+".")+"\nend "+tag+"\n"
            files[tag] = block.replace("import Mathlib\n", PROOF_IMPORTS)
            leaves.append(tag)
            nodes[name] = (tag+".OMA.solution", [])

    def term(name):
        if name not in nodes:
            name += ".R1"
        decl, children = nodes[name]
        if children:
            return "("+decl+" "+" ".join(term(c) for c in children)+")"
        if not decl.startswith("DyadicProof"):
            raise ValueError("unexpected leaf")
        return decl

    combined = "\n".join("import "+k for k in leaves)+"\n\nnamespace DyadicImport\n"
    for label in ("H1", "H2"):
        combined += ("theorem "+label+" : OMA.R_oeis_a194443_R2."+label+" := "
                     + term("oeis-a194443.R2."+label)+"\n")
    combined += "\n#print axioms H1\n#print axioms H2\nend DyadicImport\n"
    files["DyadicImport"] = combined
    return files


INDEPENDENT = [
    "CornerGeometry", "CornerWall", "CornerSpeed", "CornerCharts", "CornerShell",
    "CornerTransfer", "CornerIndependence", "StairWitness", "SmallRows",
    "CornerOverlap", "CornerCrest", "CornerParity", "NarrowFace", "CornerLoss",
    "DyadicWindow", "DyadicMaximum", "NarrowTop", "NarrowPascal", "NarrowLimit"
]
FULL = INDEPENDENT + ["DyadicBridge", "Resolution"]


def local_sources(only_local=False):
    sources = {}
    for tag in (INDEPENDENT if only_local else FULL):
        text = (BASE/"lean"/(tag+".lean")).read_text(encoding="utf8")
        validate(text, tag)
        sources[tag] = text
    return sources


def audit_source(raw, only_local=False):
    if only_local:
        text = "".join("import "+m+"\n" for m in INDEPENDENT)
        keys = ["Shell.layers","Shell.first_loss","stair_layer","shorter_staircase",
                "stair_witness","small_four","small_eight","walk_exposed",
                "corner_unobstructed","narrow_unobstructed","shell_of_reset",
                "stabilization","prefix_iff","adaptive","strict_loss","width_formula",
                "lamp_full","odd_row","axial_row","dyadic_lower","reset_iff_upper",
                "from_counts","loss_from_row","from_row","from_eventual"]
        entries = ["ForkCorner."+t for t in keys]
    else:
        text = ("import Resolution\n"+raw[GUARD]
                +"\n#oma_guard proof OMA.solution @OMA.S_oeis_a194697.main\n")
        entries = re.findall(r"(?m)^#print axioms (\S+)$", (BASE/"lean/Resolution.lean").read_text(encoding="utf8"))
        entries += ["DyadicImport.H1","DyadicImport.H2","ForkCorner.width_formula"]
    text += "".join("#print axioms "+t+"\n" for t in entries)
    return text, entries
