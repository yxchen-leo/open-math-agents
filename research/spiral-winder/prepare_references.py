"""Prepare isolated Lean inputs from byte-preserved upstream statements."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def get_inputs(out, oma):
    data = json.loads((HERE / "upstream.json").read_bytes())
    out.mkdir(parents=True, exist_ok=True)
    grouped = []
    results = {}
    for key, info in data["files"].items():
        if 'ref' not in info:
            continue
        raw = (oma / info["file"]).read_bytes().replace(b'\r\n', b'\n')
        if hashlib.sha256(raw).hexdigest() != info["sha256"]:
            raise ValueError("changed source " + key)
        blob = b"blob " + str(len(raw)).encode() + b"\0" + raw
        if hashlib.sha1(blob).hexdigest() != info["githubSHA1"]:
            raise ValueError("incorrect git object id " + key)
        name = info["ref"]
        # Keep geometry and the one different import list independent.
        # All other statements start with the identical Mathlib import.
        if name.startswith("Reference") or key == "mo-363011":
            (out / (name + ".lean")).write_bytes(raw)
            results[key] = name
        else:
            line, body = raw.split(b"\n", 1)
            if line != b"import Mathlib" or b"\nimport " in body:
                raise ValueError("unexpected import " + key)
            ns = b"OMA.S_" + key.replace("-", "_").encode()
            if b"namespace " + ns not in body or not body.rstrip().endswith(b"end " + ns):
                raise ValueError("unexpected namespace " + key)
            grouped.append(body)
            results[key] = "ReferenceTowers"
    (out / "ReferenceTowers.lean").write_bytes(b"import Mathlib\n" + b"\n".join(grouped))
    return results
