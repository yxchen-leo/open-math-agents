"""Rebuild, replay and audit the A194697 proof in a fresh directory.

Python 3.10+, Lean 4.33.1. Pass --inputs (repeatable) for local copies
of the pinned source trees or --fetch for public files on GitHub.
A prebuilt compatible mathlib must be available via --fc or LEAN_PATH.
The initial OMA statements contain their original theorem placeholders.
Only catalogued definitions and the types of placeholders are needed.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from chambers import partition
from proof_inputs import audit_source, local_sources, modules, obtain


def audit(text, targets, local=False):
    if not local and "OMA guard: ok" not in text:
        raise RuntimeError("missing OMA guard verdict")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for entry in targets:
        if "'"+entry+"' does not depend on any axioms" in text:
            continue
        m = re.search("'"+re.escape(entry)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
        if not m or not {x.strip() for x in m[1].split(",")} <= allowed:
            raise RuntimeError("unexpected or missing dependencies: "+entry)


def environment(args):
    env = dict(os.environ)
    if args.lean_bin:
        env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env["PATH"]
    env["MIMALLOC_PURGE_DELAY"] = "0"
    env.setdefault("LEAN_NUM_THREADS","2")
    if args.fc:
        root = args.fc.resolve()
        deps = [d/".lake/build/lib/lean" for d in (root/".lake/packages").iterdir() if d.is_dir()]
        deps.append(root/".lake/build/lib/lean")
    else:
        deps = [Path(d).resolve() for d in env.get("LEAN_PATH","").split(os.pathsep) if d]

    def executable(name):
        ans = shutil.which(name, path=env["PATH"])
        if not ans:
            raise FileNotFoundError("missing executable "+name)
        return ans
    lean = executable("lean")
    checker = None if args.no_replay else executable("leanchecker")
    info = subprocess.check_output([lean,"--version"],env=env).decode().strip()
    if "version 4.33.1" not in info:
        raise RuntimeError("Expected Lean 4.33.1, got "+info)
    print(info,flush=True)
    return env,deps,lean,checker


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--inputs",type=Path,action="append",default=[],help="root containing pinned paths")
    p.add_argument("--fetch",action="store_true",help="fetch any missing sources")
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--fc",type=Path,help="root of a compatible built formal-conjectures environment")
    p.add_argument("--only-local",action="store_true",help="skip A194443, check the independent results including the conditional window")
    p.add_argument("--inputs-only",action="store_true",help="verify source hashes and generate modules only")
    p.add_argument("--no-replay",action="store_true",help="omit the extra leanchecker pass")
    p.add_argument("--verbose",action="store_true",help="print all external linter warnings")
    args = p.parse_args()
    raw = obtain(args.inputs,args.fetch,args.only_local)
    inputs = partition(modules(raw,args.only_local))
    proofs = local_sources(args.only_local)
    body,entries = audit_source(raw,args.only_local)
    all_sources = {**inputs,**proofs,"AuditCorner":body}
    print("Generated",len(inputs),"input modules and",len(proofs),"local modules",flush=True)
    if args.inputs_only:
        print("Sources checked. Lean not run.")
        return
    env,deps,lean,checker = environment(args)
    with tempfile.TemporaryDirectory(prefix="a194697-",dir=Path.cwd()) as name:
        wd = Path(name)
        env["LEAN_PATH"] = os.pathsep.join(map(str,[wd]+deps))

        def execute(cmd,tag,phase):
            print(phase,tag,flush=True)
            start = time.monotonic()
            result = subprocess.run(cmd,cwd=wd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            msg = result.stdout.decode("utf-8",errors="replace").replace(str(wd),"[build]").strip()
            if result.returncode or args.verbose or phase=="Build" and tag in ("AuditCorner","DyadicImport"):
                if msg:
                    print(msg,flush=True)
            if result.returncode:
                raise RuntimeError(phase+" failed for "+tag+" (exit "+str(result.returncode)+")")
            if tag in proofs and phase=="Build" and "warning:" in msg:
                raise RuntimeError("proof warning in "+tag+"\n"+msg)
            print("OK",tag,round(time.monotonic()-start,2),"s",flush=True)
            return msg

        for tag,text in all_sources.items():
            fn = wd/(tag.replace(".","/")+".lean")
            fn.parent.mkdir(parents=True,exist_ok=True)
            fn.write_bytes((text.strip("\r\n")+"\n").encode("utf8"))
            report = execute([lean,"-j2","-DElab.async=false","-R",str(wd),
                              "-o",str(fn.with_suffix(".olean")),str(fn)],tag,"Build")
            if tag == "AuditCorner":
                audit(report,entries,args.only_local)
        if checker:
            for tag in all_sources:
                execute([checker,"-v",tag],tag,"Replay")
    print("PASS",len(all_sources),"modules,",len(entries),"declarations,",
          "with replay" if checker else "without replay",
          "(independent part only)" if args.only_local else "(full linked proof)")


if __name__=="__main__":
    main()
