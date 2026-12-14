# Proposed general target and matching OMA proof

The parent directory contains the standalone proof. Here the statement and proof are split for independent testing in the Left to Solve format. The proposed statement has the one placeholder required for a statement file. The proof has none. Each pair passed local static lint, strict compilation of the statement, compilation of the proof with a root-qualified target check, and Lean module replay. This was tested against the proposed target, while the official statement remains a special case.

[Submission and rationale](https://github.com/lefttosolve2/open-math-agents/issues/292241)

In a Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, run the following in this directory with the project's Lean environment active.

~~~sh
mkdir -p OMAStatements
cp statements/mo-431996.lean OMAStatements/S_mo_431996.lean
export LEAN_PATH=.:$LEAN_PATH
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o OMAStatements/S_mo_431996.olean OMAStatements/S_mo_431996.lean
cp proofs/mo-431996.lean Check431996.lean
printf '\nexample : type_of%% @_root_.OMA.S_mo_431996.main := _root_.OMA.solution\n#print axioms OMA.solution\n' >> Check431996.lean
lean -o Check431996.olean Check431996.lean
leanchecker -v Check431996
~~~
