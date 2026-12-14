# Proposed general target and matching OMA proof

The parent directory contains the standalone proof. Here the statement and proof are split for independent testing in the Left to Solve format. The proposed statement has the one placeholder required for a statement file. The proof has none. Each pair passed local static lint, strict compilation of the statement, compilation of the proof with a root-qualified target check, and Lean module replay. This was tested against the proposed target, while the official statement remains a special case.

[Submission and rationale](https://github.com/lefttosolve2/open-math-agents/issues/162214#issuecomment-7689097047)

In a Lean 4.33.1 project with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, run the following in this directory with the project's Lean environment active.

~~~sh
mkdir -p OMAStatements
cp statements/mo-94143.lean OMAStatements/S_mo_94143.lean
export LEAN_PATH=.:$LEAN_PATH
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o OMAStatements/S_mo_94143.olean OMAStatements/S_mo_94143.lean
cp proofs/mo-94143.lean Check94143.lean
printf '\nexample : type_of%% @_root_.OMA.S_mo_94143.main := _root_.OMA.solution\n#print axioms OMA.solution\n' >> Check94143.lean
lean -o Check94143.olean Check94143.lean
leanchecker -v Check94143
~~~
