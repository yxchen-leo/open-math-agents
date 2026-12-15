# Reproducing the Lean proof for MO 147238

[LogSineProof.lean](../LogSineProof.lean) has Git blob `c0d885c5985e0524c83ef70eb00d67ad67f68a28`. It proves the [Left to Solve statement](https://lefttosolve.com/p/mo-147238) and two stronger results about algebraic coefficients and the zeta quotient. It imports the joint independence theorem and its inputs from [OpenAI's Lean development](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The proof has no parameters for these inputs.

## Versions and scope

I used Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and openai/math `0a7d702ba75db81ba09de7600adeefcd637588c1`. The transitive imports include 3773 OAI modules. The local build used the [attached source patch](openai-lean.patch) in 15 modules to reduce peak memory. It leaves the final joint theorem, the assembly of its inputs and their public statements intact.

The changes separate projection equations from larger proof terms, factor arguments through general lemmas, and make implicit carriers and comparisons explicit. Some intermediate signatures use definitionally equal abbreviations. In particular, the comparison of log de Rham actions is carried out first on general diagrams and then specialized. For `Geo.Deligne.MixedLog` the proof compares natural transformations component by component. In `Deep.Relative.Reflect` it compares the two descriptions of the tensor map over a general coefficient ring before specializing. In `Deep.Absolute.ComparisonProof` the proof identifies the two truncation maps and uses the corresponding vanishing and compatibility results from `PPOmegaAction`. In `Deep.Absolute.UnitComparison` the proof establishes functoriality of the logarithmic unit class on general log families and transports the comparison across equality of series before specializing. In `MumfordTate.M.MarkMarkerSpread` I compare the basis vectors in general charts, then apply the comparison to the base cell of the finite cube. Lean checked all altered modules with their original imports. I also applied the patch to fresh copies of the pinned files and compared the resulting sources byte for byte with the compiled inputs. This describes a build with local changes. I did not rerun the full development from an unmodified checkout.

The original files are from OpenAI, licensed under the [Apache License 2.0](OPENAI-LICENSE). The patch records changes by yxchen-leo with OpenAI Codex. Its SHA-256 is `5b07003c0f25141e6aeba69e0de820cf5b8632a5fca5a9d250192cbb0806f9e2`.

## Rebuild in a clean checkout

The following POSIX shell example assumes the current directory is this supplement, `math` points to a separate clean checkout of openai/math at the specified commit, and the pinned dependencies are installed. The two `git apply` commands modify that checkout only after the dry run succeeds. Use LF line endings. I compiled dependencies in dependency order with Lean on Windows. Lake can perform the same build on a machine with sufficient memory.

```sh
set -e
supplement="$PWD"
math=/path/to/openai/math
test "$(git -C "$math" rev-parse HEAD)" = "0a7d702ba75db81ba09de7600adeefcd637588c1"
test -z "$(git -C "$math" status --porcelain)"
git -C "$math" -c core.autocrlf=false apply --check "$supplement/openai-lean.patch"
git -C "$math" -c core.autocrlf=false apply "$supplement/openai-lean.patch"
cd "$math/lean"
lake env lean --version
lake build +OAI.NumberTheory.Transcendence.MixedTate.CombinedInput +OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields +OAI.NumberTheory.Transcendence.Proofs.EulerPi
work=$(mktemp -d)
cp "$supplement/../LogSineProof.lean" "$work/"
lake env lean -j1 -DElab.async=false -R "$work" -o "$work/LogSineProof.olean" "$work/LogSineProof.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" && leanchecker -v LogSineProof' sh "$work"
printf '%s\n' 'import LogSineProof' '#print axioms OMA.solution' '#print axioms MO147238.quotient_transcendental' > "$work/Axioms.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" && lean -j1 -R "$1" "$1/Axioms.lean"' sh "$work"
```

## Additional kernel checks on the changed modules

I ran [InterfaceReplay.lean](InterfaceReplay.lean) separately for each modified OAI module. It reads all declarations of the target, including private proof bodies, while importing dependencies at their exported module boundary. It rejects new axioms, incomplete declarations, unsafe definitions and partial definitions in the target. It then calls Lean's kernel replay and checks that all declarations are present. The reader uses low-level file access and should only be run on locally built objects. The main proof does not import this tool. These additional checks covered 785 declarations including 556 theorems.

| Module under `OAI.NumberTheory.Transcendence` | Local Git blob | Declarations | Theorems |
|---|---|---:|---:|
| [Deep.Absolute.ComparisonProof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/ComparisonProof.lean) | `7c2a1293c6ed6f9fc3dc8b408b13062d82b304d9` | 40 | 34 |
| [Deep.Absolute.PPBatch](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/PPBatch.lean) | `48c8c72752834b3b003d46bde045b7c744d2166a` | 21 | 18 |
| [Deep.Absolute.PPModel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/PPModel.lean) | `c1e7d90dc15d938dffee4c0e77ed9654ae984704` | 21 | 10 |
| [Deep.Absolute.PPOmegaAction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/PPOmegaAction.lean) | `862ed2b6c6c0a195cdb5618e68e6476e4391aa1e` | 35 | 23 |
| [Deep.Absolute.PPProjective](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/PPProjective.lean) | `d760a27a6d5a3b61233fcd8367d24edb54305b91` | 22 | 16 |
| [Deep.Absolute.UnitComparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/UnitComparison.lean) | `d7439b6921f3601308ad3b902795d1ca34b8113a` | 48 | 34 |
| [Deep.Absolute.WeaveEt](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/WeaveEt.lean) | `70848f3831a5f883ade9a931037e9c7972633c39` | 19 | 14 |
| [Deep.Frob.Evaluation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Frob/Evaluation.lean) | `f8b97418e741bb6e8d77fe1300e8de46c9b11231` | 94 | 76 |
| [Deep.Frob.Relay](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Frob/Relay.lean) | `2bc1d922e7d7c6545061c8f04ae1a46681d05696` | 150 | 109 |
| [Deep.Frob.RelayEval](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Frob/RelayEval.lean) | `e78cc171b9e60cdfab3fcbc6d7c15618a7b58f79` | 89 | 71 |
| [Deep.Relative.ChartModel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Relative/ChartModel.lean) | `be190699dd58f8028674c85ddf8a51c188195fa8` | 62 | 35 |
| [Deep.Relative.Reflect](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Relative/Reflect.lean) | `bfacae5f2277cec2e80ce595324616e3a1a8a467` | 39 | 31 |
| [Geo.Deligne.MixedLog](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Deligne/MixedLog.lean) | `f4168126fd585e000bdda55b2cef199f699a8b86` | 46 | 23 |
| [Geo.Katz.Fiber](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Katz/Fiber.lean) | `34b87b786a3f62f5e5110d80d9a859c91424dcbf` | 90 | 53 |
| [MumfordTate.M.MarkMarkerSpread](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MarkMarkerSpread.lean) | `17feed389be7550bba073331c82cf7319908f7ba` | 9 | 9 |

For example, run this in the same checkout after building the modules.

```sh
lake env lean -j1 --run "$supplement/InterfaceReplay.lean" OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction
```

To compare dependency lists, sort the distinct OAI module names lexicographically. For each module concatenate its full name, a space, its lowercase Git blob ID and one LF character. The SHA-256 of this list is `20352397570571e79fcca78bc7805be42b999fe04527839aab63115688ca8cb9` for the pinned sources and `79f176da57d8026df9fdc78dca3231ed9ae74f9b08ed90d367203539559eae25` for the local build. The checks above are independent of Left to Solve's PR workflow.
