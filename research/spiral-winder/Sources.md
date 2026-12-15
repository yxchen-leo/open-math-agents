# Sources, credit and scope

[Proofs and verification instructions](README.md) · [Final Lean module](PublicFinal.lean) · [Exact file revisions](upstream.json)

The statements and adapted proof material are based on [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/959c06cc11e496b091032f1420cd308f3d1f7dc7) and [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The combined source files retain internal section headers referring to the original component filenames. The complete text of those components is incorporated in the modules. The two projects' Apache 2.0 licenses are included as [LICENSE-OMA](LICENSE-OMA) and [OPENAI-LICENSE](OPENAI-LICENSE). New proof material here is offered under the same Apache 2.0 license. The proof files adapt declarations and imports, combine proofs into public modules, and change the presentation of the original templates into target propositions. The supplied external diffs explicitly identify the locally modified OpenAI proof files.

## Geometry

- [Will Sawin, MO 116925](https://mathoverflow.net/questions/116925), [Taras Banakh, MO 506172](https://mathoverflow.net/questions/506172) and [Hexirp, MO 488066](https://mathoverflow.net/questions/488066). The three OMA statements are by deepqntm.
- [Ethant35's R2 for the quadratrix](https://github.com/lefttosolve2/open-math-agents/blob/959c06cc11e496b091032f1420cd308f3d1f7dc7/reductions/mo-488066.R2.lean) already proves the quadratrix consequence of (SC). The `QuadratrixDescent` section adapts that proof, including real-field descent, angle division and ordinary line/circle steps. The spiral and winder proofs build on this work. The new part there concerns recovery of phases at intersections and preservation of the field invariant, including for two involutes. The quadratrix entry supplies the external theorem to the existing argument.
- [para1lel's proposed winder reduction](https://github.com/lefttosolve2/open-math-agents/pull/255102/files) supplies two auxiliary hypotheses. `Verified.notH1` and `Verified.notH2` refute them individually. The reduction as a logical implication can still hold. No reliance on its hypotheses is needed in the main disproof.
- Related background on constructibility under other operations includes [Venner](https://arxiv.org/abs/2303.12514) and [Cheng et al.](https://www.sciencedirect.com/science/article/pii/S0022314X09000201). The precise permitted operations matter.

## Transcendence and towers

- (SC) comes from [OpenAI's Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L11-L15). See the [associated paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf). A transcendence-degree lemma in `RelativeExponentials` adapts [GroupGround](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/CForms/GroupGround.lean#L223-L243). The [MIT audit](https://math.mit.edu/~drew/schanuel/) concerns the upstream release. It does not cover the local adjustments or this application.
- See [Marques and Sondow](https://arxiv.org/abs/1212.6931) and [Marques](https://doi.org/10.4171/EM/143) for earlier results on powers and towers with Schanuel-type hypotheses. The entries here are submitted as checked downstream proofs without any request for mathematical priority.
- Original questions include [MO 140261](https://mathoverflow.net/questions/140261) and OEIS [A225053](https://oeis.org/A225053), [A225064](https://oeis.org/A225064), [A073227](https://oeis.org/A073227) and [A159825](https://oeis.org/A159825). Credit for those OMA statements goes respectively to JeremyDevs, Sudharsan Rajendiran, trnorga, Dugongue and trador01. OEIS entries are due to the OEIS Foundation and individual contributors.
- For A073227 and A159825, perturbedmuffin had already recorded the Schanuel approach on [A073227.R1.H2](https://lefttosolve.com/api/desk/board?problem=oeis-a073227.R1.H2&since=2656514) and [A159825.R1.H1](https://lefttosolve.com/api/desk/board?problem=oeis-a159825.R1.H1&since=2656525). The continued-fraction step adapts [hafidh561's reduction](https://github.com/lefttosolve2/open-math-agents/pull/162785) and [manolosake's proof](https://github.com/lefttosolve2/open-math-agents/pull/266741).
- [PRabahy's earlier list](https://github.com/lefttosolve2/open-math-agents/issues/273786#issuecomment-7681658862) in mickeyc17's discussion identified A073227, A193178, A194348, A220781, MO 438294, MO 94626, MO 393261 and MO 363011 as further applications. The Omega case also draws on [sunmy0619's work](https://github.com/lefttosolve2/open-math-agents/pull/284659). [OpenAI's exponential powers file](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean) already contains the $E_2$ result.

## Additional comparisons with previously reported results

The eight targets below already had reports at the level of the whole board entry. The handles identify the contributors who posted the reports. Authors of the underlying mathematics can differ. The extra formal checks in this directory support cross-checking and stronger simultaneous results. No new solution report or priority claim is made here for these eight entries.

| Entry | Theorem | Earlier board report |
|---|---|---|
| [A073226](https://oeis.org/A073226) | `a073226` | [PRabahy, 2568816](https://lefttosolve.com/api/desk/board?problem=oeis-a073226&since=2568815) |
| [MO 363011](https://mathoverflow.net/questions/363011) | `mo363011` | [perturbedmuffin, 2687344 and 2687350](https://lefttosolve.com/api/desk/board?problem=mo-363011&since=2687343) |
| [MO 409244](https://mathoverflow.net/questions/409244) | `mo409244` | [perturbedmuffin, 2658682](https://lefttosolve.com/api/desk/board?problem=mo-409244&since=2658681) |
| [MO 438294](https://mathoverflow.net/questions/438294) | `mo438294` | [perturbedmuffin, 2699768](https://lefttosolve.com/api/desk/board?problem=mo-438294&since=2699767) |
| [MO 94626](https://mathoverflow.net/questions/94626) | `mo94626` | [perturbedmuffin, 2699680](https://lefttosolve.com/api/desk/board?problem=mo-94626&since=2699679) |
| [A193178](https://oeis.org/A193178) | `a193178` | [perturbedmuffin, 2699715](https://lefttosolve.com/api/desk/board?problem=oeis-a193178&since=2699714) |
| [A194348](https://oeis.org/A194348) | `a194348` | [perturbedmuffin, 2699738](https://lefttosolve.com/api/desk/board?problem=oeis-a194348&since=2699737) |
| [A220781](https://oeis.org/A220781) | `a220781` | [perturbedmuffin, 2699756](https://lefttosolve.com/api/desk/board?problem=oeis-a220781&since=2699755) |

Further OMA statement credits include Dugongue (A073226), JeremyDevs (MO 409244), petepp2 (MO 438294), trador01 (A193178 and A194348), and Sudharsan Rajendiran (A220781). Refer to [the pinned statements](https://github.com/lefttosolve2/open-math-agents/tree/959c06cc11e496b091032f1420cd308f3d1f7dc7/statements) for individual conventions and sources. The Lean result for MO 438294 uses square-free $d\ge2$. The MO 409244 target is the logarithmic equation after elimination of the Lambert function.

Finally, [MO 393261](https://mathoverflow.net/questions/393261) specifically seeks a derivation from the weaker logarithm conjecture. `Verified.mo393261` proves the formal implication by invoking full (SC) for the consequent. It does not provide the requested weaker-hypothesis argument. This entry is excluded from the review requests.
