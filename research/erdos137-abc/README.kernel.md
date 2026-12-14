# Erdős 137 | Direct proof replay

These instructions apply inside the extracted `Erdos137-kernel` directory. In the public source tree, [rebuild the objects](https://github.com/yxchen-leo/open-math-agents/blob/5414e6f167e009ba5f2a25da146c053a9bc0c185/research/erdos137-abc/review.md) first using the 4.33.1 compact build, the Rust export and the type comparison. Then run `python -B -X utf8 make_capsule.py work33 Erdos137-kernel.zip` from the full source directory and extract that archive.

本包只核验原题及两条定量结论。无需安装 Lean 或下载 Mathlib。解压后用 Python 3.10 以上版本和独立构建的 nanoda 检查，临时目录须有至少 1 GB 可用空间。正面证明的入口是 `OMA.solution`。原题的上游占位证明单独用作反面测试。检查通过仅表示这里的证明对象得到验证。Left to Solve 的普通检查仍限制外部导入。

## Check the objects

Use a clean checkout of [nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25), a Rust implementation of a type checker for Lean. The source and checker executable are separate from this archive. The following commands use a shell with Git, Cargo, a recent stable Rust toolchain and Python 3.10 or later. They assume the current directory contains this file.

```sh
git clone https://github.com/ammkrn/nanoda_lib.git
git -C nanoda_lib checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --manifest-path nanoda_lib/Cargo.toml --release --locked --bin nanoda_bin
python -B -X utf8 capsule.py --nanoda nanoda_lib/target/release/nanoda_bin
```

On Windows, use `nanoda_bin.exe` in the last command. Use a short local directory. The builds here used Rust 1.96 and the locked dependencies. Once nanoda is built the last command works offline. The Python script uses the standard library. Give it a directory with at least 1 GB free using `--temp DIR` if necessary. To inspect hashes and the target comparison alone, run `python -B -X utf8 capsule.py --inspect`. That command skips proof checking.

A full successful run does all of the following.

1. Validates SHA-256 for the upstream file, the exact proof source and both decompressed objects.
2. Compares the original and proved propositions using [compare_exports.py](compare_exports.py). A 9,770,115-byte prefix of declarations and expressions agrees byte for byte. The additional type nodes agree as de Bruijn expressions with binder annotations retained. Only the unused positivity hypothesis has a different binder label, `hm` versus `_hm`.
3. Reads four proof terms in the positive export and verifies eight explicit dependency paths using [trace_compact.py](trace_compact.py). In particular, the term for `E137Proof.Elementary.many` applies `uniform_of_abc` to `OAI.NumberTheory.ABC.abc`, which is exported with a proof body. The path indices are recorded in `TermTrace.json`. This inspection supplements the independent proof check.
4. Confirms that nanoda rejects the original placeholder proof for using `sorryAx`. This is the only role of that proof.
5. Confirms that nanoda rejects the positive export when `propext` is removed from the permitted axioms.
6. Checks the actual export with precisely `propext`, `Classical.choice`, and `Quot.sound` permitted. All 101,717 declarations must pass. The script checks the three printed conclusions and axiom types against `ReadbackCompact433.txt`.

The positive export was made by [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) from the compact 4.33.1 proof in [the proof directory](proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.lean). It contains the required proof dependencies, including integer ABC, and no placeholder. The separate reference source `reference/137.lean.txt` is the [untouched original](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L60). Both exports were generated separately. The comparison is specific to this pair of exports. It supplements the Lean check that uses `type_of%` on the original declaration.

The two additional roots are `E137Proof.Elementary.many` and `E137Proof.Elementary.many_high`. The first gives at least $k$ distinct primes of exponent one for every positive offset if $n^{64k}\le 2^n$ and $n$ is sufficiently large. The second gives $n/5$ different terms with a simple prime factor greater than $n$ when the endpoint exceeds $n^2$.

The companion source archive gives the rebuild from the original mathematical sources, the three other proofs, sharper results, the Lean and Lean4Lean replay scripts, and the application of the site rules. The compressed proof object by itself does not establish how it was generated. All three levels of verification can be repeated.

## Digests

| Item | SHA-256 |
| --- | --- |
| Application source | `084a03259e51231ed207e432d01e59c4482d406ca629962c8f0113913e15ab66` |
| Decompressed positive export | `21eff3227150324326bec1a8a2b1762d9bc6097842ea2a019fe56ea5d25de949` |
| Decompressed original control | `c0d3b7f8c384f035a9decd939004f9caf11c1e75884210130bcff250cd2895b9` |

The software and upstream sources are credited in [NOTICE](NOTICE). No claim of acceptance by Left to Solve, priority or novelty is made.
