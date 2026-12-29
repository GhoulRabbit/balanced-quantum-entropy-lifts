# Partial formal verification

* [Branch](Balance/Branch.lean) checks the pointwise and summed estimates, including the private-rank allowance, saturation slack and the coefficient 7k+4.
* [Operator](Balance/Operator.lean) checks matrix estimates for the cut before inversion, Hilbert–Schmidt transfer, products and block sums. The guarded test takes quantitative hypotheses on the finite blocks.
* [Capacity](Balance/Capacity.lean) treats the finite mass alternative and the count of saturated atoms.
* [Cover](Balance/Cover.lean) treats Boolean inversion, its bound, the expansion in shared bits and the positive correction.
* [Balance.lean](Balance.lean) imports the modules.

Read the hypotheses in each file. In particular, the analytic construction of the blocks, the typical subspace estimates, the projection tree, the cone theorems and the rank-cube construction are proved on paper. Verifying a matrix estimate does not formally derive its hypotheses from a quantum state.

## Lean 4.37.1

5 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 20 axiom sets agree with the Lean 4.19.0 record.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/balanced-quantum-entropy-lifts/tree/932688fb11df2189246a4a79a4e09198dbe1fcdc).
