# Partial formal verification

The files use Lean 4.19.0 and mathlib at the commit in [lakefile.toml](lakefile.toml). The recorded [verification](verification.txt) lists each source digest and the dependencies on logical axioms for the 20 theorem declarations.

From this directory, with the pinned toolchain and mathlib available, run

```sh
lake update
lake exe cache get
lake env python verify.py
```

The verification program compiles fresh copies in a temporary directory, treats warnings as errors and audits the named theorems. To leave the recorded output unchanged use `lake env python verify.py --report local.txt`.

* [Branch](Balance/Branch.lean) checks the pointwise and summed estimates, including the private-rank allowance, saturation slack and the coefficient 7k+4.
* [Operator](Balance/Operator.lean) checks matrix estimates for the cut before inversion, Hilbert–Schmidt transfer, products and block sums. The guarded test takes quantitative hypotheses on the finite blocks.
* [Capacity](Balance/Capacity.lean) treats the finite mass alternative and the count of saturated atoms.
* [Cover](Balance/Cover.lean) treats Boolean inversion, its bound, the expansion in shared bits and the positive correction.
* [Balance.lean](Balance.lean) imports the modules.

Read the hypotheses in each file. In particular, the analytic construction of the blocks, the typical subspace estimates, the projection tree, the cone theorems and the rank-cube construction are proved on paper. Verifying a matrix estimate does not formally derive its hypotheses from a quantum state.
