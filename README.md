# Balanced quantum lifts of classical information inequalities

Zirun Nie, Qiuzhen College, Tsinghua University
 · Preprint 1.0 · 18 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Preprint page](https://ghoulrabbit.github.io/balanced-quantum-entropy-lifts/) · [Cite this version](https://github.com/GhoulRabbit/balanced-quantum-entropy-lifts/tree/v1.0) · [Partial Lean proofs](lean/README.md)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/balanced-quantum-entropy-lifts/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/balanced-quantum-entropy-lifts/tree/932688fb11df2189246a4a79a4e09198dbe1fcdc). The manuscript remains at version 1.0. Its statements and the scope of the formalization are unchanged.

## Identification of variables in balanced quantum entropy inequalities

Can every classical entropy inequality be recovered from a balanced quantum inequality by identification?

Yes, with six physical registers per label. This addresses Xuyang Peng's question in [Section 14](https://hexagonmath.org/2612.02058v1). A balanced row vanishes on the entropy vector of any collection of independent private variables. The input state is arbitrary, with finite local dimensions of any size.

Theorem 1.1 gives an integer retraction onto the closed classical cone. Its restriction to repeated labels is the identity on the entire space of set functions. A second retraction uses three copies per label and three shared registers carrying the tuple on the classical embedding. It gives nonsemialgebraic three-dimensional sections on fifteen systems, both after quotienting by additive functions and on the balanced dual.

There is no assertion that a classical row is valid on the original number of quantum systems. The [earlier unbalanced construction](https://github.com/devinokeefe/information-theory/tree/a3a27e26e59063f78e658ed9d396414795594d3e/papers/quantum-entropy-inequalities) supplies the three-color method and several other inputs. Section 1 gives the comparison. Appendix B gives a smaller asymptotic correction using finite-field subspaces.

**中文检索**　Xuyang Peng 第 14 节的问题。每条经典线性信息不等式都能通过合并重复标签，从一条无条件的平衡量子熵不等式恢复吗？这里每个标签用六个寄存器。允许三个寄存器存整组变量时，所需系统数降为 3k+3。关键词包括量子熵锥、模函数商、平衡信息不等式、非半代数截面。

## Construction of a row

Use Python 3.12 with assertions enabled. No external packages are needed.

```sh
python lifts.py 2 '{"1":1,"2":1,"3":-1}'
python lifts.py 2 '{"1":1,"2":1,"3":-1}' --flags --rank-cube
python check.py
```

The examples lift mutual information. Masks start at one, with bit i for classical label i in zero-based indexing. The output keys are masks of quantum systems. Bits 3i+c denote the data, with colors c=0,1,2. Matching helpers start at bit 3k in the same order, or flags occupy just the next three bits with `--flags`. Each physical subset denotes one von Neumann entropy. The default uses Section 5. The alternative `--rank-cube` uses Appendix B, which primarily saves coefficients for large k. The program checks balance and recovers the original row before printing it.

## Scope of verification

[Recorded finite output](checks.txt) covers both embeddings and both corrections. The 988 integer rows and 28,662 private-bit inputs include all coordinate rows through seven labels. There are also Boolean inversion checks, binary linear examples, a fifteen-system monotone submodular test table giving a negative value on a valid lifted inequality, the order-of-filters calculation and 7,500 dimensions computed from actual columns in 196 layer families. All families are included through four labels, with specified samples at five to seven. [Lean](lean/README.md) verifies 20 statements about linear operators, the capacity argument, rate inequalities and inversion. The analytic extraction, its entropy inputs, Appendix B and the applications have proofs in the manuscript.

Build the PDF with three runs of `xelatex -no-shell-escape paper.tex` in a directory containing the source. The text font is Times New Roman. The mathematics uses TeX Gyre Termes Math.

## Citation and work

Zirun Nie (2026). *Balanced quantum lifts of classical information inequalities*. Version 1.0. https://github.com/GhoulRabbit/balanced-quantum-entropy-lifts/tree/v1.0

I set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, developed the proofs and constructions, searched the literature, wrote the manuscript and implemented the computations and partial Lean proofs.
