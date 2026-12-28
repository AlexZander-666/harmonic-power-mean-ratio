# Sharp bounds for a ratio of power mean differences with harmonic reference

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Full statement](lean/Statement132.lean) · [Proof](lean/Sharp132.lean)

For each integer n ≥ 3 we classify the sharp lower and upper bounds for (A−H)/(Pₚ−H), including the equality cases. A and H are the arithmetic and harmonic means. The input consists of nonconstant nonnegative tuples, with only positive entries for p ≤ 0 and with zero denominators excluded. The order zero means the geometric limit. Order −1 has empty domain. Order 1 gives the singleton {1}. The two threshold orders and the unique scalar equation for each interior extremum appear in Theorem 1 and Table 1.

This addresses [Remark 3.1 of Aliyev, Aliyeva and Guliyeva, version 1](https://arxiv.org/abs/2607.24123v1). Their quadratic case is recovered by taking p = 2. The manuscript makes no priority claim.

## Proof map

All public Lean declarations are in Ratio132. The domain is defined in [Domain132](lean/Domain132.lean). The theorem sharp_all proves Full132 with no additional hypotheses. The definitions lower and upper require attainment and characterize every equality case. The same t must satisfy onlyRoot and the bound with its equality shape. Counts is proved by counts from the layer extrema, including their second variations. The classification theorem uses the two profiles, the zero faces and the unbounded witnesses.

The entry [AllDirections132](lean/AllDirections132.lean) also imports the boundary and center checks. The center proof squeezes the ratio using finitely many multiplicities as the product of the sum and reciprocal sum tends to n². This proves the limit used in the paper independently of its Taylor expansion. The formal crossing proof uses the sign of the logarithmic derivative and the kernel directly. The general Rolle bound for sums of powers in Section 3 is explanatory and is unnecessary for the classification. No external computation is a proof premise.

## Reproduction

Use Lean and Lake as pinned by lean/lean-toolchain, Git, and Python 3. Run the following in a new checkout, from its root. The first command obtains the locked dependencies and the next two commands rebuild the local modules serially, check all public declarations and replay each local module by its exact name.

```sh
(cd lean && lake exe cache get)
python3 -IB check.py build
python3 -IB check.py replay
```

A prepared dependency cache may be supplied as lean/.lake/packages instead of the first command. Its nine Git revisions must match lean/lake-manifest.json. The script uses compiled dependencies and rebuilds the project sources. It rejects preexisting local module outputs. It checks the full type of the headline theorem against its contract and records the types and axiom lists of the other public entries for comparison. Use the pinned lean executable on PATH or set LEAN to its absolute path. To build the paper run pdflatex twice on main.tex in paper/.

## Authorship and licensing

Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo oversaw its direction. AI assisted with code and related work. Correspondence may be addressed to luoxj@ecust.edu.cn.

The original Lean sources and verification script are licensed under Apache-2.0 (see LICENSE). Copyright 2026 Bowen Zuo and Xiaojuan Luo. The paper and its TeX source are separate, with copyright retained by the authors. Dependencies remain under their own licenses.
