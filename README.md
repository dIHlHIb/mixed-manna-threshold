# A sharp size threshold for EF1 and fractional Pareto optimality

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact tests](check.py) · [Counts](expected.txt)

[Liu, Lu, Suzuki and Walsh, Open Question 2](https://arxiv.org/pdf/2306.09564v4#page=10) ask about EF1 and Pareto optimality for indivisible goods and chores. [Mackenzie and Suzuki](https://arxiv.org/pdf/2607.17811v1#page=23) show that allowing fractional improvements can prevent this guarantee. [Shah, Theorem 4 and Lemma 17](https://www.cs.toronto.edu/~nisarg/papers/ixef1-fpo.pdf) gives a single-chore obstruction and an integral guarantee when some complete allocation gives everyone nonnegative utility. [Livanos, Mehta and Murhekar, Theorem 2](https://arxiv.org/abs/2202.02672) already guarantee EFX, PO and maximum social welfare when all agents have the same cost for each universally disliked item and all agents who like a good value it equally. That result has no size bound. Here the positive values may differ across agents.

**The general indivisible EF1 and PO question remains open in the sources checked.** Both obstructions below have an EF1 allocation that is Pareto optimal when items must stay whole.

## Result

Suppose agents' costs for all universally disliked items are proportional across agents. Every positive item value for an agent must cover that agent's largest such cost. Then a complete EF1 allocation exists that is Pareto optimal even against fractional reassignment. EF1 uses at most one actual deletion in total for each ordered comparison. The proof covers negative utilities.

The coefficient one is best possible as a uniform bound. Failure occurs arbitrarily close below one with three agents and a single chore. A separate family quantifies how a small deviation from proportionality can defeat the guarantee even for a very large good.

The proof uses [the copies transformation](https://arxiv.org/abs/2109.08671), [common witnesses](https://arxiv.org/pdf/2509.18673v4#page=37), [interlacing](https://arxiv.org/abs/2608.06325) and a redistribution of chores when the minimum is negative. Under the matching proportionality and size conditions, a corollary treats three or more agents and goods that come in one copy or in n−1 copies, with at most one copy per agent. It requires [EF1 without commons](https://ebadian.org/preprint/constrained_fair_efficient.pdf#page=11). Ordinary EF1 for [goods with copies](https://www.cs.toronto.edu/~nisarg/papers/ef1-fpo-chores.pdf) allows deletion of a shared good.

## Reproduce the counterexamples

Run the following command in this directory with Python 3.9 or later and assertions enabled. It uses the standard library and takes seconds.

```sh
python3 -B run.py
```

The checker tries every whole allocation. It verifies each claimed integral PO witness against all alternatives. For every EF1 assignment it finds a cycle of actual fractional transfers with a strictly positive net gain for one agent and no loss for the others. It checks the shares and utilities with rational arithmetic at sample points. For infinite regions it certifies inequalities by the coefficients after shifting the parameters. The counts below give the first cycle found, trying two-agent exchanges before three-agent exchanges.

| Parameter region | Allocations | EF1 | Two-agent trades | Three-agent trades |
| --- | ---: | ---: | ---: | ---: |
| Single chore, t = 16 or 17 | 729 | 152 | 150 | 2 |
| Single chore, real t ≥ 18 | 729 | 150 | 148 | 2 |
| Nearly proportional costs, real t and R ≥ 2 | 81 | 21 | 17 | 4 |

To typeset the manuscript, run `pdflatex paper.tex` twice with the packages listed in the source. Pagination and typography may differ from the included edition.

## Limits and review

The size bound is sufficient. Some profiles below it also admit EF1 and fractional Pareto optimality. The proof makes no polynomial-time algorithm claim.

The proofs, programs and text were produced with heavy use of AI systems. Two independent AI reviews re-derived the proofs and checked both examples. The first also revised the text, and the second edited only this file. No human expert or journal has reviewed this work.

Copyright 2026 dIHlHIb. [MIT for code and data, CC BY 4.0 for text](LICENSE).

## Lean 4.19.0

The existence theorem is proved in Lean as stated in the paper, negative utilities included, by a finite argument that differs from the paper's proof. **Not** formalized are the paper's own route through common witnesses, integer flows and limits, the real numbers themselves, the counterexamples at real parameters and the copies corollary.

`Manna.existence` in [Existence.lean](lean/Existence.lean) covers every nonempty finite set of agents, every finite set of items and utilities in any linearly ordered commutative ring. It assumes positive row multipliers, positive common costs for the items that everyone strictly dislikes, and that each positive value of an agent is at least that agent's cost for each such item. It gives a complete assignment that satisfies EF1, with at most one actual deletion for each ordered comparison, and admits no fractional Pareto improvement. The reals satisfy the ring laws, but only the integers are supplied as an instance. Shares are numerators over a common positive denominator. This covers all real shares over the reals and all rational shares over the integers.

Both families of counterexamples are proved at integer parameters. [Sharp.lean](lean/Sharp.lean) proves the §5 obstruction for every integer t ≥ 16. Every EF1 allocation has a feasible rational fractional Pareto improvement, while the displayed whole-item allocation is EF1 and PO. The coefficient corollary covers every rational below one. [Repair.lean](lean/Repair.lean) proves conditional deletion and redistribution results for integer units, following the paper's own argument. [Near.lean](lean/Near.lean) proves the §6 obstruction and the integral alternative for every pair of integers t, R ≥ 2. The extension to real parameters remains outside.

Run `sh check.sh` with the pinned toolchain. Only core and Std are needed. See [STATUS.md](STATUS.md) for the statements and limits.

The Lean files were read and rebuilt in a separate AI review. No human expert has reviewed them.
