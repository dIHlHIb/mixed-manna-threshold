# Formal scope

The existence theorem of §1 is proved in Lean as stated, negative utilities included, by a finite argument that differs from the paper's proof. **Not** proved in Lean are the paper's witness lemma with its integer flows and limits, a construction of the real numbers, the counterexamples at real parameters and the copies corollary of §6.

| Claim | Status | Lean declarations |
| --- | --- | --- |
| §1 complete EF1 and fPO allocation under proportional strict chores and the size threshold | PROVED over every linearly ordered commutative ring | `Manna.existence` |
| §2 changing the row units and preserving both conclusions | PROVED | `Manna.normalize`, `Manna.restoreFair`, `Manna.restorePO` |
| §2 positive itemwise support implies fPO for all share matrices | PROVED | `Manna.supportedPO` |
| §§2–3 common weights for interlacing witnesses, flow construction, topological argument and limiting steps | NOT covered | — |
| §4 deletion and negative-minimum conclusion under the size hypothesis | PROVED by a different argument | `Manna.optimalFair`, `Manna.negativeFair`, `Manna.normalizedExistence` |
| §4 interlacing, deletion and redistribution in the original approach | PROVED in part for supplied integer counts and nonpositive groups | `Repair.interlace`, `Repair.deleteGood`, `Repair.commonWeight`, `Repair.redistribute` |
| §5 integer t ≥ 16, table, obstruction and integral alternative | PROVED | `Sharp.profile`, `Sharp.obstruction`, `Sharp.witnessFair`, `Sharp.witnessPO` |
| §5 sharpness | PROVED in part for every rational coefficient below one | `Sharp.sharpness` |
| §6 integer t, R ≥ 2, near proportionality, obstruction and integral alternative | PROVED | `Near.bounds`, `Near.obstruction`, `Near.witnessFair`, `Near.witnessPO`, `Near.near` |
| §§5–7 real counterexample parameters, copies corollary and enumeration counts | NOT covered | — |

## The statement

In the Manna namespace, `Scalar` lists the laws for addition, multiplication, negatives and linear order. The theorem is polymorphic, so the real case uses only these laws of the reals. The only instance supplied is the integers. This package does not construct the real numbers or import a real-number library. `Market` lists all agents and items once each, with a distinguished agent to ensure nonemptiness. An allocation maps every item to exactly one agent. Decidable equality is used to pick out owners and remove an item.

`Threshold` compares every positive entry to each strict chore cost in the same row. This is equivalent to using the maximum cost and covers an empty set of strict chores. The main statement spells out these hypotheses. A zero maximum column stays in the instance. Positive supporting weights force such a column to a zero valuer. `Fair` permits no deletion or one deletion from either party with an ownership check. `without` erases the actual item from the sum. `fPO` tests arbitrary nonnegative share numerators whose column totals all equal the same positive D. If every agent weakly improves then all must be indifferent. Take D = 1 over a field for arbitrary shares, or clear rational denominators over integers.

`atBoundary` and `exampleExistence` use two agents with unequal multipliers, two strict chores, a good meeting the threshold exactly and a column with maximum zero. `Sharp.example16`, `Near.exampleTwo`, `Repair.exampleDeletion` and `Repair.exampleMove` test the earlier results.

### The counterexamples and the conditional lemmas

In `Sharp`, an allocation assigns each of the six distinct columns to exactly one of three agents. Deleting a column held by neither party is identical to no deletion. A trade adds an integer matrix divided by a positive common denominator to the whole allocation. The proof checks column conservation, nonnegativity and all signed utility changes. Producing this improvement suffices even when real shares are allowed. The rational coefficient theorem takes t = 16 + 10q. Passing to arbitrary real coefficients by density is external.

In `Near`, the four columns use the same deletion and signed-share conventions. `Near.together` forces the good and the largest chore into one bundle. The compensating transfer is zero when the pair holder also gives up the small chore.

In `Repair`, the label comparison is scaled by two with δ = 1/2. Counts repeat across integer gaps. The caller supplies the cap at the value of an owned good and the comparison on the remaining bundle. `Repair.exampleDeletion` attains equality. The redistribution starts after positive bundles are frozen. A list entry d denotes a chore costing d+1. These lemmas are not connected to the paper's witness construction. `Manna.existence` does not use their conclusions.

## Finite proof

1. Multiply each row by the product of the other row multipliers. All strict chores now have common costs. Among equal-weight supported allocations minimize the sum of squared utilities (`balanced`). If an agent is negative, removing any own chore leaves at least every other agent’s own utility. Otherwise moving that chore strictly lowers the sum of squares (`settled`). This proves EF1 for negative observers and also bounds each positive target by the cost of that chore. One good covers that cost.
2. If all utilities are nonnegative, give each agent a positive target strictly above its own utility and at most every strictly better attainable comparison value (`gap`). Require the weighted targets to reach a positive common threshold. Also require itemwise support. These inequalities form the arcs of `graph`, with the threshold as root weight. Nonpositive competitors for goods cannot win. For a strict chore the inequality reverses direction when expressed in positive costs.
3. For a fixed assignment, decrease the weights outside the vertices reachable from the root along tight arcs until a new entering arc is tight. Multiplication by common factors avoids division. This yields least weight ratios (`Manna.System.extend`, `Manna.System.attainable`, `Manna.System.least`). Minimize the sum of those ratios over the finite assignment list. At the minimum every feasible assignment at those weights has all vertices reachable (`Manna.System.optimal`).
4. Label vertices by nonnegative integer levels starting at zero at the root. Each tight arc increases the level by at most one. Reachability bounds the levels. Maximize their squared sum, then minimize the sum of squared item depths, reversing depth for chores (`optimize`). A target violating EF1 has slack and a tight incoming arc from a lower level (`rich`, `incoming`). Move a tied good toward that level or a tied chore away from it. The gaining agent reaches the threshold because its new utility was an attainable comparison. The losing agent still reaches it by the failed deletion comparison and the size bound. All level inequalities survive and the secondary cost falls (`noMove`), a contradiction.

## Checking

Run `sh check.sh` from the package root with Lean 4.19.0. The script compiles every file afresh, prints theorem dependencies, allows only `propext`, `Quot.sound` and `Classical.choice`, and requires seven altered statements to fail. They weaken the size threshold by one, demand envy-freeness without any deletion, change the boundary example, require a strict comparison after a chore is removed, raise the minimum entry of the §5 table, lower the interlacing allowance and demand strict preference after deletion. No use of `native_decide`. No compilation to C is required.

Copyright 2026 dIHlHIb. Lean and shell code under MIT, exposition under CC BY 4.0 as in [LICENSE](LICENSE).
