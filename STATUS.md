# Formal scope

The existence theorem of §§1–4 is **not** proved in Lean. The counterexamples of §§5 and 6 are proved for all integer parameters in the stated ranges.

| Claim | Coverage | Declaration |
| --- | --- | --- |
| §5 value table, common cost t and attained minimum t−10 | PROVED for integer t ≥ 16 | `Sharp.profile` |
| Every EF1 allocation admits a fractional improvement | PROVED for the entire integer family | `Sharp.obstruction`, using `payerTrade`, `zTrade`, `yTrade` in the same namespace |
| The proposed integral witness is EF1 and PO | PROVED for the same family | `Sharp.witnessFair`, `Sharp.witnessPO` |
| Sharpness for coefficients below one | PROVED in part, all integer numerators p and positive denominators q with p < q | `Sharp.sharpness` |
| §4 interlacing and one deletion | PROVED in part, integer levels, given the count, utility and support inequalities | `Repair.interlace`, `Repair.deleteGood` |
| Negative minimum and redistribution | PROVED in part, conditional equal weights and arbitrary finite nonpositive groups in integer units | `Repair.commonWeight`, `Repair.redistribute` |
| §§1–4 general existence, common witnesses, flow construction, limits | NOT covered | — |
| §6 near-proportional costs and size, EF1 obstruction, integral alternative | PROVED for all integer t, R ≥ 2 | `Near.bounds`, `Near.obstruction`, `Near.witnessFair`, `Near.witnessPO`, `Near.near` |
| §§5–7 real parameter regions, copies and enumeration counts | NOT covered | — |

In `Sharp`, an allocation assigns each of the six distinct columns to exactly one of three agents. Deleting a column held by neither party is identical to no deletion. A trade adds an integer matrix divided by a positive common denominator to the whole allocation. The proof checks column conservation, nonnegativity and all signed utility changes. Producing this improvement suffices even when real shares are allowed. `Sharp.example16` exhibits EF1, integral PO and such a trade together. The rational coefficient theorem takes t = 16 + 10q. Passing to arbitrary real coefficients by density is external.

In `Near`, the four columns use the same deletion and signed-share conventions. `Near.together` forces the good and the largest chore into one bundle. The compensating transfer is zero when the pair holder also gives up the small chore. `Near.exampleTwo` gives a joint EF1, PO and fractional-trade witness at t = R = 2.

In `Repair`, the label comparison is scaled by two with δ = 1/2. Counts repeat across integer gaps. The caller supplies the cap at the value of an owned good and the comparison on the remaining bundle. `Repair.exampleDeletion` attains equality. The redistribution starts after positive bundles are frozen. Each agent keeps a fixed total of goods. A list entry d denotes a chore costing d+1. Every step moves one such entry and preserves the debt cap. The conclusion compares own utilities inside the group, with one actual chore available for deletion if necessary. Connecting these lemmas to the witness construction and all observer comparisons remains open here. `Repair.exampleMove` starts with two cost-two chores on one of two agents.

The negative tests increase the minimum entry by one, lower the interlacing allowance by one and demand strict preference after deletion.

### Checking

Run `sh check.sh` from the package root with Lean 4.19.0. The optional `LEAN_QUEUE` environment variable names a launcher that takes the command and its arguments. Each file is self-contained. The script checks the sources, prints theorem dependencies, allows only `propext`, `Quot.sound` and `Classical.choice`, and requires three altered statements to fail. No use of `native_decide`. No compilation to C is required.

Copyright 2026 dIHlHIb. Lean and shell code under MIT, exposition under CC BY 4.0 as in [LICENSE](LICENSE).
