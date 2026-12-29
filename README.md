# SIDE-li-map

**The Li map.** The map from a coefficient stream to its Li coefficients. This kernel compiles two of its properties: it is additive, and it carries a nonnegative stream to nonnegative coefficients.

## What this kernel proves, and how to check it

Each statement is a theorem at tag `v0.1.1`. Build at the tag, open the file at the line, and run `#print axioms` on the name.

| Statement | Declaration | File and line | Standing |
|---|---|---|---|
| The map from a coefficient stream to its Li coefficients is additive. | `LiLinearMap.lam_add` | `LiLinearMap.lean` :55 | derived, for streams of integers |
| A nonnegative stream gives nonnegative Li coefficients. | `LiLinearMap.lam_nonneg_of_nonneg` | `PrimeLedgerPositivity.lean` :70 | derived |

**The paper.** *The Residue of the Riemann Hypothesis* and *Balance and Positivity* use the map; *A Place to Stand* cites it. Li's criterion itself, as an equivalence with the Riemann Hypothesis, is compiled in SIDE-explicit-formula (`li_nonneg_iff_rh`). Deposited at Zenodo; the monograph's record for all versions is 10.5281/zenodo.19675355.
