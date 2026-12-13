# Independent mathematical review and claim map

See [provenance](PROVENANCE.md) for the identities of the two source records.

## Proof review

| Claim | Review | Evidence |
|---|---|---|
| Free action | Equal multiplicities along a row orbit permit a lift matching occurrence numbers. A shorter orbit would fix a surjective permutation under a nonidentity left action. The order divides 30 and, with a fixed symbol, divides 3. | Main source §§2–3. RequestProject/URSFreeAction and URSSymmetryOrders. |
| Prime-order reduction | Take a power of prime order. At order five all symbol cycles have length five. The indicator vectors have weight three and pairwise even intersections by reflection and odd orbit length. Ten orthonormal vectors cannot lie in dimension six, also in characteristic two. | URS, URSRowSymmetry, URSSymmetryOrders and URSSymmetryTrivial. |
| Four classes | The involution has no fixed symbol. Order three gives exactly one, two or three cycles of length three. Simultaneous symbol relabeling conjugates the action. Each fixed representative is enough. | The archived formal class transport retains four explicit hypotheses. |
| Equivalence of quotient and mathematical restriction | Checked orbit lengths, column totals, pair reversal and exact counts by subset clauses on single-symbol quotas and unary recurrences on pair orbits. Reversal preserves orbit size. A chosen identity row has first symbol zero, a transversal minimum. Other phases can be normalized before weak sorting. Repeated blocks remain allowed. | urs/encoder/original and scripts/regenerate_cnfs.py, four CNFs regenerated and compared by SHA-256. No positive-search assumption is used to rule out unrestricted designs. |
| Exclusions and inverse | All four uncompressed URS traces match the original checked bytes. The two equal-size counts for inverse rows use the original reflected pair at exchanged indices. Row inversion converts right action into left action by the inverse. | urs/PAYLOAD_CONTENTS.tsv, urs/verification.txt and urs/payload. DRAT acceptance relies on the archived replay for those four instances. |
| Sequence covering | Six orders of a triple force 18 rows. Relabeling a repeated row preserves incidences. The identity is least and sorting is non-strict. Pin exactly two or three identity rows. Check the next row differs. No global distinctness clause is used. | psca/psca_indep.py. Checked both maps of row and symbol positions, signed comparison variables, triple conjunctions, counters and prefix equalities. |
| Two finite contradictions | Both exact formulas regenerate with 44,731 variables and respectively 217,525 and 217,534 clauses. drat-trim accepted both original traces in this review. The five-symbol restriction is optional. | psca/BRANCH2.json and BRANCH3.json plus corresponding DRAT files and verification.txt. |

## Literature and judgment

The Iurlano–Raidl paper first used “generalized Latin rectangles” in its title and now uses “frequency rectangles”. Its Table 1 isolates the same feasibility question. The contribution here concerns pure symmetries only. The sequence covering proof keeps the multiset convention explicit. The current [arXiv record](https://arxiv.org/abs/2202.01948) explicitly uses multisets. Standard row counts, relabeling, identity normalization, and the threshold counter are not presented as original. The independent reviews are technical and AI-assisted. Neither priority nor referee endorsement has been established.

The result does not rely on an unrestricted existence or nonexistence claim for either design. The edition retains the complete structural proof and adds explicit normalization and counter justifications.

## Reproduction in this edition

All eleven pinned Lean files were recompiled through the original dependency revisions from clean temporary output. All 23 independently replayed queries matched the archived standard axiom inventories exactly. The four regenerated URS formulas matched each SHA-256. Reassembled and decompressed proof identities matched their historical records. The URS proof acceptance rests on the archived checker record, including the mismatched negative control. Both PSCA refutations were verified freshly. A second source-level review caught the distinction between direct subset clauses for the orbit quotas and unary counters for pair totals. The proof description now follows the implementation. No certificate or formal proof was changed.
