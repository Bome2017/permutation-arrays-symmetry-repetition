# Second proof review · Symmetry and Repetition in Two Classes of Permutation Arrays

**Verdict.** Both statements follow under their stated finite-certificate assumptions. The review inspected the manuscript, the two actual encoders, the regeneration and verification drivers, the Lean statements and the reported receipts. It did not rerun a solver, DRAT proof or Lean build. This is a separate AI-assisted source inspection within the project.

## Reflection symmetry

* The row lift matches equal ranks of repeated occurrences around each orbit. Its period divides the symbol order and no shorter orbit is possible by surjectivity. The fixed-symbol fibre is invariant. The resulting divisibilities, the order-five parity argument on six orbits and the restriction to four prime-order cycle types are sound.
* Conjugacy by common symbol relabeling transports an exclusion to a full cycle type. Inverting rows swaps symbols and positions in the frequencies, preserves reflection, and converts the pure column condition to the pure symbol condition via the inverse. No elimination of mixed stabilizers follows.
* A quotient representative contributes m divided by the orbit size for each single-symbol or ordered-pair orbit it meets. The reversed pair orbit has the same size. Exactly one ordered pair is selected, forcing its indicator. At-most-one clauses exclude extra indicators. Self-reversing orbits need no constraint. A column permutation producing identity commutes with symbol relabeling. Identity survives the minimum-first-symbol phase convention and comes first in any weak lexicographic order. Equal representative blocks remain permitted.
* The Lean capstones retain the exclusions as one involution premise and one family indexed by the three order-three types. They do not internalize CNF semantics or external checker validity. The order-five argument uses URS and URSRowSymmetry. URSSemiregular is ancillary.

## Perfect sequence covering

* The six orders of each three-element set force 18 rows. Multiplicity cannot exceed three because each row contains a triple. Relabeling a repeated row to identity and weak sorting give an exact branch for multiplicity two or three. The nonidentity condition on the next row excludes all later identity copies. Neither branch requires another row to be distinct.
* The one-hot position and symbol constraints force each comparison bit in both directions. Triple conjunctions, the threshold recurrence through four, prefix equality and weak sorting match the code. The optional restriction argument at multiplicity three is valid because all increasing triples have already been used and every restriction to five symbols retains triple counts.
* The conclusion concerns this parameter triple only. Neither result decides existence. The PSCA argument does not require the unresolved branches from other studies.

## Editorial findings at inspection

The single-symbol quotas in the URS encoder use direct subset clauses. For quota q among K indicators every q+1 set of successes and every K−q+1 set of failures is forbidden. The unary thresholds in that encoder are used for the reversed ordered-pair orbit counts. This distinction corrects the original prose without changing the formulas or proof. The bivariate count includes equal symbols, since the order-five argument sums over the diagonal where those counts are zero.

The corrections identified here are incorporated in the packaged edition.
