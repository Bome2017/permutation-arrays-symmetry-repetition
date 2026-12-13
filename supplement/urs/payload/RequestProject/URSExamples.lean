import RequestProject.URS

/-!
# Sanity checks on the formalized definition of `URS(n, λ)`

The obstruction theorems of this development are statements of the form "no such matrix
exists".  Such statements are worthless if the formalized definition were accidentally
unsatisfiable.  The examples below are decided by the kernel and rule that out.

* `URS.memURS_two_one` — the `2 × 2` example lies in `URS(2,1)`.
* `URS.memURS_four_one` — a `4 × 4` Latin square lies in `URS(4,1)`.
* `URS.memURS_four_three` — a `12 × 4` matrix lies in `URS(4,3)`, so the definition is
  satisfiable at an **odd** `λ`, and in particular the obstruction proved for `(10,3)` is
  not an artefact of `λ = 3`.  This matrix was produced by an independent search and was
  also accepted by the independent Python verifier shipped with the target bundle; the
  Lean check below is therefore a cross-validation of the two transcriptions of the
  definition.
* `URS.not_memURS_two_one` — a matrix violating the definition is rejected.

Note that `memURS_four_three` has repeated rows; nothing in the definition forbids this,
which is why the symmetry arguments elsewhere in this development are careful to work with
the *multiset* of rows.
-/

namespace URS

theorem memURS_two_one : MemURS 2 1 (fun i j => ![![0, 1], ![1, 0]] i j) := by
  unfold MemURS IsGenLatinRect IsPairwiseReflSymm; decide

theorem not_memURS_two_one : ¬ MemURS 2 1 (fun i j => ![![0, 1], ![0, 1]] i j) := by
  unfold MemURS IsGenLatinRect IsPairwiseReflSymm; decide

theorem memURS_four_one :
    MemURS 4 1 (fun i j => ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i j) := by
  unfold MemURS IsGenLatinRect IsPairwiseReflSymm; decide

theorem memURS_four_three :
    MemURS 4 3 (fun i j => ![![0, 1, 2, 3], ![0, 3, 2, 1], ![0, 3, 2, 1], ![1, 0, 3, 2],
      ![1, 2, 3, 0], ![1, 2, 3, 0], ![2, 1, 0, 3], ![2, 1, 0, 3], ![2, 3, 0, 1],
      ![3, 0, 1, 2], ![3, 0, 1, 2], ![3, 2, 1, 0]] i j) := by
  unfold MemURS IsGenLatinRect IsPairwiseReflSymm; decide

end URS
