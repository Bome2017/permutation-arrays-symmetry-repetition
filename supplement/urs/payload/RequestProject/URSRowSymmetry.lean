import RequestProject.URSInverse

/-!
# From multiset symmetry to a five-periodic row permutation

`URS.no_order_five_symbol_symmetry` and `URS.no_order_five_column_symmetry` assume that the
symmetry is realised by a permutation `rho` of the **rows** with `rho ^ 5 = 1`.  The natural
hypothesis is weaker: that the *multiset* of rows of `A` is unchanged by the symmetry.

This file closes that gap.  Let `T` be any five-periodic transformation of row values (for a
symbol symmetry, `T r = c ∘ r`; for a column symmetry, `T r = r ∘ d`).  Given only that `T`
preserves the number of rows carrying each value, we build an explicit five-periodic row
permutation: order the rows carrying a fixed value increasingly and send the `k`-th such row
to the `k`-th row carrying the transformed value.  The two fibres have the same size by
hypothesis, and after five steps the value has returned to its original one while the
position `k` never moved, so the map is the identity.

The resulting statements are the honest form of the obstruction:

* `URS.no_order_five_symmetry` — no `A ∈ URS(10,3)` has a symbol symmetry of order `5`;
* `URS.no_order_five_column_symmetry_multiset` — nor a column symmetry of order `5`.
-/

namespace URS

open Finset

/-- Relabelling the entries of a row by the symbol permutation `c`. -/
def Psi (c : Equiv.Perm (Fin 10)) (r : Fin 10 → Fin 10) : Fin 10 → Fin 10 := fun j => c (r j)

/-- Permuting the positions of a row by the column permutation `d`. -/
def Chi (d : Equiv.Perm (Fin 10)) (r : Fin 10 → Fin 10) : Fin 10 → Fin 10 := fun j => r (d j)

lemma Psi_injective (c : Equiv.Perm (Fin 10)) : Function.Injective (Psi c) :=
  fun _ _ h => funext fun j => c.injective (congrFun h j)

lemma Chi_injective (d : Equiv.Perm (Fin 10)) : Function.Injective (Chi d) := by
  intro r r' h
  funext j
  have := congrFun h (d.symm j)
  simpa [Chi] using this

lemma Psi_iterate (c : Equiv.Perm (Fin 10)) (k : ℕ) (r : Fin 10 → Fin 10) :
    (Psi c)^[k] r = Psi (c ^ k) r := by
  induction k generalizing r with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih]
      funext j
      simp [Psi, pow_succ, Equiv.Perm.mul_apply]

lemma Chi_iterate (d : Equiv.Perm (Fin 10)) (k : ℕ) (r : Fin 10 → Fin 10) :
    (Chi d)^[k] r = Chi (d ^ k) r := by
  induction k generalizing r with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih]
      funext j
      show r (d ((d ^ t) j)) = r ((d ^ (t + 1)) j)
      rw [← Equiv.Perm.mul_apply, ← pow_succ']

section RowFibres

variable (A : Fin (3 * 10) → Fin 10 → Fin 10)

/-- The rows of `A` carrying a prescribed row value. -/
def rowFib (r : Fin 10 → Fin 10) : Finset (Fin (3 * 10)) :=
  Finset.univ.filter (fun i => A i = r)

/-- The rows carrying a prescribed row value, listed in increasing order. -/
def rowList (r : Fin 10 → Fin 10) : List (Fin (3 * 10)) := (rowFib A r).sort (· ≤ ·)

/-- The position of a row among all rows of `A` carrying the same value. -/
def rowRank (i : Fin (3 * 10)) : ℕ := (rowList A (A i)).idxOf i

lemma length_rowList (r : Fin 10 → Fin 10) :
    (rowList A r).length = (rowFib A r).card := Finset.length_sort _

lemma mem_rowList_iff {r : Fin 10 → Fin 10} {i : Fin (3 * 10)} :
    i ∈ rowList A r ↔ A i = r := by
  simp [rowList, rowFib, Finset.mem_sort]

lemma rowRank_lt (i : Fin (3 * 10)) : rowRank A i < (rowList A (A i)).length :=
  List.idxOf_lt_length_iff.mpr (mem_rowList_iff A |>.mpr rfl)

/-- A row is determined by its value together with its position among equal rows. -/
lemma row_eq_of_rank_eq {i₁ i₂ : Fin (3 * 10)} (hv : A i₁ = A i₂)
    (hr : rowRank A i₁ = rowRank A i₂) : i₁ = i₂ := by
  have h1 : i₁ ∈ rowList A (A i₁) := mem_rowList_iff A |>.mpr rfl
  rw [rowRank, rowRank, hv] at hr
  rw [hv] at h1
  exact (List.idxOf_inj h1).mp hr

end RowFibres

section RowStep

variable (A : Fin (3 * 10) → Fin 10 → Fin 10) (T : (Fin 10 → Fin 10) → Fin 10 → Fin 10)

/-- The candidate row permutation: send a row to the row of the transformed value sitting in
the same position among equal rows. -/
def rowStep (i : Fin (3 * 10)) : Fin (3 * 10) :=
  (rowList A (T (A i))).getD (rowRank A i) i

variable (hsym : ∀ r : Fin 10 → Fin 10, (rowFib A (T r)).card = (rowFib A r).card)

include hsym

lemma rowRank_lt_target (i : Fin (3 * 10)) : rowRank A i < (rowList A (T (A i))).length := by
  rw [length_rowList, hsym (A i), ← length_rowList]
  exact rowRank_lt A i

lemma rowStep_mem (i : Fin (3 * 10)) : rowStep A T i ∈ rowList A (T (A i)) := by
  rw [rowStep, List.getD_eq_getElem _ _ (rowRank_lt_target A T hsym i)]
  exact List.getElem_mem _

lemma A_rowStep (i : Fin (3 * 10)) : A (rowStep A T i) = T (A i) :=
  mem_rowList_iff A |>.mp (rowStep_mem A T hsym i)

lemma rowRank_rowStep (i : Fin (3 * 10)) : rowRank A (rowStep A T i) = rowRank A i := by
  rw [rowRank, A_rowStep A T hsym i, rowStep,
    List.getD_eq_getElem _ _ (rowRank_lt_target A T hsym i)]
  exact List.Nodup.idxOf_getElem (Finset.sort_nodup _ _) _ _

lemma A_rowStep_iterate (k : ℕ) (i : Fin (3 * 10)) :
    A ((rowStep A T)^[k] i) = T^[k] (A i) := by
  induction k generalizing i with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih (rowStep A T i), A_rowStep A T hsym i,
        ← Function.iterate_succ_apply]

lemma rowRank_iterate (k : ℕ) (i : Fin (3 * 10)) :
    rowRank A ((rowStep A T)^[k] i) = rowRank A i := by
  induction k generalizing i with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply, ih (rowStep A T i), rowRank_rowStep A T hsym i]

lemma rowStep_iterate_five (hT5 : ∀ r, T^[5] r = r) (i : Fin (3 * 10)) :
    (rowStep A T)^[5] i = i := by
  refine row_eq_of_rank_eq A ?_ (rowRank_iterate A T hsym 5 i)
  rw [A_rowStep_iterate A T hsym 5 i, hT5]

/-- A five-periodic transformation of the row values that preserves the number of rows of
each value is realised by a five-periodic permutation of the rows. -/
theorem exists_rowPerm (hT5 : ∀ r, T^[5] r = r) :
    ∃ rho : Equiv.Perm (Fin (3 * 10)), rho ^ 5 = 1 ∧ ∀ i, A (rho i) = T (A i) := by
  have hfive := rowStep_iterate_five A T hsym hT5
  have hleft : Function.LeftInverse ((rowStep A T)^[4]) (rowStep A T) := by
    intro i
    have h := hfive i
    rwa [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_add_apply] at h
  have hright : Function.RightInverse ((rowStep A T)^[4]) (rowStep A T) := by
    intro i
    have h := hfive i
    rwa [show (5 : ℕ) = 1 + 4 from rfl, Function.iterate_add_apply] at h
  refine ⟨⟨rowStep A T, (rowStep A T)^[4], hleft, hright⟩, ?_, ?_⟩
  · have happ : ∀ i, (⟨rowStep A T, (rowStep A T)^[4], hleft, hright⟩ :
        Equiv.Perm (Fin (3 * 10))) i = rowStep A T i := fun _ => rfl
    have hpow : ∀ (k : ℕ) (i : Fin (3 * 10)),
        ((⟨rowStep A T, (rowStep A T)^[4], hleft, hright⟩ :
          Equiv.Perm (Fin (3 * 10))) ^ k) i = (rowStep A T)^[k] i := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ t ih =>
          intro i
          rw [pow_succ, Equiv.Perm.mul_apply, ih, happ i, ← Function.iterate_succ_apply]
    apply Equiv.ext
    intro i
    rw [hpow 5 i, hfive i]
    rfl
  · intro i
    exact A_rowStep A T hsym i

end RowStep

/-- Invariance of the multiset of rows under a transformation `T` of row values gives the
fibre-count hypothesis used above. -/
lemma rowFib_card_of_rows_multiset_eq
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (T : (Fin 10 → Fin 10) → Fin 10 → Fin 10)
    (hT : Function.Injective T)
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.map (fun i => T (A i)) (Finset.univ : Finset (Fin (3 * 10))).val)
    (r : Fin 10 → Fin 10) : (rowFib A (T r)).card = (rowFib A r).card := by
  classical
  have h1 := congrArg (Multiset.count (T r)) hsym
  rw [Multiset.count_map, Multiset.count_map] at h1
  have e1 : Multiset.filter (fun i => A i = T r) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.filter (fun a => T r = A a) (Finset.univ : Finset (Fin (3 * 10))).val :=
    Multiset.filter_congr (fun i _ => eq_comm)
  have e2 : Multiset.filter (fun a => T r = T (A a)) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.filter (fun i => A i = r) (Finset.univ : Finset (Fin (3 * 10))).val :=
    Multiset.filter_congr (fun i _ => ⟨fun h => (hT h).symm, fun h => by rw [h]⟩)
  show (Multiset.filter (fun i => A i = T r) (Finset.univ : Finset (Fin (3 * 10))).val).card
      = (Multiset.filter (fun i => A i = r) (Finset.univ : Finset (Fin (3 * 10))).val).card
  rw [e1, h1, e2]

/-- **Theorem A.**  No `A ∈ URS(10,3)` has a symbol symmetry of order `5`: if `c` is a
permutation of the ten symbols of order `5`, the multiset of rows of `A` is *not* invariant
under relabelling every entry by `c`. -/
theorem no_order_five_symmetry
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (c : Equiv.Perm (Fin 10)) (hc : orderOf c = 5)
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.map (fun i => Psi c (A i)) (Finset.univ : Finset (Fin (3 * 10))).val) :
    False := by
  have hc5 : c ^ 5 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hT5 : ∀ r, (Psi c)^[5] r = r := by
    intro r; rw [Psi_iterate, hc5]; rfl
  obtain ⟨rho, hrho5, hcomm⟩ := exists_rowPerm A (Psi c)
    (rowFib_card_of_rows_multiset_eq A (Psi c) (Psi_injective c) hsym) hT5
  exact no_order_five_symbol_symmetry A hA c hc rho hrho5 (fun i j => congrFun (hcomm i) j)

/-- **Column counterpart of Theorem A.**  No `A ∈ URS(10,3)` has a column symmetry of order
`5`: if `d` is a permutation of the ten columns of order `5`, the multiset of rows of `A` is
*not* invariant under permuting the positions of every row by `d`. -/
theorem no_order_five_column_symmetry_multiset
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (d : Equiv.Perm (Fin 10)) (hd : orderOf d = 5)
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.map (fun i => Chi d (A i)) (Finset.univ : Finset (Fin (3 * 10))).val) :
    False := by
  have hd5 : d ^ 5 = 1 := by rw [← hd]; exact pow_orderOf_eq_one d
  have hT5 : ∀ r, (Chi d)^[5] r = r := by
    intro r; rw [Chi_iterate, hd5]; rfl
  obtain ⟨rho, hrho5, hcomm⟩ := exists_rowPerm A (Chi d)
    (rowFib_card_of_rows_multiset_eq A (Chi d) (Chi_injective d) hsym) hT5
  exact no_order_five_column_symmetry A hA d hd rho hrho5 (fun i j => congrFun (hcomm i) j)

end URS
