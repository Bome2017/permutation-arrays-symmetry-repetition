import RequestProject.URS

/-!
# From multiset symmetry to an `m`-periodic row permutation, for any period `m`

`RequestProject/URSRowSymmetry.lean` builds a five-periodic permutation of the rows out of the
invariance of the multiset of rows under a five-periodic transformation of row values.  Here
the same construction is carried out for an arbitrary period `m` and an arbitrary index type
`Fin N`, since the symmetry orders relevant at `URS(10,3)` are `2`, `3` and `6` as well as `5`.

The construction: order the rows carrying a fixed value increasingly and send the `k`-th such
row to the `k`-th row carrying the transformed value.  The two fibres have the same size by
hypothesis, and after `m` steps the value has returned to its original one while the position
`k` never moved, so the map is the identity.
-/

namespace URS

open Finset

section Periodic

variable {N : ℕ} {α : Type*} [DecidableEq α] (A : Fin N → α) (T : α → α)

/-- The rows of `A` carrying a prescribed value. -/
def fib (r : α) : Finset (Fin N) := Finset.univ.filter (fun i => A i = r)

/-- The rows carrying a prescribed value, listed in increasing order. -/
def fibList (r : α) : List (Fin N) := (fib A r).sort (· ≤ ·)

/-- The position of a row among all rows carrying the same value. -/
def fibRank (i : Fin N) : ℕ := (fibList A (A i)).idxOf i

lemma length_fibList (r : α) : (fibList A r).length = (fib A r).card := Finset.length_sort _

lemma mem_fibList_iff {r : α} {i : Fin N} : i ∈ fibList A r ↔ A i = r := by
  simp [fibList, fib, Finset.mem_sort]

lemma fibRank_lt (i : Fin N) : fibRank A i < (fibList A (A i)).length :=
  List.idxOf_lt_length_iff.mpr (mem_fibList_iff A |>.mpr rfl)

lemma row_eq_of_fibRank_eq {i₁ i₂ : Fin N} (hv : A i₁ = A i₂)
    (hr : fibRank A i₁ = fibRank A i₂) : i₁ = i₂ := by
  have h1 : i₁ ∈ fibList A (A i₁) := mem_fibList_iff A |>.mpr rfl
  rw [fibRank, fibRank, hv] at hr
  rw [hv] at h1
  exact (List.idxOf_inj h1).mp hr

/-- The candidate row permutation: send a row to the row of the transformed value sitting in
the same position among equal rows. -/
def step (i : Fin N) : Fin N := (fibList A (T (A i))).getD (fibRank A i) i

variable (hsym : ∀ r : α, (fib A (T r)).card = (fib A r).card)

include hsym

lemma fibRank_lt_target (i : Fin N) : fibRank A i < (fibList A (T (A i))).length := by
  rw [length_fibList, hsym (A i), ← length_fibList]
  exact fibRank_lt A i

lemma step_mem (i : Fin N) : step A T i ∈ fibList A (T (A i)) := by
  rw [step, List.getD_eq_getElem _ _ (fibRank_lt_target A T hsym i)]
  exact List.getElem_mem _

lemma A_step (i : Fin N) : A (step A T i) = T (A i) :=
  mem_fibList_iff A |>.mp (step_mem A T hsym i)

lemma fibRank_step (i : Fin N) : fibRank A (step A T i) = fibRank A i := by
  rw [fibRank, A_step A T hsym i, step, List.getD_eq_getElem _ _ (fibRank_lt_target A T hsym i)]
  exact List.Nodup.idxOf_getElem (Finset.sort_nodup _ _) _ _

lemma A_step_iterate (k : ℕ) (i : Fin N) : A ((step A T)^[k] i) = T^[k] (A i) := by
  induction k generalizing i with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih (step A T i), A_step A T hsym i,
        ← Function.iterate_succ_apply]

lemma fibRank_iterate (k : ℕ) (i : Fin N) : fibRank A ((step A T)^[k] i) = fibRank A i := by
  induction k generalizing i with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply, ih (step A T i), fibRank_step A T hsym i]

lemma step_iterate_period {m : ℕ} (hTm : ∀ r, T^[m] r = r) (i : Fin N) :
    (step A T)^[m] i = i := by
  refine row_eq_of_fibRank_eq A ?_ (fibRank_iterate A T hsym m i)
  rw [A_step_iterate A T hsym m i, hTm]

/-- An `m`-periodic transformation of the row values that preserves the number of rows of each
value is realised by an `m`-periodic permutation of the rows. -/
theorem exists_rowPerm_of_period {m : ℕ} (hm : 0 < m) (hTm : ∀ r, T^[m] r = r) :
    ∃ rho : Equiv.Perm (Fin N), rho ^ m = 1 ∧ ∀ i, A (rho i) = T (A i) := by
  have hper := step_iterate_period A T hsym hTm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hleft : Function.LeftInverse ((step A T)^[m']) (step A T) := by
    intro i
    have h := hper i
    rwa [Function.iterate_add_apply _ m' 1] at h
  have hright : Function.RightInverse ((step A T)^[m']) (step A T) := by
    intro i
    have h := hper i
    rwa [show m' + 1 = 1 + m' from by omega, Function.iterate_add_apply] at h
  refine ⟨⟨step A T, (step A T)^[m'], hleft, hright⟩, ?_, ?_⟩
  · have happ : ∀ i, (⟨step A T, (step A T)^[m'], hleft, hright⟩ :
        Equiv.Perm (Fin N)) i = step A T i := fun _ => rfl
    have hpow : ∀ (k : ℕ) (i : Fin N),
        ((⟨step A T, (step A T)^[m'], hleft, hright⟩ : Equiv.Perm (Fin N)) ^ k) i
          = (step A T)^[k] i := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ t ih =>
          intro i
          rw [pow_succ, Equiv.Perm.mul_apply, ih, happ i, ← Function.iterate_succ_apply]
    apply Equiv.ext
    intro i
    rw [hpow (m' + 1) i, hper i]
    rfl
  · intro i
    exact A_step A T hsym i

end Periodic

/-- Invariance of the multiset of rows under a transformation `T` of row values gives the
fibre-count hypothesis. -/
lemma fib_card_of_rows_multiset_eq {N : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin N → α) (T : α → α) (hT : Function.Injective T)
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin N)).val
      = Multiset.map (fun i => T (A i)) (Finset.univ : Finset (Fin N)).val)
    (r : α) : (fib A (T r)).card = (fib A r).card := by
  classical
  have h1 := congrArg (Multiset.count (T r)) hsym
  rw [Multiset.count_map, Multiset.count_map] at h1
  have e1 : Multiset.filter (fun i => A i = T r) (Finset.univ : Finset (Fin N)).val
      = Multiset.filter (fun a => T r = A a) (Finset.univ : Finset (Fin N)).val :=
    Multiset.filter_congr (fun i _ => eq_comm)
  have e2 : Multiset.filter (fun a => T r = T (A a)) (Finset.univ : Finset (Fin N)).val
      = Multiset.filter (fun i => A i = r) (Finset.univ : Finset (Fin N)).val :=
    Multiset.filter_congr (fun i _ => ⟨fun h => (hT h).symm, fun h => by rw [h]⟩)
  show (Multiset.filter (fun i => A i = T r) (Finset.univ : Finset (Fin N)).val).card
      = (Multiset.filter (fun i => A i = r) (Finset.univ : Finset (Fin N)).val).card
  rw [e1, h1, e2]

end URS
