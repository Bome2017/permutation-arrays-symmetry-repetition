import RequestProject.URS

/-!
# `URS(n, λ)` is closed under inverting the rows

Every row of a generalized Latin rectangle is a permutation of the symbols.  Replacing each
row by its inverse permutation exchanges the roles of "column index" and "symbol"; the three
defining conditions of `URS(n, λ)` are preserved (Definition 1's two conditions swap, and
pairwise reflection symmetry is carried to itself with the roles of columns and symbols
interchanged).

As a consequence, the order-`5` obstruction `URS.no_order_five_symbol_symmetry` has a
column-symmetry counterpart: no `A ∈ URS(10,3)` is invariant under permuting the columns by
a permutation of order `5`.
-/

namespace URS

open Finset

variable {n lam : ℕ}

/-- Rows of a generalized Latin rectangle are permutations of the symbol set. -/
theorem row_bijective {A : Fin (lam * n) → Fin n → Fin n} (hA : IsGenLatinRect n lam A)
    (i : Fin (lam * n)) : Function.Bijective (A i) :=
  Finite.injective_iff_bijective.mp (row_injective hA i)

/-- The row-wise inverse of `A`: row `i` of `rowInvOf A h` is the inverse of the permutation
given by row `i` of `A`. -/
noncomputable def rowInvOf (A : Fin (lam * n) → Fin n → Fin n)
    (h : ∀ i, Function.Bijective (A i)) : Fin (lam * n) → Fin n → Fin n :=
  fun i j => (Equiv.ofBijective (A i) (h i)).symm j

lemma rowInvOf_eq_iff {A : Fin (lam * n) → Fin n → Fin n} (h : ∀ i, Function.Bijective (A i))
    (i : Fin (lam * n)) (j q : Fin n) : rowInvOf A h i j = q ↔ A i q = j := by
  constructor
  · intro hq
    rw [rowInvOf] at hq
    rw [← hq]
    exact (Equiv.ofBijective (A i) (h i)).apply_symm_apply j
  · intro hq
    rw [rowInvOf, ← hq]
    exact (Equiv.ofBijective (A i) (h i)).symm_apply_apply q

/-- `URS(n, λ)` is closed under inverting the rows. -/
theorem MemURS_rowInvOf {A : Fin (lam * n) → Fin n → Fin n} (hA : MemURS n lam A) :
    MemURS n lam (rowInvOf A (fun i => row_bijective hA.1 i)) := by
  classical
  obtain ⟨hGLR, hPRS⟩ := hA
  set h := fun i => row_bijective hGLR i with hh
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j q
    have : (Finset.univ.filter (fun i => rowInvOf A h i j = q))
        = Finset.univ.filter (fun i => A i q = j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowInvOf_eq_iff]
    rw [this]
    exact hGLR.1 q j
  · intro i q
    have : (Finset.univ.filter (fun j => rowInvOf A h i j = q)) = {A i q} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        rowInvOf_eq_iff]
      exact eq_comm
    rw [this, Finset.card_singleton]
  · intro j₁ j₂ hj p q hpq
    have e1 : (Finset.univ.filter (fun i => rowInvOf A h i j₁ = p ∧ rowInvOf A h i j₂ = q))
        = Finset.univ.filter (fun i => A i p = j₁ ∧ A i q = j₂) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowInvOf_eq_iff]
    have e2 : (Finset.univ.filter (fun i => rowInvOf A h i j₁ = q ∧ rowInvOf A h i j₂ = p))
        = Finset.univ.filter (fun i => A i p = j₂ ∧ A i q = j₁) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowInvOf_eq_iff]
      tauto
    rw [e1, e2]
    exact hPRS p q hpq j₁ j₂ hj

/-- **Column counterpart of the main obstruction.**  No member of `URS(10,3)` is invariant
under permuting the columns by a permutation `d` of order `5`, where invariance is realised
by a permutation `rho` of the rows with `rho ^ 5 = 1`. -/
theorem no_order_five_column_symmetry
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (d : Equiv.Perm (Fin 10)) (hd : orderOf d = 5)
    (rho : Equiv.Perm (Fin (3 * 10))) (hrho : rho ^ 5 = 1)
    (hcomm : ∀ i j, A (rho i) j = A i (d j)) : False := by
  classical
  set h := fun i => row_bijective hA.1 i with hh
  have hd' : orderOf d⁻¹ = 5 := by rw [orderOf_inv]; exact hd
  refine no_order_five_symbol_symmetry (rowInvOf A h) (MemURS_rowInvOf hA) d⁻¹ hd' rho hrho ?_
  intro i j
  have key : A (rho i) (rowInvOf A h (rho i) j) = j :=
    (rowInvOf_eq_iff h (rho i) j _).mp rfl
  rw [hcomm i (rowInvOf A h (rho i) j)] at key
  have h2 : rowInvOf A h i j = d (rowInvOf A h (rho i) j) :=
    (rowInvOf_eq_iff h i j _).mpr key
  rw [h2]
  simp

end URS
