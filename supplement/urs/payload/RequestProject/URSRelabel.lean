import RequestProject.URSRowSymmetry

/-!
# Relabelling symbols, and the reduction of symbol symmetries to conjugacy classes

`URS(n, λ)` is invariant under relabelling the symbols: composing every entry with a
permutation `g` of `[n]` again gives a member of `URS(n, λ)`, and a symbol symmetry `c` of the
original becomes the conjugate symmetry `g c g⁻¹` of the relabelled matrix.

Consequently, when one asks whether some `A ∈ URS(n, λ)` admits a symbol symmetry of a given
order, only the **conjugacy class** — equivalently, by `Equiv.Perm.isConj_iff_cycleType_eq`,
the cycle type — of the symmetry matters.  At `n = 10` an element of order `3` has cycle type
`3^k` with `k ∈ {1,2,3}`, so there are exactly three classes to consider.

Main results.

* `URS.MemURS_relabel` — `URS(n, λ)` is closed under relabelling symbols.
* `URS.rowsInvariant_relabel` — the symmetry is carried to its conjugate.
* `URS.exists_conj_normal_form` — a symmetry may be replaced by any conjugate of it.
* `URS.cycleType_of_orderOf_three` — an order-`3` permutation of `Fin 10` has cycle type
  `Multiset.replicate k 3` with `k = 1`, `2` or `3`.
-/

namespace URS

open Finset

variable {n lam : ℕ}

/-- Relabel every entry of `A` by the symbol permutation `g`. -/
def relabel (g : Equiv.Perm (Fin n)) (A : Fin (lam * n) → Fin n → Fin n) :
    Fin (lam * n) → Fin n → Fin n := fun i j => g (A i j)

/-- Relabelling symbols by `g` maps `URS(n, lam)` to itself. -/
theorem MemURS_relabel {A : Fin (lam * n) → Fin n → Fin n} (hA : MemURS n lam A)
    (g : Equiv.Perm (Fin n)) : MemURS n lam (relabel g A) := by
  obtain ⟨⟨hcol, hrow⟩, hrefl⟩ := hA
  refine ⟨⟨fun j q => ?_, fun i q => ?_⟩, fun j₁ j₂ hj p q hpq => ?_⟩
  · have : ∀ i, (relabel g A i j = q) ↔ (A i j = g.symm q) := by
      intro i; constructor
      · intro h; simpa [relabel] using congrArg g.symm h
      · intro h; simp [relabel, h]
    simpa [Finset.filter_congr fun i _ => this i] using hcol j (g.symm q)
  · have : ∀ j, (relabel g A i j = q) ↔ (A i j = g.symm q) := by
      intro j; constructor
      · intro h; simpa [relabel] using congrArg g.symm h
      · intro h; simp [relabel, h]
    simpa [Finset.filter_congr fun j _ => this j] using hrow i (g.symm q)
  · have hpq' : g.symm p ≠ g.symm q := fun h => hpq (by simpa using congrArg g h)
    have e1 : ∀ i, (relabel g A i j₁ = p ∧ relabel g A i j₂ = q) ↔
        (A i j₁ = g.symm p ∧ A i j₂ = g.symm q) := by
      intro i
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa [relabel] using congrArg g.symm h1,
               by simpa [relabel] using congrArg g.symm h2⟩
      · rintro ⟨h1, h2⟩; simp [relabel, h1, h2]
    have e2 : ∀ i, (relabel g A i j₁ = q ∧ relabel g A i j₂ = p) ↔
        (A i j₁ = g.symm q ∧ A i j₂ = g.symm p) := by
      intro i
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa [relabel] using congrArg g.symm h1,
               by simpa [relabel] using congrArg g.symm h2⟩
      · rintro ⟨h1, h2⟩; simp [relabel, h1, h2]
    rw [Finset.filter_congr fun i _ => e1 i, Finset.filter_congr fun i _ => e2 i]
    exact hrefl j₁ j₂ hj (g.symm p) (g.symm q) hpq'

/-- The multiset of rows of `A` is invariant under relabelling every entry by `c`. -/
def RowsInvariant (A : Fin (lam * n) → Fin n → Fin n) (c : Equiv.Perm (Fin n)) : Prop :=
  Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (lam * n))).val
    = Multiset.map (fun i => (fun j => c (A i j))) (Finset.univ : Finset (Fin (lam * n))).val

/-- Relabelling by `g` turns a symbol symmetry `c` into the conjugate symmetry `g c g⁻¹`. -/
theorem rowsInvariant_relabel {A : Fin (lam * n) → Fin n → Fin n} {c : Equiv.Perm (Fin n)}
    (h : RowsInvariant A c) (g : Equiv.Perm (Fin n)) :
    RowsInvariant (relabel g A) (g * c * g⁻¹) := by
  have h' := congrArg (Multiset.map (fun r : Fin n → Fin n => (fun j => g (r j)))) h
  simpa [RowsInvariant, relabel, Multiset.map_map, Function.comp_def,
    Equiv.Perm.mul_apply] using h'

/-- A symbol symmetry may be replaced by any conjugate of it, at the cost of relabelling the
matrix.  Hence only the conjugacy class of the symmetry matters. -/
theorem exists_conj_normal_form {A : Fin (lam * n) → Fin n → Fin n} (hA : MemURS n lam A)
    {c c₀ : Equiv.Perm (Fin n)} (hconj : IsConj c c₀) (hsym : RowsInvariant A c) :
    ∃ A' : Fin (lam * n) → Fin n → Fin n, MemURS n lam A' ∧ RowsInvariant A' c₀ := by
  obtain ⟨u, hu⟩ := hconj
  refine ⟨relabel (u : Equiv.Perm (Fin n)) A, MemURS_relabel hA _, ?_⟩
  have : (u : Equiv.Perm (Fin n)) * c * (u : Equiv.Perm (Fin n))⁻¹ = c₀ := by
    have := hu
    simp only [SemiconjBy] at this
    calc (u : Equiv.Perm (Fin n)) * c * (u : Equiv.Perm (Fin n))⁻¹
        = ((u : Equiv.Perm (Fin n)) * c) * (u : Equiv.Perm (Fin n))⁻¹ := rfl
      _ = (c₀ * (u : Equiv.Perm (Fin n))) * (u : Equiv.Perm (Fin n))⁻¹ := by rw [this]
      _ = c₀ := by group
  simpa [this] using rowsInvariant_relabel hsym (u : Equiv.Perm (Fin n))

/-- An element of order `3` in `Equiv.Perm (Fin 10)` has cycle type `3^k` with `k ∈ {1,2,3}`:
there are exactly three conjugacy classes of order-`3` symbol symmetries at `n = 10`. -/
theorem cycleType_of_orderOf_three (c : Equiv.Perm (Fin 10)) (hc : orderOf c = 3) :
    ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) ∧ c.cycleType = Multiset.replicate k 3 := by
  have hlcm : c.cycleType.lcm = 3 := by rw [Equiv.Perm.lcm_cycleType, hc]
  -- every cycle length divides 3 and is at least 2, hence equals 3
  have hall : ∀ x ∈ c.cycleType, x = 3 := by
    intro x hx
    have h2 : 2 ≤ x := c.two_le_of_mem_cycleType hx
    have hdvd : x ∣ 3 := hlcm ▸ Multiset.dvd_lcm hx
    have hx3 : x ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases x
    · exact absurd hdvd (by decide)
    · rfl
  have hrep : c.cycleType = Multiset.replicate c.cycleType.card 3 :=
    Multiset.eq_replicate.2 ⟨rfl, hall⟩
  refine ⟨c.cycleType.card, ?_, hrep⟩
  -- the sum of the cycle lengths is at most 10, so at most three cycles
  have hsum : c.cycleType.sum ≤ 10 := by
    have := c.sum_cycleType
    have hle := Finset.card_le_univ c.support
    simpa [this] using hle
  have hsum' : c.cycleType.card * 3 ≤ 10 := by
    rw [hrep] at hsum
    simpa [Multiset.sum_replicate, mul_comm] using hsum
  have hpos : 0 < c.cycleType.card := by
    rcases Nat.eq_zero_or_pos c.cycleType.card with h | h
    · exfalso
      have : c.cycleType = 0 := by rw [hrep, h]; rfl
      have : c = 1 := by
        simpa using Equiv.Perm.cycleType_eq_zero.mp this
      rw [this] at hc; simp at hc
    · exact h
  omega

end URS
