import Mathlib

/-!
# Uniform reflection-symmetric generalized Latin rectangles: `URS(n, λ)`

This file formalizes the frozen definitions of `URS(n, λ)` (Definitions 1, 3, 4 of the
source, with `μ = 1`) and proves an obstruction at the parameters `(n, λ) = (10, 3)`:

* `URS.no_order_five_symbol_symmetry` — no `A ∈ URS(10,3)` is invariant, as a multiset of
  rows, under relabelling the symbols by a permutation of order `5`.
* `URS.no_MatG_mem` — consequently the `Mat[G]` subcase of `URS(10,3)` is **empty**:
  there is no subgroup `G ≤ S₁₀` of order `30` with `Mat[G] ∈ URS(10,3)`.

## Proof sketch

Let `c` have order `5` and let `ρ` be an order-dividing-`5` permutation of the `30` rows
with `A (ρ i) j = c (A i j)`.  Then:

* `ρ` has no fixed point (a fixed row would force `c = 1`), so every `⟨ρ⟩`-orbit of rows
  has exactly `5` elements and there are exactly `6` orbits;
* `c` has no fixed point (a fixed symbol `x` would make the `3`-element row set
  `{i : A i 0 = x}` a union of `5`-element orbits), so `c` has exactly two orbits
  `O₀, O₁` of size `5` on the symbols;
* writing `E s` for `s ∈ O₁`, the count `#{i : E (A i j)}` is `5 · 3 = 15` for every
  column `j`, and `#{i : E (A i j₁) ∧ E (A i j₂)}` is even for `j₁ ≠ j₂` because
  reflection symmetry pairs `(p,q)` with `(q,p)`;
* both counts are `5` times the corresponding counts over orbit representatives, so over
  `𝔽₂` the ten vectors `v j : Reps → 𝔽₂`, `v j r = E (A r j)`, satisfy
  `⟨v j, v j⟩ = 1` and `⟨v j₁, v j₂⟩ = 0`.  An orthonormal family of size `10` in a space
  of size `2^6` gives a surjection `𝔽₂^6 ↠ 𝔽₂^10`, hence `2^10 ≤ 2^6`.
-/

namespace URS

open Finset

/-! ## The frozen definitions -/

/-- Definition 1 (with `μ = 1`): `A` is a generalized Latin rectangle, i.e. every symbol
occurs exactly `lam` times in each column and exactly once in each row. -/
def IsGenLatinRect (n lam : ℕ) (A : Fin (lam * n) → Fin n → Fin n) : Prop :=
  (∀ j : Fin n, ∀ q : Fin n, #{i | A i j = q} = lam) ∧
  (∀ i : Fin (lam * n), ∀ q : Fin n, #{j | A i j = q} = 1)

/-- Definition 3: `A` is pairwise reflection-symmetric. -/
def IsPairwiseReflSymm (n lam : ℕ) (A : Fin (lam * n) → Fin n → Fin n) : Prop :=
  ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∀ p q : Fin n, p ≠ q →
    #{i | A i j₁ = p ∧ A i j₂ = q} = #{i | A i j₁ = q ∧ A i j₂ = p}

/-- Definition 4: `A ∈ URS(n, lam)` (with `μ = 1`). -/
def MemURS (n lam : ℕ) (A : Fin (lam * n) → Fin n → Fin n) : Prop :=
  IsGenLatinRect n lam A ∧ IsPairwiseReflSymm n lam A

/-- Definition 8: `Mat[G]` for a subgroup `G ≤ S_n` of order `lam * n`, with the rows
indexed through a chosen bijection `e`. -/
def MatOfSubgroup {n lam : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (e : Fin (lam * n) ≃ G) : Fin (lam * n) → Fin n → Fin n :=
  fun i j => ((e i : Equiv.Perm (Fin n))) j

/-- Rows of a generalized Latin rectangle are injective. -/
theorem row_injective {n lam : ℕ} {A : Fin (lam * n) → Fin n → Fin n}
    (hA : IsGenLatinRect n lam A) (i : Fin (lam * n)) : Function.Injective (A i) := by
  intro j₁ j₂ h
  by_contra hne
  have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => A i j = A i j₁) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · rfl
    · exact h.symm
  have h2 : ({j₁, j₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun j => A i j = A i j₁)).card = 1 := hA.2 i (A i j₁)
  omega

/-! ## Orbits of a permutation of order dividing five -/

section Orb

variable {N : ℕ}

/-- The `⟨rho⟩`-orbit of `i`, for a permutation with `rho ^ 5 = 1`. -/
def orb5 (rho : Equiv.Perm (Fin N)) (i : Fin N) : Finset (Fin N) :=
  (Finset.range 5).image (fun k => (rho ^ k) i)

lemma self_mem_orb5 (rho : Equiv.Perm (Fin N)) (i : Fin N) : i ∈ orb5 rho i := by
  simp only [orb5, Finset.mem_image, Finset.mem_range]
  exact ⟨0, by norm_num, by simp⟩

lemma pow_mod5 {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1) (a : ℕ) :
    rho ^ a = rho ^ (a % 5) := by
  conv_lhs => rw [← Nat.div_add_mod a 5]
  rw [pow_add, pow_mul, h5, one_pow, one_mul]

lemma orb5_eq {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1) {i i' : Fin N}
    (h : i' ∈ orb5 rho i) : orb5 rho i' = orb5 rho i := by
  simp only [orb5, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  ext x
  simp only [orb5, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨(m + k) % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← pow_mod5 h5, pow_add]
    simp [Equiv.Perm.mul_apply]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨(m + 5 - k) % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← pow_mod5 h5]
    have hmk : m + 5 - k + k = m + 5 := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_add, hmk, pow_add, h5]
    simp

lemma pow_mul_fix {rho : Equiv.Perm (Fin N)} {i : Fin N} {m : ℕ} (key : (rho ^ m) i = i) :
    ∀ u : ℕ, (rho ^ (u * m)) i = i := by
  intro u
  induction u with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, key, ih]

lemma no_small_period {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1)
    (hfree : ∀ i : Fin N, rho i ≠ i) (i : Fin N) {m : ℕ} (hm0 : 0 < m) (hm5 : m < 5) :
    (rho ^ m) i ≠ i := by
  intro key
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u * m % 5 = 1 := by
    interval_cases m
    · exact ⟨1, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨4, by norm_num⟩
  have h2 := pow_mul_fix key u
  rw [pow_mod5 h5, hu, pow_one] at h2
  exact hfree i h2

lemma card_orb5 {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1)
    (hfree : ∀ i : Fin N, rho i ≠ i) (i : Fin N) : (orb5 rho i).card = 5 := by
  rw [orb5, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only at hab
  set m := (5 - b + a) % 5 with hmdef
  have hkey : (rho ^ m) i = i := by
    rw [hmdef, ← pow_mod5 h5, pow_add, Equiv.Perm.mul_apply, hab, ← Equiv.Perm.mul_apply,
      ← pow_add]
    have h5b : 5 - b + b = 5 := by omega
    rw [h5b, h5]; rfl
  by_contra hne
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (by rw [hmdef] at h; omega) hne
    · exact h
  exact no_small_period h5 hfree i hm0 (Nat.mod_lt _ (by norm_num)) hkey

/-- The chosen representative of the `⟨rho⟩`-orbit of `i`: its least element. -/
noncomputable def repOf (rho : Equiv.Perm (Fin N)) (i : Fin N) : Fin N :=
  (orb5 rho i).min' ⟨i, self_mem_orb5 rho i⟩

/-- The set of orbit representatives. -/
noncomputable def Reps (rho : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun i => repOf rho i = i)

lemma repOf_mem (rho : Equiv.Perm (Fin N)) (i : Fin N) : repOf rho i ∈ orb5 rho i :=
  Finset.min'_mem _ _

lemma repOf_congr {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1) {i i' : Fin N}
    (h : i' ∈ orb5 rho i) : repOf rho i' = repOf rho i := by
  unfold repOf; congr 1; exact orb5_eq h5 h

lemma repOf_mem_Reps {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1) (i : Fin N) :
    repOf rho i ∈ Reps rho := by
  simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and]
  exact repOf_congr h5 (repOf_mem rho i)

lemma fiber_mem {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1) {r : Fin N}
    (hr : repOf rho r = r) (i : Fin N) : repOf rho i = r ↔ i ∈ orb5 rho r := by
  refine ⟨fun h => ?_, fun h => by rw [repOf_congr h5 h, hr]⟩
  have h1 : r ∈ orb5 rho i := h ▸ repOf_mem rho i
  rw [orb5_eq h5 h1]; exact self_mem_orb5 rho i

lemma pred_const_on_orb5 {rho : Equiv.Perm (Fin N)} (P : Fin N → Prop)
    (hP : ∀ i, P (rho i) ↔ P i) {r i : Fin N} (h : i ∈ orb5 rho r) : (P i ↔ P r) := by
  simp only [orb5, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨k, _, rfl⟩ := h
  clear * - hP
  induction k with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hP]; exact ih

/-- Counting a `⟨rho⟩`-invariant predicate: the total is `5` times the count over
orbit representatives. -/
lemma count_orbits {rho : Equiv.Perm (Fin N)} (h5 : rho ^ 5 = 1)
    (hfree : ∀ i : Fin N, rho i ≠ i) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ i, P (rho i) ↔ P i) :
    (Finset.univ.filter P).card = 5 * ((Reps rho).filter P).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun i => repOf rho i) (t := Reps rho) (fun x _ => repOf_mem_Reps h5 x)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hfil : (Finset.univ.filter P).filter (fun i => repOf rho i = r)
      = (orb5 rho r).filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber_mem h5 hr]
    tauto
  rw [hfil]
  by_cases hPr : P r
  · have h2 : (orb5 rho r).filter P = orb5 rho r :=
      Finset.filter_true_of_mem (fun x hx => (pred_const_on_orb5 P hP hx).mpr hPr)
    rw [h2, card_orb5 h5 hfree, if_pos hPr]; ring
  · have h2 : (orb5 rho r).filter P = ∅ :=
      Finset.filter_false_of_mem (fun x hx hPx => hPr ((pred_const_on_orb5 P hP hx).mp hPx))
    rw [h2, if_neg hPr]; simp

end Orb

/-! ## The obstruction at `(n, λ) = (10, 3)` -/

/-- **Main obstruction.**  No member of `URS(10,3)` is invariant under relabelling the
symbols by a permutation of order `5`.  Invariance is expressed by a permutation `rho` of
the rows with `rho ^ 5 = 1` that realises the relabelling. -/
theorem no_order_five_symbol_symmetry
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (c : Equiv.Perm (Fin 10)) (hc : orderOf c = 5)
    (rho : Equiv.Perm (Fin (3 * 10))) (hrho : rho ^ 5 = 1)
    (hcomm : ∀ i j, A (rho i) j = c (A i j)) : False := by
  classical
  obtain ⟨hGLR, hPRS⟩ := hA
  have hc5 : c ^ 5 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hcne : c ≠ 1 := by
    intro h; rw [h] at hc; simp at hc
  -- `rho` is fixed-point free
  have hrhofree : ∀ i, rho i ≠ i := by
    intro i hi
    apply hcne
    apply Equiv.ext
    intro s
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp (row_injective hGLR i)) s
    have h1 := hcomm i j
    rw [hi, hj] at h1
    simpa using h1.symm
  -- `c` is fixed-point free
  have hcfree : ∀ x, c x ≠ x := by
    intro x hx
    have hinv : ∀ i, (A (rho i) 0 = x) ↔ (A i 0 = x) := by
      intro i
      rw [hcomm i 0]
      constructor
      · intro h; exact c.injective (by rw [h, hx])
      · intro h; rw [h, hx]
    have h2 := count_orbits hrho hrhofree (fun i => A i 0 = x) hinv
    rw [hGLR.1 0 x] at h2
    omega
  -- the two symbol orbits of `c`; `Q` is the complement of the orbit of `0`
  set O : Finset (Fin 10) := orb5 c 0 with hO
  have hcardO : O.card = 5 := card_orb5 hc5 hcfree 0
  have hOc : ∀ s, c s ∈ O ↔ s ∈ O := by
    intro s
    have h2 : c s ∈ orb5 c s := by
      simp only [orb5, Finset.mem_image, Finset.mem_range]
      exact ⟨1, by norm_num, by simp⟩
    constructor
    · intro h
      have h1 : orb5 c (c s) = O := orb5_eq hc5 h
      have h3 : orb5 c s = orb5 c (c s) := (orb5_eq hc5 h2).symm
      rw [← h1, ← h3]; exact self_mem_orb5 c s
    · intro h
      have h1 : orb5 c s = O := orb5_eq hc5 h
      rw [← h1]; exact h2
  set Q : Finset (Fin 10) := Oᶜ with hQ
  have hQcard : Q.card = 5 := by
    rw [hQ, Finset.card_compl, hcardO]; simp
  have hQc : ∀ s, c s ∈ Q ↔ s ∈ Q := by
    intro s
    simp only [hQ, Finset.mem_compl, not_iff_not]
    exact hOc s
  -- every column contains `15` symbols from `Q`
  have hcol : ∀ j : Fin 10, (Finset.univ.filter (fun i => A i j ∈ Q)).card = 15 := by
    intro j
    have hmem : Set.MapsTo (fun i => A i j)
        (↑(Finset.univ.filter (fun i => A i j ∈ Q)) : Set (Fin (3 * 10))) (↑Q : Set (Fin 10)) := by
      intro i hi
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    have hterm : ∀ q ∈ Q,
        ((Finset.univ.filter (fun i => A i j ∈ Q)).filter (fun i => A i j = q)).card = 3 := by
      intro q hq
      have heq : (Finset.univ.filter (fun i => A i j ∈ Q)).filter (fun i => A i j = q)
          = Finset.univ.filter (fun i => A i j = q) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hq, h⟩⟩
      rw [heq]; exact hGLR.1 j q
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hQcard, smul_eq_mul]
  -- the number of rows with symbols from `Q` in two distinct columns is even
  have hpair : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ →
      2 ∣ (Finset.univ.filter (fun i => A i j₁ ∈ Q ∧ A i j₂ ∈ Q)).card := by
    intro j₁ j₂ hj
    have hmem : Set.MapsTo (fun i => (A i j₁, A i j₂))
        (↑(Finset.univ.filter (fun i => A i j₁ ∈ Q ∧ A i j₂ ∈ Q)) : Set (Fin (3 * 10)))
        (↑(Q ×ˢ Q) : Set (Fin 10 × Fin 10)) := by
      intro i hi
      have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h.1, h.2⟩)
    have hsum : (Finset.univ.filter (fun i => A i j₁ ∈ Q ∧ A i j₂ ∈ Q)).card
        = ∑ pq ∈ Q ×ˢ Q,
            (Finset.univ.filter (fun i => A i j₁ = pq.1 ∧ A i j₂ = pq.2)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmem]
      refine Finset.sum_congr rfl (fun pq hpq => ?_)
      obtain ⟨p, q⟩ := pq
      have hpq' := Finset.mem_product.mp hpq
      simp only at hpq'
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by rw [h1]; exact hpq'.1, by rw [h2]; exact hpq'.2⟩, h1, h2⟩
    rw [← ZMod.natCast_eq_zero_iff _ 2, hsum, Nat.cast_sum]
    refine Finset.sum_involution (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_ ?_
    · intro a _
      have hEq : (Finset.univ.filter (fun i => A i j₁ = a.2 ∧ A i j₂ = a.1)).card
          = (Finset.univ.filter (fun i => A i j₁ = a.1 ∧ A i j₂ = a.2)).card := by
        by_cases h : a.1 = a.2
        · rw [h]
        · exact (hPRS j₁ j₂ hj a.1 a.2 h).symm
      show ((Finset.univ.filter (fun i => A i j₁ = a.1 ∧ A i j₂ = a.2)).card : ZMod 2)
          + ((Finset.univ.filter (fun i => A i j₁ = a.2 ∧ A i j₂ = a.1)).card : ZMod 2) = 0
      rw [hEq, ← two_mul]
      simp [show (2 : ZMod 2) = 0 by decide]
    · intro a _ hne hEqa
      apply hne
      have h12 : a.1 = a.2 := (congrArg Prod.fst hEqa).symm
      have hzero : (Finset.univ.filter (fun i => A i j₁ = a.1 ∧ A i j₂ = a.2)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2
        exact absurd (row_injective hGLR i (by rw [h1, h2]; exact h12)) hj
      show ((Finset.univ.filter (fun i => A i j₁ = a.1 ∧ A i j₂ = a.2)).card : ZMod 2) = 0
      rw [hzero]; simp
    · intro a ha
      have h := Finset.mem_product.mp ha
      exact Finset.mem_product.mpr ⟨h.2, h.1⟩
    · intro a _; rfl
  -- there are exactly six `⟨rho⟩`-orbits of rows
  have hRcard : (Reps rho).card = 6 := by
    have h1 := count_orbits hrho hrhofree (fun _ : Fin (3 * 10) => True) (fun _ => Iff.rfl)
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- the ten `𝔽₂`-vectors indexed by columns are orthonormal
  obtain ⟨v, hv⟩ : ∃ v : Fin 10 → Fin (3 * 10) → ZMod 2,
      ∀ j i, v j i = if A i j ∈ Q then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hinner : ∀ j₁ j₂ : Fin 10,
      (∑ r ∈ Reps rho, v j₁ r * v j₂ r) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have hprod : ∀ r, v j₁ r * v j₂ r = if (A r j₁ ∈ Q ∧ A r j₂ ∈ Q) then 1 else 0 := by
      intro r
      rw [hv, hv]
      by_cases h1 : A r j₁ ∈ Q <;> by_cases h2 : A r j₂ ∈ Q <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun r _ => hprod r), Finset.sum_boole]
    have hinv : ∀ i, (A (rho i) j₁ ∈ Q ∧ A (rho i) j₂ ∈ Q) ↔ (A i j₁ ∈ Q ∧ A i j₂ ∈ Q) := by
      intro i; rw [hcomm i j₁, hcomm i j₂, hQc, hQc]
    have hco := count_orbits hrho hrhofree (fun i => A i j₁ ∈ Q ∧ A i j₂ ∈ Q) hinv
    by_cases hjj : j₁ = j₂
    · subst hjj
      have hsame : (Finset.univ.filter (fun i => A i j₁ ∈ Q ∧ A i j₁ ∈ Q))
          = Finset.univ.filter (fun i => A i j₁ ∈ Q) := by
        ext i; simp only [Finset.mem_filter, and_self]
      rw [hsame, hcol j₁] at hco
      have h3 : ((Reps rho).filter (fun i => A i j₁ ∈ Q ∧ A i j₁ ∈ Q)).card = 3 := by omega
      rw [h3, if_pos rfl]
      decide
    · have hdvd := hpair j₁ j₂ hjj
      rw [hco] at hdvd
      have h2 : 2 ∣ ((Reps rho).filter (fun i => A i j₁ ∈ Q ∧ A i j₂ ∈ Q)).card := by omega
      rw [if_neg hjj]
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr h2
  have hinner' : ∀ j₁ j₂ : Fin 10,
      (∑ r ∈ (Reps rho).attach, v j₁ (r : Fin (3 * 10)) * v j₂ (r : Fin (3 * 10)))
        = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    rw [Finset.sum_attach (Reps rho) (fun r => v j₁ r * v j₂ r)]
    exact hinner j₁ j₂
  -- hence a surjection `𝔽₂^6 ↠ 𝔽₂^10`
  have hsurj : Function.Surjective
      (fun (u : ↥(Reps rho) → ZMod 2) (j : Fin 10) =>
        ∑ r ∈ (Reps rho).attach, u r * v j (r : Fin (3 * 10))) := by
    intro y
    refine ⟨fun r => ∑ j : Fin 10, y j * v j (r : Fin (3 * 10)), ?_⟩
    funext k
    show (∑ r ∈ (Reps rho).attach,
        (∑ j : Fin 10, y j * v j (r : Fin (3 * 10))) * v k (r : Fin (3 * 10))) = y k
    have step : ∀ r ∈ (Reps rho).attach,
        (∑ j : Fin 10, y j * v j (r : Fin (3 * 10))) * v k (r : Fin (3 * 10))
          = ∑ j : Fin 10, y j * (v j (r : Fin (3 * 10)) * v k (r : Fin (3 * 10))) := by
      intro r _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl step, Finset.sum_comm]
    have hj : ∀ j : Fin 10,
        (∑ r ∈ (Reps rho).attach, y j * (v j (r : Fin (3 * 10)) * v k (r : Fin (3 * 10))))
          = if j = k then y j else 0 := by
      intro j
      rw [← Finset.mul_sum, hinner' j k]
      by_cases h : j = k <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hj j)]
    simp
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, hRcard, Fintype.card_fin,
    ZMod.card] at hle
  norm_num at hle

/-- **The `Mat[G]` subcase of `URS(10,3)` is empty.**  There is no subgroup `G ≤ S₁₀` of
order `30` with `Mat[G] ∈ URS(10,3)`; the order-`30` hypothesis is carried by the
bijection `e : Fin (3 * 10) ≃ G` that indexes the rows. -/
theorem no_MatG_mem (G : Subgroup (Equiv.Perm (Fin 10))) (e : Fin (3 * 10) ≃ G) :
    ¬ MemURS 10 3 (MatOfSubgroup G e) := by
  intro hA
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = 30 := by
    have h := Fintype.card_congr e
    simpa using h.symm
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) 5 (by rw [hcard]; norm_num)
  have hc : orderOf ((x : Equiv.Perm (Fin 10))) = 5 := by rw [Subgroup.orderOf_coe, hx]
  have hx5 : x ^ 5 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  set rho : Equiv.Perm (Fin (3 * 10)) := e.trans ((Equiv.mulLeft x).trans e.symm) with hrhodef
  have hrhoapp : ∀ i, rho i = e.symm (x * e i) := fun _ => rfl
  have hpow : ∀ k (i : Fin (3 * 10)), (rho ^ k) i = e.symm (x ^ k * e i) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ t ih =>
        intro i
        rw [pow_succ, Equiv.Perm.mul_apply, ih, hrhoapp i, Equiv.apply_symm_apply,
          ← mul_assoc, ← pow_succ]
  have hrho5 : rho ^ 5 = 1 := by
    apply Equiv.ext
    intro i
    rw [hpow 5 i, hx5, one_mul, Equiv.symm_apply_apply]
    rfl
  have hcomm : ∀ i j, MatOfSubgroup G e (rho i) j
      = (x : Equiv.Perm (Fin 10)) (MatOfSubgroup G e i j) := by
    intro i j
    simp only [MatOfSubgroup, hrhoapp i, Equiv.apply_symm_apply]
    rfl
  exact no_order_five_symbol_symmetry _ hA _ hc rho hrho5 hcomm

end URS
