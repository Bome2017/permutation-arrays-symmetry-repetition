import RequestProject.URSRelabel
import RequestProject.URSSymmetryOrders
import RequestProject.URSInverse

/-!
# From four class exclusions to a trivial symmetry group at `URS(10,3)`

Let `A ∈ URS(10,3)` and let `c` be a *symbol symmetry* of `A`: relabelling every entry of `A`
by `c` leaves the multiset of the 30 rows unchanged (`URS.RowsInvariant A c`).

This file machine-checks the reduction step of campaign CMP-006: if the four conjugacy classes
of prime-order symmetries that survive the divisibility results are excluded, then `c = 1`.
The exclusions enter as explicit **hypotheses** of the theorem — they are discharged
computationally, by checked DRAT refutations of the corresponding SAT instances
(`run003/SYMMETRY_EXCLUSION.md`), not inside Lean.

The reduction itself is unconditional and uses only previously proved results:

* `URS.orderOf_symbol_symmetry_dvd_thirty` — `ord(c)` divides `30`;
* `URS.no_order_five_symmetry` — Theorem A, no symmetry of order `5`;
* `URS.no_order_two_symmetry_with_fixed_symbol` — an order-`2` symmetry fixes no symbol,
  so its cycle type is `2⁵`;
* `URS.cycleType_of_orderOf_three` — an order-`3` element of `S₁₀` has cycle type `3ᵏ`,
  `k ∈ {1,2,3}`.

Because only the conjugacy class of `c` matters (`URS.exists_conj_normal_form` together with
`Equiv.Perm.isConj_iff_cycleType_eq`, packaged here as
`URS.exists_normal_form_of_cycleType_eq`), it is legitimate to state the four exclusions in
terms of cycle types, which is exactly what the four SAT instances decide.

Main results.

* `URS.rowsInvariant_pow` — powers of a symbol symmetry are symbol symmetries.
* `URS.exists_normal_form_of_cycleType_eq` — a symmetry may be replaced by any permutation
  with the same cycle type, at the cost of relabelling the matrix.
* `URS.symbol_symmetry_trivial` — the reduction: the four class exclusions force `c = 1`.
* `URS.column_symmetry_trivial` — the column counterpart, obtained from the symbol version
  through closure of `URS(n, λ)` under inverting the rows (`URS.MemURS_rowInvOf`).
-/

namespace URS

open Finset

variable {n lam : ℕ}

/-- Powers of a symbol symmetry are again symbol symmetries. -/
theorem rowsInvariant_pow {A : Fin (lam * n) → Fin n → Fin n} {c : Equiv.Perm (Fin n)}
    (h : RowsInvariant A c) : ∀ k : ℕ, RowsInvariant A (c ^ k) := by
  intro k
  induction k with
  | zero => simp [RowsInvariant]
  | succ k ih =>
      have h2 := congrArg (Multiset.map (fun r : Fin n → Fin n => fun j => c (r j))) ih
      rw [Multiset.map_map, Multiset.map_map] at h2
      have h3 : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (lam * n))).val
          = Multiset.map (fun i => fun j => c ((c ^ k) (A i j)))
              (Finset.univ : Finset (Fin (lam * n))).val := h.trans h2
      refine h3.trans ?_
      refine congrArg (fun f => Multiset.map f (Finset.univ : Finset (Fin (lam * n))).val) ?_
      funext i j
      rw [pow_succ']
      rfl

/-- A symbol symmetry may be replaced by any permutation with the same cycle type, at the cost
of relabelling the matrix. -/
theorem exists_normal_form_of_cycleType_eq {A : Fin (lam * n) → Fin n → Fin n}
    (hA : MemURS n lam A) {c c₀ : Equiv.Perm (Fin n)} (hcyc : c.cycleType = c₀.cycleType)
    (hsym : RowsInvariant A c) :
    ∃ A' : Fin (lam * n) → Fin n → Fin n, MemURS n lam A' ∧ RowsInvariant A' c₀ :=
  exists_conj_normal_form hA (Equiv.Perm.isConj_iff_cycleType_eq.2 hcyc) hsym

/-- An order-`2` permutation of `Fin 10` without fixed points has cycle type `2⁵`. -/
theorem cycleType_of_orderOf_two_of_no_fixed (c : Equiv.Perm (Fin 10)) (hc : orderOf c = 2)
    (hfix : ∀ x : Fin 10, c x ≠ x) : c.cycleType = Multiset.replicate 5 2 := by
  have hlcm : c.cycleType.lcm = 2 := by rw [Equiv.Perm.lcm_cycleType, hc]
  have hall : ∀ x ∈ c.cycleType, x = 2 := by
    intro x hx
    have h2 : 2 ≤ x := c.two_le_of_mem_cycleType hx
    have hdvd : x ∣ 2 := hlcm ▸ Multiset.dvd_lcm hx
    have hx2 : x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hrep : c.cycleType = Multiset.replicate c.cycleType.card 2 :=
    Multiset.eq_replicate.2 ⟨rfl, hall⟩
  have hsupp : c.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hfix x]
  have hsum : c.cycleType.sum = 10 := by
    rw [Equiv.Perm.sum_cycleType, hsupp]
    simp
  have hcard : c.cycleType.card * 2 = 10 := by
    rw [hrep] at hsum
    simpa [Multiset.sum_replicate] using hsum
  have : c.cycleType.card = 5 := by omega
  rw [hrep, this]

/-- **The reduction of campaign CMP-006.**  Assume that no member of `URS(10,3)` admits a
symbol symmetry of cycle type `2⁵`, nor one of cycle type `3ᵏ` for `k ∈ {1,2,3}` (the four
classes refuted by checked DRAT certificates).  Then every symbol symmetry of every
`A ∈ URS(10,3)` is the identity. -/
theorem symbol_symmetry_trivial
    (hC2 : ∀ A' : Fin (3 * 10) → Fin 10 → Fin 10, MemURS 10 3 A' →
      ∀ c' : Equiv.Perm (Fin 10), c'.cycleType = Multiset.replicate 5 2 → ¬ RowsInvariant A' c')
    (hC3 : ∀ A' : Fin (3 * 10) → Fin 10 → Fin 10, MemURS 10 3 A' →
      ∀ c' : Equiv.Perm (Fin 10), ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) →
        c'.cycleType = Multiset.replicate k 3 → ¬ RowsInvariant A' c')
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (c : Equiv.Perm (Fin 10)) (hsym : RowsInvariant A c) : c = 1 := by
  by_contra hc1
  have hd30 : orderOf c ∣ 30 := orderOf_symbol_symmetry_dvd_thirty A hA c hsym
  have hd1 : orderOf c ≠ 1 := fun h => hc1 (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hp30 : p ∣ 30 := hpd.trans hd30
  have hple : p ≤ 30 := Nat.le_of_dvd (by norm_num) hp30
  -- the prime is 2, 3 or 5
  have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    interval_cases p <;> revert hp hp30 <;> decide
  -- the corresponding power of `c` has order `p` and is again a symmetry
  set b : Equiv.Perm (Fin 10) := c ^ (orderOf c / p) with hb
  have hdiv : orderOf c / p ≠ 0 := by
    have hpos : 0 < orderOf c := orderOf_pos c
    have : p ≤ orderOf c := Nat.le_of_dvd hpos hpd
    have := Nat.div_pos this hp.pos
    omega
  have hbord : orderOf b = p := by
    rw [hb, orderOf_pow_of_dvd hdiv (Nat.div_dvd_of_dvd hpd)]
    exact Nat.div_div_self hpd (orderOf_pos c).ne'
  have hbsym : RowsInvariant A b := rowsInvariant_pow hsym _
  rcases hp235 with hp2 | hp3 | hp5
  · -- order 2 : cycle type `2⁵`
    subst hp2
    have hfix : ∀ x : Fin 10, b x ≠ x := by
      intro x hx
      exact no_order_two_symmetry_with_fixed_symbol A hA b hbord x hx hbsym
    exact hC2 A hA b (cycleType_of_orderOf_two_of_no_fixed b hbord hfix) hbsym
  · -- order 3 : cycle type `3ᵏ`
    subst hp3
    obtain ⟨k, hk, hcyc⟩ := cycleType_of_orderOf_three b hbord
    exact hC3 A hA b k hk hcyc hbsym
  · -- order 5 : Theorem A
    subst hp5
    exact no_order_five_symmetry A hA b hbord hbsym

/-! ### The exclusions in the form the certificates establish them -/

/-- The class exclusions in the form the certificates establish: for a cycle type `t`, **one**
explicit representative `c₀` of that class such that no member of `URS(10,3)` is invariant
under relabelling the symbols by `c₀`.  Each of the four SAT instances decides exactly this,
for one fixed permutation. -/
def ClassExcluded (t : Multiset ℕ) : Prop :=
  ∃ c₀ : Equiv.Perm (Fin 10), c₀.cycleType = t ∧
    ∀ A : Fin (3 * 10) → Fin 10 → Fin 10, MemURS 10 3 A → ¬ RowsInvariant A c₀

/-- Excluding one representative excludes its whole conjugacy class: the bridge from what a
certificate says to what the reduction needs, proved in Lean. -/
theorem not_rowsInvariant_of_classExcluded {t : Multiset ℕ} (h : ClassExcluded t)
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (c : Equiv.Perm (Fin 10)) (hcyc : c.cycleType = t) : ¬ RowsInvariant A c := by
  obtain ⟨c₀, hc₀, hexc⟩ := h
  intro hsym
  obtain ⟨A', hA', hsym'⟩ := exists_normal_form_of_cycleType_eq hA (hcyc.trans hc₀.symm) hsym
  exact hexc A' hA' hsym'

/-- **Fidelity form of the reduction.**  The premises are exactly what the four certificates
establish — one representative permutation per class — and the conclusion is that every symbol
symmetry of every `A ∈ URS(10,3)` is the identity. -/
theorem symbol_symmetry_trivial_of_classExcluded
    (hC2 : ClassExcluded (Multiset.replicate 5 2))
    (hC3 : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) → ClassExcluded (Multiset.replicate k 3))
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (c : Equiv.Perm (Fin 10)) (hsym : RowsInvariant A c) : c = 1 :=
  symbol_symmetry_trivial
    (fun A' hA' c' hcyc => not_rowsInvariant_of_classExcluded hC2 A' hA' c' hcyc)
    (fun A' hA' c' k hk hcyc => not_rowsInvariant_of_classExcluded (hC3 k hk) A' hA' c' hcyc)
    A hA c hsym

/-! ### The column counterpart -/

/-- The multiset of rows of `A` is invariant under permuting the columns by `d`. -/
def ColsInvariant (A : Fin (lam * n) → Fin n → Fin n) (d : Equiv.Perm (Fin n)) : Prop :=
  Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (lam * n))).val
    = Multiset.map (fun i => (fun j => A i (d j))) (Finset.univ : Finset (Fin (lam * n))).val

/-- The inverse of a row, as a total function on `Fin n → Fin n` (the junk value on
non-bijective arguments is irrelevant: every row of a member of `URS(n, λ)` is bijective). -/
noncomputable def rowInv (r : Fin n → Fin n) : Fin n → Fin n :=
  if h : Function.Bijective r then fun j => (Equiv.ofBijective r h).symm j else r

lemma rowInv_eq_iff {r : Fin n → Fin n} (h : Function.Bijective r) (j q : Fin n) :
    rowInv r j = q ↔ r q = j := by
  simp only [rowInv, dif_pos h]
  constructor
  · intro hq; rw [← hq]; exact (Equiv.ofBijective r h).apply_symm_apply j
  · intro hq; rw [← hq]; exact (Equiv.ofBijective r h).symm_apply_apply q

lemma apply_rowInv {r : Fin n → Fin n} (h : Function.Bijective r) (j : Fin n) :
    r (rowInv r j) = j := (rowInv_eq_iff h j _).mp rfl

/-- On the rows of `A`, `rowInv` computes the rows of `URS.rowInvOf A`. -/
lemma rowInv_eq_rowInvOf {A : Fin (lam * n) → Fin n → Fin n}
    (h : ∀ i, Function.Bijective (A i)) (i : Fin (lam * n)) :
    rowInv (A i) = rowInvOf A h i := by
  funext j
  exact (rowInv_eq_iff (h i) j _).mpr ((rowInvOf_eq_iff h i j _).mp rfl)

/-- Precomposing a row with a column permutation `d` postcomposes its inverse with `d⁻¹`. -/
lemma rowInv_comp {r : Fin n → Fin n} (h : Function.Bijective r) (d : Equiv.Perm (Fin n)) :
    rowInv (fun j => r (d j)) = fun j => d⁻¹ (rowInv r j) := by
  have hbij : Function.Bijective (fun j => r (d j)) := h.comp d.bijective
  funext j
  refine (rowInv_eq_iff hbij j _).mpr ?_
  simp [apply_rowInv h j]

/-- A column symmetry `d` of `A` is a symbol symmetry `d⁻¹` of the row-wise inverse of `A`. -/
theorem rowsInvariant_rowInvOf_of_colsInvariant {A : Fin (lam * n) → Fin n → Fin n}
    (hA : MemURS n lam A) {d : Equiv.Perm (Fin n)} (hd : ColsInvariant A d) :
    RowsInvariant (rowInvOf A (fun i => row_bijective hA.1 i)) d⁻¹ := by
  classical
  set h : ∀ i, Function.Bijective (A i) := fun i => row_bijective hA.1 i with hh
  have hmap := congrArg (Multiset.map (rowInv (n := n))) hd
  rw [Multiset.map_map, Multiset.map_map] at hmap
  have hL : Multiset.map (fun i => rowInv (A i)) (Finset.univ : Finset (Fin (lam * n))).val
      = Multiset.map (fun i => rowInvOf A h i) (Finset.univ : Finset (Fin (lam * n))).val :=
    Multiset.map_congr rfl (fun i _ => rowInv_eq_rowInvOf h i)
  have hR : Multiset.map (fun i => rowInv (fun j => A i (d j)))
        (Finset.univ : Finset (Fin (lam * n))).val
      = Multiset.map (fun i => (fun j => d⁻¹ (rowInvOf A h i j)))
        (Finset.univ : Finset (Fin (lam * n))).val := by
    refine Multiset.map_congr rfl (fun i _ => ?_)
    rw [rowInv_comp (h i) d, rowInv_eq_rowInvOf h i]
  simpa [RowsInvariant, Function.comp_def, hL, hR] using hmap

/-- **The column counterpart of the reduction.**  Under the same four class exclusions, every
column symmetry of every `A ∈ URS(10,3)` is the identity. -/
theorem column_symmetry_trivial
    (hC2 : ∀ A' : Fin (3 * 10) → Fin 10 → Fin 10, MemURS 10 3 A' →
      ∀ c' : Equiv.Perm (Fin 10), c'.cycleType = Multiset.replicate 5 2 → ¬ RowsInvariant A' c')
    (hC3 : ∀ A' : Fin (3 * 10) → Fin 10 → Fin 10, MemURS 10 3 A' →
      ∀ c' : Equiv.Perm (Fin 10), ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) →
        c'.cycleType = Multiset.replicate k 3 → ¬ RowsInvariant A' c')
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (d : Equiv.Perm (Fin 10)) (hsym : ColsInvariant A d) : d = 1 := by
  have hinv : d⁻¹ = 1 :=
    symbol_symmetry_trivial hC2 hC3 _ (MemURS_rowInvOf hA) d⁻¹
      (rowsInvariant_rowInvOf_of_colsInvariant hA hsym)
  simpa using congrArg (fun g : Equiv.Perm (Fin 10) => g⁻¹) hinv

/-- Fidelity form of the column reduction, from the same representative-level exclusions. -/
theorem column_symmetry_trivial_of_classExcluded
    (hC2 : ClassExcluded (Multiset.replicate 5 2))
    (hC3 : ∀ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3) → ClassExcluded (Multiset.replicate k 3))
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (d : Equiv.Perm (Fin 10)) (hsym : ColsInvariant A d) : d = 1 :=
  column_symmetry_trivial
    (fun A' hA' c' hcyc => not_rowsInvariant_of_classExcluded hC2 A' hA' c' hcyc)
    (fun A' hA' c' k hk hcyc => not_rowsInvariant_of_classExcluded (hC3 k hk) A' hA' c' hcyc)
    A hA d hsym

end URS
