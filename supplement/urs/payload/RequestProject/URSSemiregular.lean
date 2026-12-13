import RequestProject.URSRelabel
import RequestProject.URSPeriodic

/-!
# The semiregular reduction: quotienting `URS(10,3)` by an involutive symbol symmetry

Suppose some `A ∈ URS(10,3)` has its multiset of rows invariant under relabelling the symbols
by a fixed-point-free involution `c` (`URS.RowsInvariant A c`).  Then the ten symbols fall into
five `c`-orbits, the thirty rows fall into fifteen `⟨ρ⟩`-orbits for the induced row involution
`ρ`, and pushing the matrix forward along both quotients produces a `15 × 10` matrix over five
symbols which satisfies the three defining conditions with `λ = 3` and row multiplicity
`μ = 2`.

Formally: `URS.exists_memURSGen_five_three_two_of_symmetry` produces a member of
`URS(5, 3, μ = 2)` — the object `URS.MemURSGen 5 3 2`, which is Definitions 1, 3 and 4 of the
frozen record with a general row multiplicity.  At `μ = 1` that definition *is* the frozen one
(`URS.memURSGen_one`).

Status.  This is a structural lemma about the target, not a step in the reported chain: the
class of fixed-point-free involutive symmetries at `(10,3)` is excluded outright by a checked
DRAT certificate (`run003/SYMMETRY_EXCLUSION.md`), so nothing depends on this file.

Main results.

* `URS.MemURSGen` — the definitions with a general row multiplicity `μ`.
* `URS.memURSGen_one` — fidelity: at `μ = 1` this is the frozen definition.
* `URS.card_half_of_involution` — a set stable under a fixed-point-free involution meets the
  "lower half" in exactly half of its elements.
* `URS.exists_memURSGen_five_three_two_of_symmetry` — the reduction.
-/

namespace URS

open Finset

/-! ### The definitions with a general row multiplicity -/

/-- Definition 1 with a general row multiplicity: `B` is a generalized Latin rectangle with
parameters `(n, lam, mu)` — every symbol occurs exactly `lam` times in each column and exactly
`mu` times in each row. -/
def IsGenLatinRectGen (n lam mu : ℕ) (B : Fin (lam * n) → Fin (mu * n) → Fin n) : Prop :=
  (∀ j : Fin (mu * n), ∀ q : Fin n, #{i | B i j = q} = lam) ∧
  (∀ i : Fin (lam * n), ∀ q : Fin n, #{j | B i j = q} = mu)

/-- Definition 3 with a general row multiplicity: `B` is pairwise reflection-symmetric. -/
def IsPairwiseReflSymmGen (n lam mu : ℕ) (B : Fin (lam * n) → Fin (mu * n) → Fin n) : Prop :=
  ∀ j₁ j₂ : Fin (mu * n), j₁ ≠ j₂ → ∀ p q : Fin n, p ≠ q →
    #{i | B i j₁ = p ∧ B i j₂ = q} = #{i | B i j₁ = q ∧ B i j₂ = p}

/-- Definition 4 with a general row multiplicity: `B ∈ URS(n, lam, mu)`. -/
def MemURSGen (n lam mu : ℕ) (B : Fin (lam * n) → Fin (mu * n) → Fin n) : Prop :=
  IsGenLatinRectGen n lam mu B ∧ IsPairwiseReflSymmGen n lam mu B

/-- Fidelity check: at `mu = 1` the general definition *is* the frozen definition. -/
theorem memURSGen_one (A : Fin (3 * 10) → Fin 10 → Fin 10) :
    MemURSGen 10 3 1 A ↔ MemURS 10 3 A := Iff.rfl

/-! ### Transversals of a fixed-point-free involution -/

section Involution

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

omit [Fintype ι] in
/-- A set stable under a fixed-point-free involution `f` contains exactly half of its elements
below their image. -/
theorem card_half_of_involution (f : ι → ι) (hinv : ∀ i, f (f i) = i) (hfree : ∀ i, f i ≠ i)
    (S : Finset ι) (hS : ∀ i ∈ S, f i ∈ S) :
    2 * (S.filter (fun i => i < f i)).card = S.card := by
  classical
  have hinj : Function.Injective f := by
    intro a b h
    have := congrArg f h
    rwa [hinv, hinv] at this
  have himg : (S.filter (fun i => i < f i)).image f = S.filter (fun i => ¬ (i < f i)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨haS, hab⟩, rfl⟩
      refine ⟨hS a haS, ?_⟩
      rw [hinv a]
      exact not_lt.2 (le_of_lt hab)
    · rintro ⟨hxS, hx⟩
      refine ⟨f x, ⟨hS x hxS, ?_⟩, hinv x⟩
      rw [hinv x]
      exact lt_of_le_of_ne (not_lt.1 hx) (hfree x)
  have hcards : (S.filter (fun i => i < f i)).card
      = (S.filter (fun i => ¬ (i < f i))).card := by
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun i => i < f i)
  omega

end Involution

/-- Counting through the order isomorphism `Fin m ≃o T` that lists a finset of size `m`. -/
theorem card_filter_orderIsoOfFin {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {m : ℕ} (T : Finset ι) (h : T.card = m) (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun k : Fin m => P ((T.orderIsoOfFin h k : ι)))).card
      = (T.filter P).card := by
  classical
  refine Finset.card_bij (fun k _ => ((T.orderIsoOfFin h k : ι))) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨(T.orderIsoOfFin h k).2, hk⟩
  · intro a _ b _ hab
    exact (T.orderIsoOfFin h).injective (Subtype.ext hab)
  · intro b hb
    simp only [Finset.mem_filter] at hb
    refine ⟨(T.orderIsoOfFin h).symm ⟨b, hb.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.apply_symm_apply]
      exact hb.2
    · simp

/-! ### Splitting a count along the fibres of the symbol quotient -/

/-- Splitting a one-column count along a two-element fibre. -/
theorem card_split_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Fin 10) (r r' : Fin 10) (hr : r ≠ r')
    (qm : Fin 10 → Fin 5) (Q : Fin 5) (hf : ∀ x, qm x = Q ↔ (x = r ∨ x = r')) :
    (Finset.univ.filter (fun i => qm (u i) = Q)).card
      = (Finset.univ.filter (fun i => u i = r)).card
        + (Finset.univ.filter (fun i => u i = r')).card := by
  classical
  have hset : Finset.univ.filter (fun i => qm (u i) = Q)
      = (Finset.univ.filter (fun i => u i = r)) ∪ (Finset.univ.filter (fun i => u i = r')) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hf]
  have hd : Disjoint (Finset.univ.filter (fun i => u i = r))
      (Finset.univ.filter (fun i => u i = r')) := by
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i h1 h2
    exact hr (h1.symm.trans h2)
  rw [hset, Finset.card_union_of_disjoint hd]

/-- Splitting a two-column count along two two-element fibres. -/
theorem card_split_fiber_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → Fin 10) (p p' q q' : Fin 10) (hp : p ≠ p') (hq : q ≠ q')
    (qm : Fin 10 → Fin 5) (P Q : Fin 5)
    (hfp : ∀ x, qm x = P ↔ (x = p ∨ x = p'))
    (hfq : ∀ x, qm x = Q ↔ (x = q ∨ x = q')) :
    (Finset.univ.filter (fun i => qm (u i) = P ∧ qm (v i) = Q)).card
      = (Finset.univ.filter (fun i => u i = p ∧ v i = q)).card
        + (Finset.univ.filter (fun i => u i = p ∧ v i = q')).card
        + ((Finset.univ.filter (fun i => u i = p' ∧ v i = q)).card
        + (Finset.univ.filter (fun i => u i = p' ∧ v i = q')).card) := by
  classical
  set X1 := Finset.univ.filter (fun i => u i = p ∧ v i = q) with hX1
  set X2 := Finset.univ.filter (fun i => u i = p ∧ v i = q') with hX2
  set X3 := Finset.univ.filter (fun i => u i = p' ∧ v i = q) with hX3
  set X4 := Finset.univ.filter (fun i => u i = p' ∧ v i = q') with hX4
  have hset : Finset.univ.filter (fun i => qm (u i) = P ∧ qm (v i) = Q)
      = (X1 ∪ X2) ∪ (X3 ∪ X4) := by
    ext i
    simp only [hX1, hX2, hX3, hX4, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, hfp, hfq]
    tauto
  have hd12 : Disjoint X1 X2 := by
    simp only [hX1, hX2, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro i ⟨-, h2⟩ ⟨-, h4⟩
    exact hq (h2.symm.trans h4)
  have hd34 : Disjoint X3 X4 := by
    simp only [hX3, hX4, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro i ⟨-, h2⟩ ⟨-, h4⟩
    exact hq (h2.symm.trans h4)
  have hd : Disjoint (X1 ∪ X2) (X3 ∪ X4) := by
    simp only [hX1, hX2, hX3, hX4, Finset.disjoint_left, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rintro i (⟨h1, -⟩ | ⟨h1, -⟩) (⟨h3, -⟩ | ⟨h3, -⟩) <;> exact hp (h1.symm.trans h3)
  rw [hset, Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hd34]

/-! ### The symbol quotient of a fixed-point-free involution of `Fin 10` -/

section SymbolQuotient

variable (c : Equiv.Perm (Fin 10))

/-- The representative of the `c`-orbit of `x`: the smaller of `x` and `c x`. -/
def orbBase (x : Fin 10) : Fin 10 := if x < c x then x else c x

variable {c}

theorem orbBase_lt (hcc : ∀ x, c (c x) = x) (hfree : ∀ x, c x ≠ x) (x : Fin 10) :
    orbBase c x < c (orbBase c x) := by
  unfold orbBase
  by_cases h : x < c x
  · simp [h]
  · have hlt : c x < x := lt_of_le_of_ne (not_lt.1 h) (hfree x)
    simp only [h, if_false, hcc x]
    exact hlt

theorem orbBase_cases (x : Fin 10) : orbBase c x = x ∨ orbBase c x = c x := by
  unfold orbBase
  by_cases h : x < c x <;> simp [h]

theorem orbBase_c (hcc : ∀ x, c (c x) = x) (hfree : ∀ x, c x ≠ x) (x : Fin 10) :
    orbBase c (c x) = orbBase c x := by
  unfold orbBase
  by_cases h : x < c x
  · have h' : ¬ (c x < c (c x)) := by rw [hcc x]; exact not_lt.2 (le_of_lt h)
    rw [if_neg h', if_pos h, hcc x]
  · have hlt : c x < x := lt_of_le_of_ne (not_lt.1 h) (hfree x)
    have h' : c x < c (c x) := by rw [hcc x]; exact hlt
    rw [if_pos h', if_neg h]

theorem orbBase_eq_iff (hcc : ∀ x, c (c x) = x) (hfree : ∀ x, c x ≠ x) (x y : Fin 10) :
    orbBase c x = orbBase c y ↔ (y = x ∨ y = c x) := by
  constructor
  · intro h
    have hy : y = orbBase c y ∨ y = c (orbBase c y) := by
      rcases orbBase_cases (c := c) y with h1 | h1
      · exact Or.inl h1.symm
      · right; rw [h1, hcc y]
    rcases orbBase_cases (c := c) x with hx | hx <;> rw [h] at * <;> rcases hy with hy | hy
    · exact Or.inl (by rw [hy, ← h, hx])
    · exact Or.inr (by rw [hy, ← h, hx])
    · exact Or.inr (by rw [hy, ← h, hx])
    · left
      rw [hy, ← h, hx, hcc x]
  · rintro (rfl | rfl)
    · rfl
    · exact (orbBase_c hcc hfree x).symm

end SymbolQuotient

/-! ### The reduction -/

/-- **The semiregular reduction.**  If some `A ∈ URS(10,3)` has its multiset of rows invariant
under relabelling the symbols by a fixed-point-free involution `c`, then `URS(5, 3, μ = 2)` is
non-empty: the quotient of `A` by the symmetry is a member of it. -/
theorem exists_memURSGen_five_three_two_of_symmetry
    (A : Fin (3 * 10) → Fin 10 → Fin 10) (hA : MemURS 10 3 A)
    (c : Equiv.Perm (Fin 10)) (hc2 : c ^ 2 = 1) (hcfree : ∀ x, c x ≠ x)
    (hsym : RowsInvariant A c) :
    ∃ Phi : Fin (3 * 5) → Fin (2 * 5) → Fin 5, MemURSGen 5 3 2 Phi := by
  classical
  obtain ⟨⟨hcol, hrow⟩, hrefl⟩ := hA
  have hcc : ∀ x, c (c x) = x := by
    intro x
    have : (c * c) x = x := by rw [← sq, hc2]; rfl
    simpa [Equiv.Perm.mul_apply] using this
  -- the symbol quotient
  set R : Finset (Fin 10) := Finset.univ.filter (fun y : Fin 10 => y < c y) with hR
  have hRstab : ∀ x ∈ (Finset.univ : Finset (Fin 10)), c x ∈ Finset.univ := by simp
  have hRcard : R.card = 5 := by
    have h := card_half_of_involution (⇑c) hcc hcfree Finset.univ hRstab
    rw [← hR] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  set qm : Fin 10 → Fin 5 := fun x => (R.orderIsoOfFin hRcard).symm
    ⟨orbBase c x, by
      simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact orbBase_lt hcc hcfree x⟩ with hqm
  have hqm_eq : ∀ x y, qm x = qm y ↔ orbBase c x = orbBase c y := by
    intro x y
    constructor
    · intro h
      have := (R.orderIsoOfFin hRcard).symm.injective h
      exact congrArg Subtype.val this
    · intro h
      simp only [hqm]
      congr 1
      exact Subtype.ext h
  have hqm_c : ∀ x, qm (c x) = qm x := by
    intro x
    exact (hqm_eq _ _).2 (orbBase_c hcc hcfree x)
  -- every fibre of `qm` is a `c`-orbit `{r, c r}`
  have hfiber : ∀ Q : Fin 5, ∃ r : Fin 10, c r ≠ r ∧ ∀ x, qm x = Q ↔ (x = r ∨ x = c r) := by
    intro Q
    refine ⟨((R.orderIsoOfFin hRcard) Q : Fin 10), fun h => hcfree _ h, ?_⟩
    set r : Fin 10 := ((R.orderIsoOfFin hRcard) Q : Fin 10) with hr
    have hrR : r ∈ R := ((R.orderIsoOfFin hRcard) Q).2
    have hrlt : r < c r := by
      simpa only [hR, Finset.mem_filter, Finset.mem_univ, true_and] using hrR
    have hbr : orbBase c r = r := by unfold orbBase; simp [hrlt]
    have hqr : qm r = Q := by
      simp only [hqm, hbr]
      have : (⟨r, by simpa only [hR, Finset.mem_filter, Finset.mem_univ, true_and] using hrlt⟩ :
          {x // x ∈ R}) = (R.orderIsoOfFin hRcard) Q := Subtype.ext rfl
      rw [this]
      exact (R.orderIsoOfFin hRcard).symm_apply_apply Q
    intro x
    rw [← hqr, hqm_eq]
    rw [hbr]
    constructor
    · intro h
      exact (orbBase_eq_iff hcc hcfree r x).1 (by rw [hbr]; exact h.symm)
    · intro h
      have hx := (orbBase_eq_iff hcc hcfree r x).2 h
      rw [hbr] at hx
      exact hx.symm
  -- the induced involution of the rows
  set Trow : (Fin 10 → Fin 10) → (Fin 10 → Fin 10) := fun r => fun j => c (r j) with hTrow
  have hTinj : Function.Injective Trow := by
    intro a b h
    funext j
    have := congrFun h j
    simpa [hTrow] using this
  have hT2 : ∀ r, Trow^[2] r = r := by
    intro r
    funext j
    simp [hTrow, Function.iterate_succ_apply, hcc]
  have hsym' : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.map (fun i => Trow (A i)) (Finset.univ : Finset (Fin (3 * 10))).val := hsym
  have hfibcard := fib_card_of_rows_multiset_eq (fun i => A i) Trow hTinj hsym'
  obtain ⟨rho, hrho2, hrhoA⟩ :=
    exists_rowPerm_of_period (fun i => A i) Trow hfibcard (by norm_num) hT2
  have hrhoentry : ∀ i j, A (rho i) j = c (A i j) := by
    intro i j
    have := congrFun (hrhoA i) j
    simpa [hTrow] using this
  have hrhoinv : ∀ i, rho (rho i) = i := by
    intro i
    have : (rho * rho) i = i := by rw [← sq, hrho2]; rfl
    simpa [Equiv.Perm.mul_apply] using this
  have hrhofree : ∀ i, rho i ≠ i := by
    intro i h
    have := hrhoentry i ⟨0, by norm_num⟩
    rw [h] at this
    exact hcfree _ this.symm
  -- the row transversal
  set Tr : Finset (Fin (3 * 10)) := Finset.univ.filter (fun i => i < rho i) with hTr
  have hTrcard : Tr.card = 15 := by
    have h := card_half_of_involution (⇑rho) hrhoinv hrhofree Finset.univ (by simp)
    rw [← hTr] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  set rep : Fin 15 → Fin (3 * 10) := fun k => ((Tr.orderIsoOfFin hTrcard k : Fin (3 * 10)))
    with hrep
  -- the halving lemma, in the form needed below
  have halve : ∀ P : Fin (3 * 10) → Prop, ∀ _ : DecidablePred P,
      (∀ i, P (rho i) ↔ P i) →
      2 * (Finset.univ.filter (fun k : Fin 15 => P (rep k))).card
        = (Finset.univ.filter P).card := by
    intro P hdec hstab
    classical
    have h1 : (Finset.univ.filter (fun k : Fin 15 => P (rep k))).card = (Tr.filter P).card :=
      card_filter_orderIsoOfFin Tr hTrcard P
    have h2 : Tr.filter P = (Finset.univ.filter P).filter (fun i => i < rho i) := by
      ext i
      simp only [hTr, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have h3 := card_half_of_involution (fun i => rho i) hrhoinv hrhofree
      (Finset.univ.filter P) (by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hstab i).2 hi)
    rw [h1, h2]
    exact h3
  refine ⟨fun k j => qm (A (rep k) j), ⟨?_, ?_⟩, ?_⟩
  · -- column condition: every orbit occurs three times in each column
    intro j Q
    obtain ⟨r, hrne, hrfib⟩ := hfiber Q
    have hstab : ∀ i, (qm (A (rho i) j) = Q) ↔ (qm (A i j) = Q) := by
      intro i
      rw [hrhoentry i j, hqm_c]
    have h30 : (Finset.univ.filter (fun i => qm (A i j) = Q)).card = 6 := by
      rw [card_split_fiber (fun i => A i j) r (c r) (Ne.symm hrne) qm Q hrfib,
        hcol j r, hcol j (c r)]
    have := halve (fun i => qm (A i j) = Q) (by infer_instance) hstab
    simp only [] at this
    rw [h30] at this
    show (Finset.univ.filter (fun k : Fin 15 => qm (A (rep k) j) = Q)).card = 3
    omega
  · -- row condition: every orbit occurs twice in each row
    intro k Q
    obtain ⟨r, hrne, hrfib⟩ := hfiber Q
    show (Finset.univ.filter (fun j : Fin 10 => qm (A (rep k) j) = Q)).card = 2
    rw [card_split_fiber (fun j => A (rep k) j) r (c r) (Ne.symm hrne) qm Q hrfib,
      hrow (rep k) r, hrow (rep k) (c r)]
  · -- pairwise reflection symmetry
    intro j₁ j₂ hj P Q hPQ
    obtain ⟨p, hpne, hpfib⟩ := hfiber P
    obtain ⟨q, hqne, hqfib⟩ := hfiber Q
    have hne : ∀ a b : Fin 10, qm a = P → qm b = Q → a ≠ b := by
      intro a b ha hb hab
      exact hPQ (by rw [← ha, hab, hb])
    have hpq : ∀ a ∈ ({p, c p} : Finset (Fin 10)), ∀ b ∈ ({q, c q} : Finset (Fin 10)), a ≠ b := by
      intro a ha b hb
      refine hne a b ?_ ?_
      · rcases Finset.mem_insert.1 ha with rfl | ha'
        · exact (hpfib a).2 (Or.inl rfl)
        · rw [Finset.mem_singleton] at ha'; exact (hpfib a).2 (Or.inr ha')
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact (hqfib b).2 (Or.inl rfl)
        · rw [Finset.mem_singleton] at hb'; exact (hqfib b).2 (Or.inr hb')
    have hmemp : p ∈ ({p, c p} : Finset (Fin 10)) := by simp
    have hmemcp : c p ∈ ({p, c p} : Finset (Fin 10)) := by simp
    have hmemq : q ∈ ({q, c q} : Finset (Fin 10)) := by simp
    have hmemcq : c q ∈ ({q, c q} : Finset (Fin 10)) := by simp
    have hstab₁ : ∀ i, (qm (A (rho i) j₁) = P ∧ qm (A (rho i) j₂) = Q)
        ↔ (qm (A i j₁) = P ∧ qm (A i j₂) = Q) := by
      intro i
      rw [hrhoentry i j₁, hrhoentry i j₂, hqm_c, hqm_c]
    have hstab₂ : ∀ i, (qm (A (rho i) j₁) = Q ∧ qm (A (rho i) j₂) = P)
        ↔ (qm (A i j₁) = Q ∧ qm (A i j₂) = P) := by
      intro i
      rw [hrhoentry i j₁, hrhoentry i j₂, hqm_c, hqm_c]
    have hsplit₁ := card_split_fiber_pair (fun i => A i j₁) (fun i => A i j₂)
      p (c p) q (c q) (Ne.symm hpne) (Ne.symm hqne) qm P Q hpfib hqfib
    have hsplit₂ := card_split_fiber_pair (fun i => A i j₁) (fun i => A i j₂)
      q (c q) p (c p) (Ne.symm hqne) (Ne.symm hpne) qm Q P hqfib hpfib
    simp only [] at hsplit₁ hsplit₂
    have e1 := hrefl j₁ j₂ hj p q (hpq p hmemp q hmemq)
    have e2 := hrefl j₁ j₂ hj p (c q) (hpq p hmemp (c q) hmemcq)
    have e3 := hrefl j₁ j₂ hj (c p) q (hpq (c p) hmemcp q hmemq)
    have e4 := hrefl j₁ j₂ hj (c p) (c q) (hpq (c p) hmemcp (c q) hmemcq)
    have h30 : (Finset.univ.filter
          (fun i => qm (A i j₁) = P ∧ qm (A i j₂) = Q)).card
        = (Finset.univ.filter (fun i => qm (A i j₁) = Q ∧ qm (A i j₂) = P)).card := by
      rw [hsplit₁, hsplit₂, e1, e2, e3, e4]
      omega
    have hh₁ := halve (fun i => qm (A i j₁) = P ∧ qm (A i j₂) = Q) (by infer_instance) hstab₁
    have hh₂ := halve (fun i => qm (A i j₁) = Q ∧ qm (A i j₂) = P) (by infer_instance) hstab₂
    simp only [] at hh₁ hh₂
    show (Finset.univ.filter
        (fun k : Fin 15 => qm (A (rep k) j₁) = P ∧ qm (A (rep k) j₂) = Q)).card
      = (Finset.univ.filter
        (fun k : Fin 15 => qm (A (rep k) j₁) = Q ∧ qm (A (rep k) j₂) = P)).card
    omega

end URS
