import RequestProject.URSPeriodic
import RequestProject.URSFreeAction
import RequestProject.URSRelabel

/-!
# Which orders a symbol symmetry of `URS(n, λ)` can have

Let `A ∈ URS(n, λ)` and let `c` be a permutation of the symbols such that the multiset of rows
of `A` is unchanged by relabelling every entry by `c`.  The relabelling is realised by a
permutation `rho` of the rows with `rho ^ m = 1`, `m = ord(c)`
(`URS.exists_rowPerm_of_period`), and that row action is **free**: a fixed row of `rho ^ k`
forces `c ^ k = 1`, because every row of a generalized Latin rectangle with `μ = 1` is a
bijection onto the symbols.  Counting `rho`-invariant sets of rows therefore yields
divisibility conditions:

* `URS.orderOf_dvd_card_rows` — `ord(c)` divides the number `λn` of rows;
* `URS.orderOf_dvd_of_fixed_symbol` — if `c` fixes a symbol, `ord(c)` divides `λ`.

At `(n, λ) = (10, 3)` the second statement says a symbol symmetry of order `2` (or `6`) cannot
fix a symbol, so an order-`2` symmetry has cycle type `2⁵`; and the first says the order
divides `30`.
-/

namespace URS

open Finset

variable {n lam : ℕ}

/-- Relabelling the entries of a row by the symbol permutation `c` (general `n`). -/
def PsiG (c : Equiv.Perm (Fin n)) (r : Fin n → Fin n) : Fin n → Fin n := fun j => c (r j)

lemma PsiG_injective (c : Equiv.Perm (Fin n)) : Function.Injective (PsiG c) :=
  fun _ _ h => funext fun j => c.injective (congrFun h j)

lemma PsiG_iterate (c : Equiv.Perm (Fin n)) (k : ℕ) (r : Fin n → Fin n) :
    (PsiG c)^[k] r = PsiG (c ^ k) r := by
  induction k generalizing r with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih]
      funext j
      simp [PsiG, pow_succ, Equiv.Perm.mul_apply]

/-- Iterating the relabelling along the row permutation. -/
lemma A_rho_pow {A : Fin (lam * n) → Fin n → Fin n} {c : Equiv.Perm (Fin n)}
    {rho : Equiv.Perm (Fin (lam * n))} (hcomm : ∀ i, A (rho i) = PsiG c (A i)) (k : ℕ)
    (i : Fin (lam * n)) : A ((rho ^ k) i) = PsiG (c ^ k) (A i) := by
  induction k with
  | zero => funext j; simp [PsiG]
  | succ t ih =>
      have hstep : (rho ^ (t + 1)) i = rho ((rho ^ t) i) := by rw [pow_succ']; rfl
      rw [hstep, hcomm ((rho ^ t) i), ih]
      funext j
      show c ((c ^ t) (A i j)) = (c ^ (t + 1)) (A i j)
      rw [pow_succ']
      rfl

/-- The row action is free: if `rho ^ k` fixes a row, then `c ^ k = 1`. -/
lemma pow_eq_one_of_fixed {A : Fin (lam * n) → Fin n → Fin n} (hA : IsGenLatinRect n lam A)
    {c : Equiv.Perm (Fin n)} {rho : Equiv.Perm (Fin (lam * n))}
    (hcomm : ∀ i, A (rho i) = PsiG c (A i)) {k : ℕ} {i : Fin (lam * n)}
    (hfix : (rho ^ k) i = i) : c ^ k = 1 := by
  have h := A_rho_pow hcomm k i
  rw [hfix] at h
  have hsurj := (row_bijective hA i).2
  apply Equiv.ext
  intro s
  obtain ⟨j, hj⟩ := hsurj s
  have := congrFun h j
  simp only [PsiG] at this
  rw [hj] at this
  simpa using this.symm

section Counting

variable {A : Fin (lam * n) → Fin n → Fin n} {c : Equiv.Perm (Fin n)}
  {rho : Equiv.Perm (Fin (lam * n))}

/-- With `m = ord(c)` and `rho ^ m = 1`, no `rho ^ k` with `0 < k < m` fixes a row. -/
lemma free_of_orderOf (hA : IsGenLatinRect n lam A) (hcomm : ∀ i, A (rho i) = PsiG c (A i))
    {m : ℕ} (hm : orderOf c = m) :
    ∀ i : Fin (lam * n), ∀ k, 0 < k → k < m → (rho ^ k) i ≠ i := by
  intro i k hk hkm hfix
  have hc : c ^ k = 1 := pow_eq_one_of_fixed hA hcomm hfix
  have : orderOf c ∣ k := orderOf_dvd_of_pow_eq_one hc
  rw [hm] at this
  have := Nat.le_of_dvd hk this
  omega

/-- `ord(c)` divides the number of rows. -/
theorem orderOf_dvd_card_rows_of_rowPerm (hA : IsGenLatinRect n lam A)
    (hcomm : ∀ i, A (rho i) = PsiG c (A i)) {m : ℕ} (hm0 : 0 < m) (hm : orderOf c = m)
    (hrho : rho ^ m = 1) : m ∣ lam * n := by
  have := card_dvd_of_free_perm hm0 hrho (free_of_orderOf hA hcomm hm)
    (Finset.univ : Finset (Fin (lam * n))) (fun x _ => Finset.mem_univ _)
  simpa using this

/-- If `c` fixes a symbol, `ord(c)` divides `λ`. -/
theorem orderOf_dvd_lambda_of_fixed_symbol_rowPerm (hA : IsGenLatinRect n lam A)
    (hcomm : ∀ i, A (rho i) = PsiG c (A i)) {m : ℕ} (hm0 : 0 < m) (hm : orderOf c = m)
    (hrho : rho ^ m = 1) {x : Fin n} (hx : c x = x) (j : Fin n) : m ∣ lam := by
  classical
  have hinv : ∀ i ∈ Finset.univ.filter (fun i => A i j = x),
      rho i ∈ Finset.univ.filter (fun i => A i j = x) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := congrFun (hcomm i) j
    simp only [PsiG] at this
    rw [this, hi, hx]
  have hdvd := card_dvd_of_free_perm hm0 hrho (free_of_orderOf hA hcomm hm) _ hinv
  rwa [hA.1 j x] at hdvd

end Counting

/-- The multiset form: if the multiset of rows of a generalized Latin rectangle is invariant
under relabelling the symbols by `c`, then `ord(c)` divides the number of rows. -/
theorem orderOf_dvd_card_rows (A : Fin (lam * n) → Fin n → Fin n)
    (hA : IsGenLatinRect n lam A) (c : Equiv.Perm (Fin n))
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (lam * n))).val
      = Multiset.map (fun i => PsiG c (A i)) (Finset.univ : Finset (Fin (lam * n))).val) :
    orderOf c ∣ lam * n := by
  classical
  set m := orderOf c with hm
  have hm0 : 0 < m := orderOf_pos c
  have hTm : ∀ r, (PsiG c)^[m] r = r := by
    intro r
    rw [PsiG_iterate, hm, pow_orderOf_eq_one]
    funext j
    simp [PsiG]
  obtain ⟨rho, hrho, hcomm⟩ := exists_rowPerm_of_period A (PsiG c)
    (fib_card_of_rows_multiset_eq A (PsiG c) (PsiG_injective c) hsym) hm0 hTm
  exact orderOf_dvd_card_rows_of_rowPerm hA hcomm hm0 hm.symm hrho

/-- The multiset form: if moreover `c` fixes a symbol, then `ord(c)` divides `λ`. -/
theorem orderOf_dvd_of_fixed_symbol (A : Fin (lam * n) → Fin n → Fin n)
    (hA : IsGenLatinRect n lam A) (c : Equiv.Perm (Fin n))
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (lam * n))).val
      = Multiset.map (fun i => PsiG c (A i)) (Finset.univ : Finset (Fin (lam * n))).val)
    (x j : Fin n) (hx : c x = x) : orderOf c ∣ lam := by
  classical
  set m := orderOf c with hm
  have hm0 : 0 < m := orderOf_pos c
  have hTm : ∀ r, (PsiG c)^[m] r = r := by
    intro r
    rw [PsiG_iterate, hm, pow_orderOf_eq_one]
    funext j
    simp [PsiG]
  obtain ⟨rho, hrho, hcomm⟩ := exists_rowPerm_of_period A (PsiG c)
    (fib_card_of_rows_multiset_eq A (PsiG c) (PsiG_injective c) hsym) hm0 hTm
  exact orderOf_dvd_lambda_of_fixed_symbol_rowPerm hA hcomm hm0 hm.symm hrho hx j

/-- At the frozen parameters: a symbol symmetry of `A ∈ URS(10,3)` of order `2` cannot fix a
symbol, so it has cycle type `2⁵`. -/
theorem no_order_two_symmetry_with_fixed_symbol (A : Fin (3 * 10) → Fin 10 → Fin 10)
    (hA : MemURS 10 3 A) (c : Equiv.Perm (Fin 10)) (hc : orderOf c = 2)
    (x : Fin 10) (hx : c x = x)
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.map (fun i => PsiG c (A i)) (Finset.univ : Finset (Fin (3 * 10))).val) :
    False := by
  have := orderOf_dvd_of_fixed_symbol A hA.1 c hsym x 0 hx
  rw [hc] at this
  omega

/-- At the frozen parameters: the order of a symbol symmetry divides `30`. -/
theorem orderOf_symbol_symmetry_dvd_thirty (A : Fin (3 * 10) → Fin 10 → Fin 10)
    (hA : MemURS 10 3 A) (c : Equiv.Perm (Fin 10))
    (hsym : Multiset.map (fun i => A i) (Finset.univ : Finset (Fin (3 * 10))).val
      = Multiset.map (fun i => PsiG c (A i)) (Finset.univ : Finset (Fin (3 * 10))).val) :
    orderOf c ∣ 30 := by
  have := orderOf_dvd_card_rows A hA.1 c hsym
  simpa using this

end URS
