import Mathlib

/-!
# Cardinality of a set invariant under a free finite-order permutation

If a permutation `rho` of a finite type has `rho ^ m = 1` and no `rho ^ k`, `0 < k < m`, fixes
any point, then every `rho`-invariant finset has cardinality divisible by `m`: its elements
split into `⟨rho⟩`-orbits of size exactly `m`.

This is the counting step behind the symmetry-order restrictions for `URS(10,3)`.
-/

namespace URS

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The `⟨rho⟩`-orbit of `i`, listed as the first `m` iterates. -/
private def orbitF (rho : Equiv.Perm ι) (m : ℕ) (i : ι) : Finset ι :=
  (Finset.range m).image (fun k => (rho ^ k) i)

private lemma card_orbitF {rho : Equiv.Perm ι} {m : ℕ}
    (hfree : ∀ i : ι, ∀ k, 0 < k → k < m → (rho ^ k) i ≠ i) (i : ι) :
    (orbitF rho m i).card = m := by
  rw [orbitF, Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ a b : ℕ, a < b → b < m → (rho ^ a) i ≠ (rho ^ b) i := by
    intro a b hab hbm h
    have hpow : rho ^ b = rho ^ (b - a) * rho ^ a := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, Equiv.Perm.mul_apply] at h
    exact hfree ((rho ^ a) i) (b - a) (by omega) (by omega) h.symm
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_ge a b with h | h
  · exact key a b h hb hab
  · exact key b a (by omega) ha hab.symm

private lemma orbitF_subset {rho : Equiv.Perm ι} {m : ℕ} {F : Finset ι}
    (hinv : ∀ x ∈ F, rho x ∈ F) {i : ι} (hi : i ∈ F) : orbitF rho m i ⊆ F := by
  intro y hy
  simp only [orbitF, Finset.mem_image, Finset.mem_range] at hy
  obtain ⟨k, -, rfl⟩ := hy
  induction k with
  | zero => simpa using hi
  | succ t ih =>
      have hstep : (rho ^ (t + 1)) i = rho ((rho ^ t) i) := by rw [pow_succ']; rfl
      rw [hstep]
      exact hinv _ ih

private lemma orbitF_invariant {rho : Equiv.Perm ι} {m : ℕ} (hm : rho ^ m = 1) {i : ι}
    {y : ι} (hy : y ∈ orbitF rho m i) : rho y ∈ orbitF rho m i := by
  simp only [orbitF, Finset.mem_image, Finset.mem_range] at hy ⊢
  obtain ⟨k, hk, rfl⟩ := hy
  have hstep : rho ((rho ^ k) i) = (rho ^ (k + 1)) i := by rw [pow_succ']; rfl
  rcases Nat.lt_or_ge (k + 1) m with h | h
  · exact ⟨k + 1, h, hstep.symm⟩
  · have hkm : k + 1 = m := by omega
    refine ⟨0, by omega, ?_⟩
    rw [hstep, hkm, hm]
    simp

/-- A finset invariant under a permutation all of whose nontrivial powers `rho ^ k`,
`0 < k < m`, are fixed-point free, and with `rho ^ m = 1`, has cardinality divisible by `m`. -/
theorem card_dvd_of_free_perm {rho : Equiv.Perm ι} {m : ℕ} (hm0 : 0 < m) (hm : rho ^ m = 1)
    (hfree : ∀ i : ι, ∀ k, 0 < k → k < m → (rho ^ k) i ≠ i) :
    ∀ F : Finset ι, (∀ x ∈ F, rho x ∈ F) → m ∣ F.card := by
  intro F
  induction F using Finset.strongInduction with
  | _ F ih =>
    intro hinv
    rcases F.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · set O := orbitF rho m i with hO
      have hiO : i ∈ O := by
        simp only [hO, orbitF, Finset.mem_image, Finset.mem_range]
        exact ⟨0, hm0, by simp⟩
      have hOsub : O ⊆ F := orbitF_subset hinv hi
      have hOcard : O.card = m := card_orbitF hfree i
      have hss : (F \ O) ⊂ F := Finset.sdiff_ssubset hOsub ⟨i, hiO⟩
      have hinv' : ∀ x ∈ F \ O, rho x ∈ F \ O := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hinv _ hx.1, ?_⟩
        intro hmem
        apply hx.2
        have himg : Finset.image (fun y => rho y) O = O := by
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            simp only [Finset.mem_image] at hy
            obtain ⟨z, hz, rfl⟩ := hy
            exact orbitF_invariant hm hz
          · rw [Finset.card_image_of_injective _ rho.injective]
        have hx' : rho x ∈ Finset.image (fun y => rho y) O := by rw [himg]; exact hmem
        simp only [Finset.mem_image] at hx'
        obtain ⟨z, hz, hzx⟩ := hx'
        have : z = x := rho.injective hzx
        rwa [this] at hz
      have hdvd := ih (F \ O) hss hinv'
      have hcard : (F \ O).card + O.card = F.card := Finset.card_sdiff_add_card_eq_card hOsub
      rw [← hcard, hOcard]
      exact Nat.dvd_add hdvd dvd_rfl

end URS
