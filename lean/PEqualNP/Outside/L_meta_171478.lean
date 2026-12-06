import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171478_aux

theorem only_diff {n : ℕ} (x y : Fin n → Bool) (i : Fin n)
    (hc : (Finset.univ.filter (fun k : Fin n => x k ≠ y k)).card = 1) (hi : x i ≠ y i) :
    ∀ k, x k ≠ y k → k = i := by
  intro k hk
  have h1 := Finset.card_le_one.mp hc.le
  exact h1 k (by simp [hk]) i (by simp [hi])

theorem eq_of_diff {n : ℕ} (a b c : Fin n → Bool) (i : Fin n)
    (ha : ∀ k, a k ≠ c k → k = i) (hai : a i ≠ c i)
    (hb : ∀ k, b k ≠ c k → k = i) (hbi : b i ≠ c i) : a = b := by
  funext k
  by_cases h : k = i
  · subst h
    revert hai hbi
    cases a k <;> cases b k <;> cases c k <;> simp
  · have h1 : a k = c k := by
      by_contra hne; exact h (ha k hne)
    have h2 : b k = c k := by
      by_contra hne; exact h (hb k hne)
    rw [h1, h2]

end PEqualNP.Outside.L_meta_171478_aux

open PEqualNP.Outside.L_meta_171478_aux in
theorem PEqualNP.Outside.L_meta_171478 : ∀ (n s : ℕ) (f : (Fin n → Bool) → Bool) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.HasLiteralPartition n f s →
  (∀ x ∈ A, f x = true) → (∀ y ∈ B, f y = false) →
  ((A ×ˢ B).filter (fun p : (Fin n → Bool) × (Fin n → Bool) => (Finset.univ.filter (fun i : Fin n => p.1 i ≠ p.2 i)).card = 1)).card ^ 2 ≤ s * (A.card * B.card) := by
  intro n s f A B hP hA hB
  obtain ⟨PA, PB, pos, bit, hPA, hPB, hlit, huniq⟩ := hP
  generalize hE : (A ×ˢ B).filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    (Finset.univ.filter (fun i : Fin n => p.1 i ≠ p.2 i)).card = 1) = E
  have memE : ∀ p, p ∈ E ↔ (p.1 ∈ A ∧ p.2 ∈ B) ∧
      (Finset.univ.filter (fun i : Fin n => p.1 i ≠ p.2 i)).card = 1 := by
    intro p; rw [← hE, Finset.mem_filter, Finset.mem_product]
  let Ej : Fin s → Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    fun j => E.filter (fun p => PA j p.1 = true ∧ PB j p.2 = true)
  let Aj : Fin s → Finset (Fin n → Bool) := fun j => A.filter (fun x => PA j x = true)
  let Bj : Fin s → Finset (Fin n → Bool) := fun j => B.filter (fun y => PB j y = true)

  have memEj : ∀ j p, p ∈ Ej j ↔ ((p.1 ∈ A ∧ p.2 ∈ B) ∧
      (Finset.univ.filter (fun i : Fin n => p.1 i ≠ p.2 i)).card = 1) ∧
      (PA j p.1 = true ∧ PB j p.2 = true) := by
    intro j p; simp only [Ej]; rw [Finset.mem_filter, memE]
  have key : ∀ j, ∀ p ∈ Ej j, ∃ i : Fin n, (∀ k, p.1 k ≠ p.2 k → k = i) ∧ p.1 i ≠ p.2 i ∧
      (i : ℕ) = pos j := by
    intro j p hp
    rw [memEj] at hp
    obtain ⟨⟨⟨_, _⟩, hc⟩, ha, hb⟩ := hp
    obtain ⟨i, hpi, hx, hy⟩ := hlit j p.1 p.2 ha hb
    have hne : p.1 i ≠ p.2 i := by rw [hx]; exact fun h => hy h.symm
    exact ⟨i, only_diff p.1 p.2 i hc hne, hne, hpi.symm⟩
  have hEA : ∀ j, (Ej j).card ≤ (Aj j).card := by
    intro j
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hp' := (memEj j p).mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe]; simp only [Aj]; rw [Finset.mem_filter]
      exact ⟨hp'.1.1.1, hp'.2.1⟩
    · intro p hp q hq hpq
      obtain ⟨i, h1, h2, h3⟩ := key j p hp
      obtain ⟨i', h1', h2', h3'⟩ := key j q hq
      have hii : i = i' := Fin.ext (h3.trans h3'.symm)
      subst hii
      have : p.2 = q.2 := by
        apply eq_of_diff p.2 q.2 p.1 i
        · intro k hk; exact h1 k (Ne.symm hk)
        · exact Ne.symm h2
        · intro k hk; rw [hpq] at hk; exact h1' k (Ne.symm hk)
        · rw [hpq]; exact Ne.symm h2'
      exact Prod.ext hpq this
  have hEB : ∀ j, (Ej j).card ≤ (Bj j).card := by
    intro j
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      have hp' := (memEj j p).mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_coe]; simp only [Bj]; rw [Finset.mem_filter]
      exact ⟨hp'.1.1.2, hp'.2.2⟩
    · intro p hp q hq hpq
      obtain ⟨i, h1, h2, h3⟩ := key j p hp
      obtain ⟨i', h1', h2', h3'⟩ := key j q hq
      have hii : i = i' := Fin.ext (h3.trans h3'.symm)
      subst hii
      have : p.1 = q.1 := by
        apply eq_of_diff p.1 q.1 p.2 i h1 h2
        · intro k hk; rw [hpq] at hk; exact h1' k hk
        · rw [hpq]; exact h2'
      exact Prod.ext this hpq

  have hcov : E.card ≤ ∑ j, (Ej j).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    have hp' := (memE p).mp hp
    obtain ⟨j, hj, _⟩ := huniq p.1 p.2 (hA _ hp'.1.1) (hB _ hp'.1.2)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j, (memEj j p).mpr ⟨hp', hj⟩⟩

  have hsum : ∑ j, (Aj j).card * (Bj j).card ≤ A.card * B.card := by
    have hdisj : (Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)))
        (fun j => Aj j ×ˢ Bj j)) := by
      intro j _ j' _ hjj'
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      simp only [Aj, Bj, Finset.mem_product, Finset.mem_filter] at hp hp'
      obtain ⟨k, _, hk⟩ := huniq p.1 p.2 (hA _ hp.1.1) (hB _ hp.2.1)
      exact hjj' ((hk j ⟨hp.1.2, hp.2.2⟩).trans (hk j' ⟨hp'.1.2, hp'.2.2⟩).symm)
    have := Finset.card_biUnion hdisj
    simp only [Finset.card_product] at this
    rw [← this, ← Finset.card_product]
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Aj, Bj, Finset.mem_product,
      Finset.mem_filter] at hp
    obtain ⟨j, h⟩ := hp
    exact Finset.mem_product.mpr ⟨h.1.1, h.2.1⟩
  calc E.card ^ 2 ≤ (∑ j, (Ej j).card) ^ 2 := Nat.pow_le_pow_left hcov 2
    _ ≤ (Finset.univ : Finset (Fin s)).card * ∑ j, (Ej j).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = s * ∑ j, (Ej j).card ^ 2 := by simp
    _ ≤ s * ∑ j, (Aj j).card * (Bj j).card := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro j _
        rw [sq]; exact Nat.mul_le_mul (hEA j) (hEB j)
    _ ≤ s * (A.card * B.card) := Nat.mul_le_mul_left _ hsum
