import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26758 : (let N : List (List ℕ) := [[1, 5], [2, 6], [3, 4], [4, 7], [0, 1], [1, 2], [2, 3], [0, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  dsimp only [N]
  rintro ⟨p, q, hp0, hq0, hstep, hne⟩
  classical

  have h1 : ∀ v < 8, ∀ w ∈ ([[1, 5], [2, 6], [3, 4], [4, 7], [0, 1], [1, 2], [2, 3], [0, 4]] : List (List ℕ)).getD v [], w < 8 := by
    clear * -
    decide

  have hpl : ∀ i, p i < 8 := by
    intro i
    induction i with
    | zero =>

      clear * - hp0
      simp_all only [Nat.reduceLT]
    | succ n ih =>

      clear * - h1 hstep ih
      (grind only [ack_zero])

  have hql : ∀ i, q i < 8 := by
    intro i
    induction i with
    | zero =>

      clear * - hq0
      simp_all only [Nat.lt_add_one]
    | succ n ih =>

      clear * - h1 hstep ih
      (grind only [Nat.succ_le_succ])

  have key : ∀ S ∈ (Finset.range 8).powerset, S.Nonempty →
      (∀ v ∈ S, ∃ w ∈ S, w ∈ ([[1, 5], [2, 6], [3, 4], [4, 7], [0, 1], [1, 2], [2, 3], [0, 4]] : List (List ℕ)).getD v []) →
      3 ≤ (S.filter (· < 5)).card := by
    clear * -
    set_option maxRecDepth 100000 in decide

  have hP : 3 ≤ (((Finset.range 8).filter (fun v => ∃ i, p i = v)).filter (· < 5)).card := by
    refine key _ ?_ ?_ ?_
    ·
      clear * -
      simp_all only [Finset.mem_powerset, Finset.filter_subset]
    ·
      clear * - hp0
      exact ⟨6, by simp; exact ⟨0, hp0⟩⟩
    ·
      clear * - hstep hpl
      intro v a
      simp_all [↓existsAndEq]
      simp_all only [implies_true]
      (grind only [Finset.mem_range])

  have hQ : 3 ≤ (((Finset.range 8).filter (fun v => ∃ i, q i = v)).filter (· < 5)).card := by
    refine key _ ?_ ?_ ?_
    ·
      clear * -
      simp_all only [Finset.mem_powerset, Finset.filter_subset]
    ·
      clear * - hq0
      exact ⟨7, by simp; exact ⟨0, hq0⟩⟩
    ·
      clear * - hstep hql
      intro v a
      simp_all [↓existsAndEq]
      simp_all only [implies_true]
      (grind only [Finset.mem_range])

  have hd : Disjoint (((Finset.range 8).filter (fun v => ∃ i, p i = v)).filter (· < 5))
      (((Finset.range 8).filter (fun v => ∃ i, q i = v)).filter (· < 5)) := by
    clear * - hne
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    obtain ⟨⟨_, i, rfl⟩, _⟩ := ha
    obtain ⟨⟨_, j, hj⟩, _⟩ := hb
    exact hne i j hj.symm

  have hc : (((Finset.range 8).filter (fun v => ∃ i, p i = v)).filter (· < 5)).card
      + (((Finset.range 8).filter (fun v => ∃ i, q i = v)).filter (· < 5)).card ≤ 5 := by
    clear * - hd
    rw [← Finset.card_union_of_disjoint hd]
    refine (Finset.card_le_card (t := Finset.range 5) ?_).trans (by simp)
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter] at hx
    simp only [Finset.mem_range]
    omega

  clear * - hP hQ hc
  omega
