import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26444

private def walk (stem cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < stem.length then stem.getD i 0
  else cyc.getD ((i - stem.length) % cyc.length) 0

private theorem walk_reduce (stem cyc : List ℕ) (hcyc : 0 < cyc.length) (i : ℕ) :
    ∃ k, k < stem.length + cyc.length ∧ walk stem cyc i = walk stem cyc k := by
  by_cases hi : i < stem.length
  · exact ⟨i, by omega, rfl⟩
  · refine ⟨stem.length + (i - stem.length) % cyc.length, by
      have := Nat.mod_lt (i - stem.length) hcyc; omega, ?_⟩
    unfold walk
    have h1 : ¬ (stem.length + (i - stem.length) % cyc.length < stem.length) := by omega
    rw [ite_eq_right hi, ite_eq_right h1]
    have h2 : (stem.length + (i - stem.length) % cyc.length - stem.length) % cyc.length =
        (i - stem.length) % cyc.length := by
      rw [Nat.add_sub_cancel_left, Nat.mod_mod]
    rw [h2]

private theorem walk_step (N : List (List ℕ)) (stem cyc : List ℕ) (hcyc : 0 < cyc.length)
    (h : ∀ k < stem.length + cyc.length, walk stem cyc (k + 1) ∈ N.getD (walk stem cyc k) []) :
    ∀ i, walk stem cyc (i + 1) ∈ N.getD (walk stem cyc i) [] := by
  intro i
  by_cases hi : i < stem.length
  · exact h i (by omega)
  · let k := stem.length + (i - stem.length) % cyc.length
    have hk : k < stem.length + cyc.length := by
      have := Nat.mod_lt (i - stem.length) hcyc; omega
    have hw : walk stem cyc i = walk stem cyc k := by
      unfold walk
      have h1 : ¬ (k < stem.length) := by omega
      rw [ite_eq_right hi, ite_eq_right h1]
      have h2 : (k - stem.length) % cyc.length = (i - stem.length) % cyc.length := by
        dsimp [k]; rw [Nat.add_sub_cancel_left, Nat.mod_mod]
      rw [h2]
    have hw1 : walk stem cyc (i + 1) = walk stem cyc (k + 1) := by
      unfold walk
      have hi1 : ¬ (i + 1 < stem.length) := by omega
      have hk1 : ¬ (k + 1 < stem.length) := by omega
      rw [ite_eq_right hi1, ite_eq_right hk1]
      have h3 : (k + 1 - stem.length) % cyc.length = (i + 1 - stem.length) % cyc.length := by
        have ha : k + 1 - stem.length = (i - stem.length) % cyc.length + 1 := by dsimp [k]; omega
        have hb : i + 1 - stem.length = (i - stem.length) + 1 := by omega
        rw [ha, hb, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h3]
    rw [hw, hw1]
    exact h k hk

private theorem walk_disj (s1 c1 s2 c2 : List ℕ) (h1 : 0 < c1.length) (h2 : 0 < c2.length)
    (h : ∀ a < s1.length + c1.length, ∀ b < s2.length + c2.length,
      walk s1 c1 a ≠ walk s2 c2 b) :
    ∀ i j, walk s1 c1 i ≠ walk s2 c2 j := by
  intro i j
  obtain ⟨a, ha, hwa⟩ := walk_reduce s1 c1 h1 i
  obtain ⟨b, hb, hwb⟩ := walk_reduce s2 c2 h2 j
  rw [hwa, hwb]
  exact h a ha b hb

end PEqualNP.Outside.L_lib_26444

open PEqualNP.Outside.L_lib_26444 in
theorem PEqualNP.Outside.L_lib_26444 :
    let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [1, 10, 11], [3, 11], [0, 1]]
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j) := by
  refine ⟨walk [] [0, 2, 4, 6, 8, 10, 11], walk [] [1, 3, 5, 7, 9], rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨walk_step [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [1, 10, 11], [3, 11], [0, 1]] [] [0, 2, 4, 6, 8, 10, 11] (by decide) (by decide) i,
           walk_step [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [1, 10, 11], [3, 11], [0, 1]] [] [1, 3, 5, 7, 9] (by decide) (by decide) i⟩
  · exact walk_disj [] [0, 2, 4, 6, 8, 10, 11] [] [1, 3, 5, 7, 9] (by decide) (by decide) (by decide)
