import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28898

lemma walk (M : List (List ℕ)) (A B : Finset ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) (h2 : 2 ∈ A) (h3 : 3 ∈ B) (hd : Disjoint A B)
    (hA : ∀ v ∈ A, ∃ w ∈ A, (v, w) ∈ E) (hB : ∀ v ∈ B, ∃ w ∈ B, (v, w) ∈ E) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  choose! f hf1 hf2 using hA
  choose! g hg1 hg2 using hB
  have pA : ∀ i, f^[i] 2 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h2
    | succ i ih => rw [Function.iterate_succ_apply']; exact hf1 _ ih
  have qB : ∀ i, g^[i] 3 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h3
    | succ i ih => rw [Function.iterate_succ_apply']; exact hg1 _ ih
  refine ⟨fun i => f^[i] 2, fun i => g^[i] 3, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · show f^[i+1] 2 ∈ M.getD (f^[i] 2) []
    rw [Function.iterate_succ_apply']
    exact hE _ (hf2 _ (pA i))
  · show g^[i+1] 3 ∈ M.getD (g^[i] 3) []
    rw [Function.iterate_succ_apply']
    exact hE _ (hg2 _ (qB i))
  · exact Finset.disjoint_left.mp hd (pA i) (by have hij' : f^[i] 2 = g^[j] 3 := hij; rw [hij']; exact qB j)

end PEqualNP.Outside.L_lib_28898

theorem PEqualNP.Outside.L_lib_28898 : (
  let N : List (List ℕ) := [[1, 6], [4, 7], [0, 6, 7], [4, 5], [5, 8], [2, 9], [3, 7], [3, 8], [3, 9], [2, 3, 6]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have ex : ∀ v, v < 10 → (N.getD v []).length < 3 →
      ∃ w ∈ M.getD v [], w < 10 ∧ w ≠ v ∧ w ∉ N.getD v [] := by
    intro v hv hl
    by_contra hc
    push_neg at hc
    have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      exact hc w hw ((h v hv).2.1 w hw).1 ((h v hv).2.1 w hw).2
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (N.getD v [])
    have h3 := (h v hv).2.2
    omega
  have a0_1 : 1 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 1 (by simp [N])
  have a0_6 : 6 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 6 (by simp [N])
  have a1_4 : 4 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 4 (by simp [N])
  have a1_7 : 7 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 7 (by simp [N])
  have a2_0 : 0 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 0 (by simp [N])
  have a2_6 : 6 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 6 (by simp [N])
  have a2_7 : 7 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 7 (by simp [N])
  have a3_4 : 4 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 4 (by simp [N])
  have a3_5 : 5 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 5 (by simp [N])
  have a4_5 : 5 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 5 (by simp [N])
  have a4_8 : 8 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 8 (by simp [N])
  have a5_2 : 2 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 2 (by simp [N])
  have a5_9 : 9 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 9 (by simp [N])
  have a6_3 : 3 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 3 (by simp [N])
  have a6_7 : 7 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 7 (by simp [N])
  have a7_3 : 3 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 3 (by simp [N])
  have a7_8 : 8 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 8 (by simp [N])
  have a8_3 : 3 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 3 (by simp [N])
  have a8_9 : 9 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 9 (by simp [N])
  have a9_2 : 2 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 2 (by simp [N])
  have a9_3 : 3 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 3 (by simp [N])
  have a9_6 : 6 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 6 (by simp [N])
  obtain ⟨w5, hw5, hlt5, hne5, hn5⟩ := ex 5 (by norm_num) (by simp [N])
  have hc5 : w5 = 0 ∨ w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 := by omega
  rcases hc5 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·
    exact PEqualNP.Outside.L_lib_28898.walk M ({2,7,8,9} : Finset ℕ) ({0,1,3,4,5,6} : Finset ℕ) [(2,7),(7,8),(8,9),(9,2),(0,1),(1,4),(3,4),(4,5),(5,0),(6,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  ·
    exact PEqualNP.Outside.L_lib_28898.walk M ({2,7,8,9} : Finset ℕ) ({0,1,3,4,5,6} : Finset ℕ) [(2,7),(7,8),(8,9),(9,2),(0,1),(1,4),(3,4),(4,5),(5,1),(6,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exfalso; simp [N] at hn5 hne5
  ·
    exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4,8,9} : Finset ℕ) ({3,5,6,7} : Finset ℕ) [(0,1),(1,4),(2,0),(4,8),(8,9),(9,2),(3,5),(5,3),(6,3),(7,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  ·
    exact PEqualNP.Outside.L_lib_28898.walk M ({2,7,8,9} : Finset ℕ) ({0,1,3,4,5,6} : Finset ℕ) [(2,7),(7,8),(8,9),(9,2),(0,1),(1,4),(3,4),(4,5),(5,4),(6,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exfalso; simp [N] at hn5 hne5
  ·
    exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4,8,9} : Finset ℕ) ({3,5,6,7} : Finset ℕ) [(0,1),(1,4),(2,0),(4,8),(8,9),(9,2),(3,5),(5,6),(6,3),(7,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  ·
    exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4,8,9} : Finset ℕ) ({3,5,6,7} : Finset ℕ) [(0,1),(1,4),(2,0),(4,8),(8,9),(9,2),(3,5),(5,7),(6,3),(7,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  ·
    obtain ⟨w4, hw4, hlt4, hne4, hn4⟩ := ex 4 (by norm_num) (by simp [N])
    have hc4 : w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
    rcases hc4 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    ·
      exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4} : Finset ℕ) ({3,5,6,7,8,9} : Finset ℕ) [(0,1),(1,4),(2,0),(4,0),(3,5),(5,8),(6,3),(7,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    ·
      exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4} : Finset ℕ) ({3,5,6,7,8,9} : Finset ℕ) [(0,1),(1,4),(2,0),(4,1),(3,5),(5,8),(6,3),(7,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    ·
      exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4} : Finset ℕ) ({3,5,6,7,8,9} : Finset ℕ) [(0,1),(1,4),(2,0),(4,2),(3,5),(5,8),(6,3),(7,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    ·
      exact PEqualNP.Outside.L_lib_28898.walk M ({2,7,8,9} : Finset ℕ) ({0,1,3,4,6} : Finset ℕ) [(2,7),(7,8),(8,9),(9,2),(0,1),(1,4),(3,4),(4,3),(6,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso; simp [N] at hn4 hne4
    · exfalso; simp [N] at hn4 hne4
    ·
      exact PEqualNP.Outside.L_lib_28898.walk M ({2,7,8,9} : Finset ℕ) ({0,1,3,4,6} : Finset ℕ) [(2,7),(7,8),(8,9),(9,2),(0,1),(1,4),(3,4),(4,6),(6,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    ·
      obtain ⟨w7, hw7, hlt7, hne7, hn7⟩ := ex 7 (by norm_num) (by simp [N])
      have hc7 : w7 = 0 ∨ w7 = 1 ∨ w7 = 2 ∨ w7 = 3 ∨ w7 = 4 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 7 ∨ w7 = 8 ∨ w7 = 9 := by omega
      rcases hc7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,7} : Finset ℕ) ({3,4,5,6,8,9} : Finset ℕ) [(0,1),(1,7),(2,0),(7,0),(3,4),(4,5),(5,8),(6,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({1,2,7} : Finset ℕ) ({0,3,4,5,6,8,9} : Finset ℕ) [(1,7),(2,7),(7,1),(0,6),(3,4),(4,5),(5,8),(6,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({2,7} : Finset ℕ) ({0,1,3,4,5,6,8,9} : Finset ℕ) [(2,7),(7,2),(0,1),(1,4),(3,4),(4,5),(5,8),(6,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exfalso; simp [N] at hn7 hne7
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({2,4,7} : Finset ℕ) ({0,3,5,6,8,9} : Finset ℕ) [(2,7),(4,7),(7,4),(0,6),(3,5),(5,8),(6,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({2,5,7} : Finset ℕ) ({0,1,3,4,6,8,9} : Finset ℕ) [(2,7),(5,2),(7,5),(0,1),(1,4),(3,4),(4,8),(6,3),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({2,6,7} : Finset ℕ) ({0,1,3,4,5,8,9} : Finset ℕ) [(2,6),(6,7),(7,6),(0,1),(1,4),(3,4),(4,5),(5,8),(8,3),(9,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exfalso; simp [N] at hn7 hne7
      · exfalso; simp [N] at hn7 hne7
      ·
        exact PEqualNP.Outside.L_lib_28898.walk M ({2,7,9} : Finset ℕ) ({0,1,3,4,5,6,8} : Finset ℕ) [(2,7),(7,9),(9,2),(0,1),(1,4),(3,4),(4,5),(5,8),(6,3),(8,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso; simp [N] at hn4 hne4
    ·
      exact PEqualNP.Outside.L_lib_28898.walk M ({0,1,2,4,9} : Finset ℕ) ({3,5,6,7,8} : Finset ℕ) [(0,1),(1,4),(2,0),(4,9),(9,2),(3,5),(5,8),(6,3),(7,3),(8,3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exfalso; simp [N] at hn5 hne5
