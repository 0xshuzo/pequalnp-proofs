import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28138

def graph : List (List ℕ) :=
  [[1, 6], [2, 23], [3, 8], [1, 4], [5, 10], [0, 1], [7, 12], [1, 8],
   [9, 14], [3, 10], [11, 16], [5, 6], [13, 18], [7, 14], [15, 20],
   [9, 16], [17, 22], [11, 12], [13, 19], [13, 20], [16, 21], [15, 22],
   [18, 23], [17, 18]]

def blocked : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, a, b, A, B =>
    if a = b ∨ a ∈ B then true
    else if a ∈ A then blocked n b a B A
    else (graph.getD a []).all (fun x => blocked n b x B (a :: A))

theorem sound (n : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i, p (i + 1) ∈ graph.getD (p i) [])
    (hq : ∀ j, q (j + 1) ∈ graph.getD (q j) [])
    (hd : ∀ i j, p i ≠ q j) (i j : ℕ) (A B : List ℕ)
    (ha : ∀ x ∈ A, ∃ k, p k = x) (hb : ∀ x ∈ B, ∃ k, q k = x) :
    blocked n (p i) (q j) A B = false := by
  induction n generalizing p q i j A B with
  | zero => rfl
  | succ n ih =>
    have h : ¬ (p i = q j ∨ p i ∈ B) := by
      rintro (he | hm)
      · exact hd i j he
      · obtain ⟨k, hk⟩ := hb _ hm
        exact hd i k hk.symm
    have rev := fun j i => (hd i j).symm
    rw [blocked, ite_eq_right h]
    split
    · exact ih q p hq hp rev j i B A hb ha
    · have extend : ∀ x ∈ p i :: A, ∃ k, p k = x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨i, rfl⟩
        · exact ha x hx
      have hn := ih q p hq hp rev j (i + 1) B (p i :: A) hb extend
      cases he : (graph.getD (p i) []).all (fun x => blocked n (q j) x B (p i :: A)) with
      | false => rfl
      | true =>
        have ht := List.all_eq_true.mp he _ (hp i)
        simp [hn] at ht

theorem certificate : blocked 50 19 22 [] [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_28138

open PEqualNP.Outside.L_lib_28138 in
theorem PEqualNP.Outside.L_lib_28138 : (let N : List (List ℕ) := [[1, 6], [2, 23], [3, 8], [1, 4], [5, 10], [0, 1], [7, 12], [1, 8], [9, 14], [3, 10], [11, 16], [5, 6], [13, 18], [7, 14], [15, 20], [9, 16], [17, 22], [11, 12], [13, 19], [13, 20], [16, 21], [15, 22], [18, 23], [17, 18]]
¬ (∃ p q : ℕ → ℕ, p 0 = 19 ∧ q 0 = 22 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp, hq, hs, hd⟩
  have h := sound 50 p q (fun i => (hs i).1) (fun j => (hs j).2) hd 0 0 [] []
    (by simp) (by simp)
  rw [hp, hq, certificate] at h
  contradiction
