import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26992_aux

def good (N : List (List ℕ)) : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, a, b, P, Q => (N.getD a []).all fun x => (N.getD b []).all fun y =>
      Q.contains x || P.contains y || x == y || good N k x y (x :: P) (y :: Q)

theorem walk (N : List (List ℕ)) (p q : ℕ → ℕ)
    (hs : ∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []))
    (hd : ∀ i j : ℕ, p i ≠ q j) :
    ∀ (k m : ℕ) (P Q : List ℕ), (∀ x ∈ P, ∃ i, p i = x) → (∀ y ∈ Q, ∃ j, q j = y) →
      good N k (p m) (q m) P Q = true → False := by
  intro k
  induction k with
  | zero => intro m P Q _ _ h; simp [good] at h
  | succ k ih =>
    intro m P Q hP hQ h
    simp only [good, List.all_eq_true] at h
    have h1 := h _ (hs m).1 _ (hs m).2
    simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h1
    rcases h1 with ((hx | hy) | he) | hg
    · obtain ⟨j, hj⟩ := hQ _ hx
      exact hd (m + 1) j hj.symm
    · obtain ⟨i, hi⟩ := hP _ hy
      exact hd i (m + 1) hi
    · exact hd (m + 1) (m + 1) he
    · refine ih (m + 1) _ _ ?_ ?_ hg
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨m + 1, rfl⟩
        · exact hP x hx
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨m + 1, rfl⟩
        · exact hQ y hy

end PEqualNP.Outside.L_lib_26992_aux

theorem PEqualNP.Outside.L_lib_26992 : (
  let N : List (List ℕ) := [[3, 7, 8], [0, 7], [0, 5], [4, 8, 9], [5, 9, 10], [6, 10, 11], [1, 11], [2, 8], [2, 9], [2, 10], [2, 11], [1, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hs, hd⟩
  refine PEqualNP.Outside.L_lib_26992_aux.walk _ p q hs hd 6 0 [1] [2] ?_ ?_ ?_
  · intro x hx; simp at hx; exact ⟨0, by rw [hp0, hx]⟩
  · intro y hy; simp at hy; exact ⟨0, by rw [hq0, hy]⟩
  · rw [hp0, hq0]; decide
