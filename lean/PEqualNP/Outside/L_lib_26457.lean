import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26457 : (
  let N : List (List ℕ) := [[2, 5], [0, 2], [3, 4], [0, 1, 2], [3, 6], [2, 3], [1, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  have hp : ∀ i : ℕ, (Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => if r + 1 < 3 then r + 1 else 0) i) < 3 := by
    intro i
    induction i with
    | zero => decide
    | succ n ih => simp only; split <;> omega
  have hq : ∀ i : ℕ, (Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => if r + 1 < 4 then r + 1 else 0) i) < 4 := by
    intro i
    induction i with
    | zero => decide
    | succ n ih => simp only; split <;> omega
  have sp : ∀ r : ℕ, r < 3 → ([0,5,3] : List ℕ).getD (if r + 1 < 3 then r + 1 else 0) 0 ∈ ([[2,5],[0,2],[3,4],[0,1,2],[3,6],[2,3],[1,3]] : List (List ℕ)).getD (([0,5,3] : List ℕ).getD r 0) [] := by decide
  have sq : ∀ r : ℕ, r < 4 → ([4,6,1,2] : List ℕ).getD (if r + 1 < 4 then r + 1 else 0) 0 ∈ ([[2,5],[0,2],[3,4],[0,1,2],[3,6],[2,3],[1,3]] : List (List ℕ)).getD (([4,6,1,2] : List ℕ).getD r 0) [] := by decide
  have dj : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 4 → ([0,5,3] : List ℕ).getD r 0 ≠ ([4,6,1,2] : List ℕ).getD s 0 := by decide
  refine ⟨fun i => ([0,5,3] : List ℕ).getD (Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => if r + 1 < 3 then r + 1 else 0) i) 0, fun i => ([4,6,1,2] : List ℕ).getD (Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => if r + 1 < 4 then r + 1 else 0) i) 0, rfl, rfl, fun i => ⟨sp _ (hp i), sq _ (hq i)⟩, fun i j => dj _ (hp i) _ (hq j)⟩
