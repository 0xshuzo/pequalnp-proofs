import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26441 :
  let N : List (List ℕ) := [[1, 3], [2, 7], [0, 1], [1, 4], [2, 5], [1, 6], [1, 2], [2, 6, 8], [0, 9], [2, 10], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  let vP : List ℕ := [3, 4, 2, 0]
  let vQ : List ℕ := [7, 6, 1]
  let nextP : Fin 4 → Fin 4 := fun s => if h : s.1 + 1 < 4 then ⟨s.1 + 1, h⟩ else ⟨0, by decide⟩
  let nextQ : Fin 3 → Fin 3 := fun s => if h : s.1 + 1 < 3 then ⟨s.1 + 1, h⟩ else ⟨0, by decide⟩
  let sP : ℕ → Fin 4 := fun i => Nat.rec ⟨0, by decide⟩ (fun _ acc => nextP acc) i
  let sQ : ℕ → Fin 3 := fun j => Nat.rec ⟨0, by decide⟩ (fun _ acc => nextQ acc) j
  let p : ℕ → ℕ := fun i => vP.getD (sP i).1 0
  let q : ℕ → ℕ := fun j => vQ.getD (sQ j).1 0
  have hstepP : ∀ s : Fin 4, vP.getD (nextP s).1 0 ∈ N.getD (vP.getD s.1 0) [] := by decide
  have hstepQ : ∀ s : Fin 3, vQ.getD (nextQ s).1 0 ∈ N.getD (vQ.getD s.1 0) [] := by decide
  have hdisj : ∀ (a : Fin 4) (b : Fin 3), vP.getD a.1 0 ≠ vQ.getD b.1 0 := by decide
  exact ⟨p, q, rfl, rfl, fun i => ⟨hstepP (sP i), hstepQ (sQ i)⟩, fun i j => hdisj (sP i) (sQ j)⟩
