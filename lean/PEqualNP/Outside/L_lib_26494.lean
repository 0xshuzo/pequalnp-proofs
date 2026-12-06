theorem PEqualNP.Outside.L_lib_26494 : (let N : List (List Nat) := [[2, 6], [5, 6], [1, 3, 6], [1, 4, 6, 7], [1, 5, 6, 7], [0, 6], [0, 2, 3, 7], [0, 2, 4, 5, 8], [1, 2, 3, 4, 5]]
∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : Nat, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j)) := by
  dsimp only
  let nextP : List Nat := [2, 0, 3, 4, 5, 0, 0, 0, 0]
  let nextQ : List Nat := [0, 6, 0, 0, 0, 0, 7, 8, 1]
  let inA : List Bool := [true, false, true, true, true, true, false, false, false]
  let inB : List Bool := [false, true, false, false, false, false, true, true, true]
  let p : Nat → Nat := fun i => Nat.rec 0 (fun _ x => nextP.getD x 0) i
  let q : Nat → Nat := fun i => Nat.rec 1 (fun _ y => nextQ.getD y 0) i
  have hA_step : ∀ x : Nat, x < 9 → inA.getD x false = true →
      nextP.getD x 0 < 9 ∧ inA.getD (nextP.getD x 0) false = true ∧
      nextP.getD x 0 ∈ ([[2, 6], [5, 6], [1, 3, 6], [1, 4, 6, 7], [1, 5, 6, 7], [0, 6], [0, 2, 3, 7], [0, 2, 4, 5, 8], [1, 2, 3, 4, 5]] : List (List Nat)).getD x [] := by decide
  have hB_step : ∀ y : Nat, y < 9 → inB.getD y false = true →
      nextQ.getD y 0 < 9 ∧ inB.getD (nextQ.getD y 0) false = true ∧
      nextQ.getD y 0 ∈ ([[2, 6], [5, 6], [1, 3, 6], [1, 4, 6, 7], [1, 5, 6, 7], [0, 6], [0, 2, 3, 7], [0, 2, 4, 5, 8], [1, 2, 3, 4, 5]] : List (List Nat)).getD y [] := by decide
  have hAB : ∀ x : Nat, x < 9 → inA.getD x false = true → inB.getD x false = true → False := by decide
  have hpA : ∀ i : Nat, p i < 9 ∧ inA.getD (p i) false = true := by
    intro i
    induction i with
    | zero => decide
    | succ k ih =>
      have h := hA_step (p k) ih.1 ih.2
      exact ⟨h.1, h.2.1⟩
  have hqB : ∀ j : Nat, q j < 9 ∧ inB.getD (q j) false = true := by
    intro j
    induction j with
    | zero => decide
    | succ k ih =>
      have h := hB_step (q k) ih.1 ih.2
      exact ⟨h.1, h.2.1⟩
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨(hA_step (p i) (hpA i).1 (hpA i).2).2.2, (hB_step (q i) (hqB i).1 (hqB i).2).2.2⟩
  · intro i j hij
    have h1 := hpA i
    have h2 := hqB j
    rw [hij] at h1
    exact hAB (q j) h2.1 h1.2 h2.2
