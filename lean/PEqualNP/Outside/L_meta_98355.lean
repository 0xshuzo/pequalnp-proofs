import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98355 : let F : List Bool → Bool := fun l => (List.range 2).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 5 ∧ (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 5 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 5 → w ≠ 0) ∧ (5 ≤ w → ∀ g ∈ C.gates[w - 5]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) := by
  dsimp only
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4,1]⟩, ⟨.or, [3,5]⟩, ⟨.and, [4,2]⟩, ⟨.and, [7,0]⟩, ⟨.or, [6,8]⟩], 9⟩
  refine ⟨C, 6, ?_, by decide, by decide +kernel, by decide, ?_, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, C]
  · refine ⟨{w : ℕ | w ≠ 0 ∧ w ≠ 2 ∧ w ≤ 6}, by decide, ?_⟩
    intro w hw
    change w ≠ 0 ∧ w ≠ 2 ∧ w ≤ 6 at hw
    refine ⟨fun _ => hw.1, ?_⟩
    intro h g hg i hi _
    have split : w = 5 ∨ w = 6 := by omega
    rcases split with rfl | rfl <;> simp [C] at hg <;> subst g <;> simp at hi <;>
      change i ≠ 0 ∧ i ≠ 2 ∧ i ≤ 6 <;> omega
