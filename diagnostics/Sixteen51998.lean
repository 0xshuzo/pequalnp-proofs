import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_51998
open PEqualNP.CircuitLowerBounds

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def smallCircuit : Circuit := ⟨[⟨.or,[0,4]⟩,⟨.or,[2,8]⟩,⟨.or,[1,3]⟩,⟨.or,[9,10]⟩,⟨.or,[3,5]⟩,⟨.or,[1,7]⟩,⟨.or,[5,7]⟩,⟨.and,[13,12]⟩,⟨.and,[6,11]⟩,⟨.and,[8,2]⟩,⟨.and,[4,0]⟩,⟨.and,[14,9]⟩,⟨.or,[15,16]⟩,⟨.or,[20,17]⟩,⟨.or,[21,18]⟩,⟨.or,[22,19]⟩], 23⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 16 := rfl

theorem upperSixteen : ∃ (C : Circuit), C.gates.length = 16 ∧ (∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x :=
  ⟨smallCircuit,witnessSize,witnessMonotone,witnessCorrect⟩

end PEqualNP.Outside.L_meta_51998

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_51998 in
theorem PEqualNP.Outside.L_meta_51998 : ∃ C : Circuit, C.gates.length = 16 ∧ (∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x := upperSixteen
