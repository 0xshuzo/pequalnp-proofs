import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48843
open PEqualNP.CircuitLowerBounds
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677320 * 2 ^ 32 + 3940597888) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.and,[1,2]⟩,⟨.and,[6,3]⟩,⟨.or,[8,2]⟩,⟨.and,[9,4]⟩,⟨.and,[0,10]⟩,⟨.or,[0,10]⟩,⟨.or,[5,12]⟩,⟨.and,[1,13]⟩,⟨.or,[14,3]⟩,⟨.and,[12,5]⟩,⟨.or,[7,16]⟩,⟨.and,[15,17]⟩,⟨.or,[11,18]⟩],19⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 14 := rfl

end PEqualNP.Outside.L_meta_48843
