import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_92676.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677320 * 2 ^ 32 + 3941116032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.and,[1,2]⟩,⟨.or,[0,6]⟩,⟨.or,[1,3]⟩,⟨.and,[1,3]⟩,⟨.or,[2,9]⟩,⟨.and,[0,10]⟩,⟨.and,[4,7]⟩,⟨.and,[7,8]⟩,⟨.or,[5,11]⟩,⟨.and,[8,14]⟩,⟨.or,[12,15]⟩,⟨.and,[4,10]⟩,⟨.or,[13,17]⟩,⟨.and,[16,18]⟩], 19⟩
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

theorem checked : Monotone2 smallCircuit ∧ smallCircuit.size = 14 ∧
    ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  refine ⟨?_,rfl,witnessCorrect⟩
  intro g hg
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using witnessMonotone g hg
end PEqualNP.Outside.L_meta_92676.Control
