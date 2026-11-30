import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_92876.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677352 * 2 ^ 32 + 4274561152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[1,3]⟩,⟨.and,[0,7]⟩,⟨.and,[3,4]⟩,⟨.and,[4,7]⟩,⟨.or,[5,10]⟩,⟨.and,[6,11]⟩,⟨.and,[2,12]⟩,⟨.or,[2,12]⟩,⟨.or,[8,9]⟩,⟨.or,[13,15]⟩,⟨.and,[14,16]⟩], 17⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 12 := rfl

theorem checked : Monotone2 smallCircuit ∧ smallCircuit.size = 12 ∧
    ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  refine ⟨?_,rfl,witnessCorrect⟩
  intro g hg
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using witnessMonotone g hg
end PEqualNP.Outside.L_meta_92876.Control
