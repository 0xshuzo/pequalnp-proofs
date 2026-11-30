import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_90445.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276808392 * 2 ^ 32 + 4276150400) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.and,[3,4]⟩,⟨.and,[2,7]⟩,⟨.or,[0,8]⟩,⟨.or,[2,7]⟩,⟨.and,[1,10]⟩,⟨.or,[3,4]⟩,⟨.or,[6,12]⟩,⟨.and,[9,13]⟩,⟨.and,[10,13]⟩,⟨.or,[5,15]⟩,⟨.or,[11,14]⟩,⟨.and,[16,17]⟩], 18⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 13 := rfl

theorem checked : Monotone2 smallCircuit ∧ smallCircuit.size = 13 ∧
    ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  refine ⟨?_,rfl,witnessCorrect⟩
  intro g hg
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using witnessMonotone g hg
end PEqualNP.Outside.L_meta_90445.Control
