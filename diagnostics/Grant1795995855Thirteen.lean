import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_89161.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241320 * 2 ^ 32 + 3936929920) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.and,[4,3]⟩,⟨.and,[4,5]⟩,⟨.or,[5,4]⟩,⟨.and,[8,0]⟩,⟨.or,[6,1]⟩,⟨.or,[7,0]⟩,⟨.and,[10,11]⟩,⟨.or,[12,2]⟩,⟨.and,[12,2]⟩,⟨.or,[14,3]⟩,⟨.and,[15,1]⟩,⟨.or,[9,16]⟩,⟨.and,[17,13]⟩], 18⟩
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
end PEqualNP.Outside.L_meta_89161.Control
