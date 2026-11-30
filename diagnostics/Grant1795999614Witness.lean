import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_93355.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := Nat.testBit (3941132936 * 2 ^ 32 + 3936911360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.and,[1,2]⟩,⟨.and,[2,4]⟩,⟨.or,[3,5]⟩,⟨.or,[3,8]⟩,⟨.or,[4,5]⟩,⟨.and,[0,11]⟩,⟨.and,[7,9]⟩,⟨.and,[10,11]⟩,⟨.or,[6,14]⟩,⟨.or,[12,13]⟩,⟨.and,[15,16]⟩], 17⟩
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
end PEqualNP.Outside.L_meta_93355.Control
