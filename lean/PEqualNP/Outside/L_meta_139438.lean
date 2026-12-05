import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139438_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139438_aux

theorem PEqualNP.Outside.L_meta_139438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524617979477881651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139438_aux.witness, PEqualNP.Outside.L_meta_139438_aux.basis, by decide, ?_⟩
  decide +kernel
