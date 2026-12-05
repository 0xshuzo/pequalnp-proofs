import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139586_aux

theorem PEqualNP.Outside.L_meta_139586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062436906849446570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139586_aux.witness, PEqualNP.Outside.L_meta_139586_aux.basis, by decide, ?_⟩
  decide +kernel
