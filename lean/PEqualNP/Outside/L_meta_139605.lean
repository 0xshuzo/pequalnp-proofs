import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139605_aux

theorem PEqualNP.Outside.L_meta_139605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472275312702652416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139605_aux.witness, PEqualNP.Outside.L_meta_139605_aux.basis, by decide, ?_⟩
  decide +kernel
