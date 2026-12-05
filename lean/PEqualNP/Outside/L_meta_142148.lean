import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142148_aux

theorem PEqualNP.Outside.L_meta_142148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219886040009932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142148_aux.witness, PEqualNP.Outside.L_meta_142148_aux.basis, by decide, ?_⟩
  decide +kernel
