import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142555_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142555_aux

theorem PEqualNP.Outside.L_meta_142555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13452457355164826288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142555_aux.witness, PEqualNP.Outside.L_meta_142555_aux.basis, by decide, ?_⟩
  decide +kernel
