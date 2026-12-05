import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149348_aux

theorem PEqualNP.Outside.L_meta_149348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035472221445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149348_aux.witness, PEqualNP.Outside.L_meta_149348_aux.basis, by decide, ?_⟩
  decide +kernel
