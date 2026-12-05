import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149078_aux

theorem PEqualNP.Outside.L_meta_149078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17316604454062059520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149078_aux.witness, PEqualNP.Outside.L_meta_149078_aux.basis, by decide, ?_⟩
  decide +kernel
