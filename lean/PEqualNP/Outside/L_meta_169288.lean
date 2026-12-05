import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169288_aux

theorem PEqualNP.Outside.L_meta_169288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3938511552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169288_aux.witness, PEqualNP.Outside.L_meta_169288_aux.basis, by decide, ?_⟩
  decide +kernel
