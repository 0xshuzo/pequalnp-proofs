import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170812_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170812_aux

theorem PEqualNP.Outside.L_meta_170812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (522141503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170812_aux.witness, PEqualNP.Outside.L_meta_170812_aux.basis, by decide, ?_⟩
  decide +kernel
