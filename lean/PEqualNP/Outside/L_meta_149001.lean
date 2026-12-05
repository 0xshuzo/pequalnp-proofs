import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149001_aux

theorem PEqualNP.Outside.L_meta_149001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207390840155597512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149001_aux.witness, PEqualNP.Outside.L_meta_149001_aux.basis, by decide, ?_⟩
  decide +kernel
