import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159007_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159007_aux

theorem PEqualNP.Outside.L_meta_159007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816785364951438613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159007_aux.witness, PEqualNP.Outside.L_meta_159007_aux.basis, by decide, ?_⟩
  decide +kernel
