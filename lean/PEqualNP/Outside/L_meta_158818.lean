import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158818_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158818_aux

theorem PEqualNP.Outside.L_meta_158818 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465148400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158818_aux.witness, PEqualNP.Outside.L_meta_158818_aux.basis, by decide, ?_⟩
  decide +kernel
