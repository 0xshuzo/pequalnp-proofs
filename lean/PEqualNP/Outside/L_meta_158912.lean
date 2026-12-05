import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158912_aux

theorem PEqualNP.Outside.L_meta_158912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15923827562456599756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158912_aux.witness, PEqualNP.Outside.L_meta_158912_aux.basis, by decide, ?_⟩
  decide +kernel
