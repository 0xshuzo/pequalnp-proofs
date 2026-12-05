import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158836_aux

theorem PEqualNP.Outside.L_meta_158836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196747259544063180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158836_aux.witness, PEqualNP.Outside.L_meta_158836_aux.basis, by decide, ?_⟩
  decide +kernel
