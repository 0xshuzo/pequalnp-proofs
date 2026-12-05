import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158404_aux

theorem PEqualNP.Outside.L_meta_158404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280789247066112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158404_aux.witness, PEqualNP.Outside.L_meta_158404_aux.basis, by decide, ?_⟩
  decide +kernel
