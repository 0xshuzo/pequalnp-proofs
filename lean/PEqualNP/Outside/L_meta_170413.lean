import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170413_aux

theorem PEqualNP.Outside.L_meta_170413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085099281167092940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170413_aux.witness, PEqualNP.Outside.L_meta_170413_aux.basis, by decide, ?_⟩
  decide +kernel
