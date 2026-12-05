import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168258_aux

theorem PEqualNP.Outside.L_meta_168258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879592857536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168258_aux.witness, PEqualNP.Outside.L_meta_168258_aux.basis, by decide, ?_⟩
  decide +kernel
