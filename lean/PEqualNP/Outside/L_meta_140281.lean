import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140281_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [0, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140281_aux

theorem PEqualNP.Outside.L_meta_140281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473099951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140281_aux.witness, PEqualNP.Outside.L_meta_140281_aux.basis, by decide, ?_⟩
  decide +kernel
