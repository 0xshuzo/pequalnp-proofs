import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165591_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165591_aux

theorem PEqualNP.Outside.L_meta_165591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18436892230479052748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165591_aux.witness, PEqualNP.Outside.L_meta_165591_aux.basis, by decide, ?_⟩
  decide +kernel
