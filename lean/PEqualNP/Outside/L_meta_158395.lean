import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158395_aux

theorem PEqualNP.Outside.L_meta_158395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2314850209005305856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158395_aux.witness, PEqualNP.Outside.L_meta_158395_aux.basis, by decide, ?_⟩
  decide +kernel
