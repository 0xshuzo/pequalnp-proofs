import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158911_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158911_aux

theorem PEqualNP.Outside.L_meta_158911 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432614026442702848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158911_aux.witness, PEqualNP.Outside.L_meta_158911_aux.basis, by decide, ?_⟩
  decide +kernel
