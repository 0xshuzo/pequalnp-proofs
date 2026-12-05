import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158398_aux

theorem PEqualNP.Outside.L_meta_158398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916203375530933488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158398_aux.witness, PEqualNP.Outside.L_meta_158398_aux.basis, by decide, ?_⟩
  decide +kernel
