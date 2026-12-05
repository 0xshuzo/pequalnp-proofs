import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161435_aux

theorem PEqualNP.Outside.L_meta_161435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596957055372536575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_161435_aux.witness, PEqualNP.Outside.L_meta_161435_aux.basis, by decide, ?_⟩
  decide +kernel
