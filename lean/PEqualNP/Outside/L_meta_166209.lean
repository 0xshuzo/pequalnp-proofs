import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166209_aux

theorem PEqualNP.Outside.L_meta_166209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299236778831751854 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166209_aux.witness, PEqualNP.Outside.L_meta_166209_aux.basis, by decide, ?_⟩
  decide +kernel
