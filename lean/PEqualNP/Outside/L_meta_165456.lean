import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165456_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165456_aux

theorem PEqualNP.Outside.L_meta_165456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070969245927799432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165456_aux.witness, PEqualNP.Outside.L_meta_165456_aux.basis, by decide, ?_⟩
  decide +kernel
