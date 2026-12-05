import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158642_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158642_aux

theorem PEqualNP.Outside.L_meta_158642 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610622463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158642_aux.witness, PEqualNP.Outside.L_meta_158642_aux.basis, by decide, ?_⟩
  decide +kernel
