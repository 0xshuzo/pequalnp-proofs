import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158842_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158842_aux

theorem PEqualNP.Outside.L_meta_158842 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777218522500351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158842_aux.witness, PEqualNP.Outside.L_meta_158842_aux.basis, by decide, ?_⟩
  decide +kernel
