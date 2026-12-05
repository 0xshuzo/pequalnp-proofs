import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165876_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165876_aux

theorem PEqualNP.Outside.L_meta_165876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348866281518079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165876_aux.witness, PEqualNP.Outside.L_meta_165876_aux.basis, by decide, ?_⟩
  decide +kernel
