import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159088_aux

theorem PEqualNP.Outside.L_meta_159088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069588585055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159088_aux.witness, PEqualNP.Outside.L_meta_159088_aux.basis, by decide, ?_⟩
  decide +kernel
