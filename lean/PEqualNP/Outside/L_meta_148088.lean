import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148088_aux

theorem PEqualNP.Outside.L_meta_148088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929280992116565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148088_aux.witness, PEqualNP.Outside.L_meta_148088_aux.basis, by decide, ?_⟩
  decide +kernel
