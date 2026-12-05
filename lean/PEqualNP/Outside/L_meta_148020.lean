import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148020_aux

theorem PEqualNP.Outside.L_meta_148020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148907520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148020_aux.witness, PEqualNP.Outside.L_meta_148020_aux.basis, by decide, ?_⟩
  decide +kernel
