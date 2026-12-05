import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148082_aux

theorem PEqualNP.Outside.L_meta_148082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361789168987493717 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148082_aux.witness, PEqualNP.Outside.L_meta_148082_aux.basis, by decide, ?_⟩
  decide +kernel
