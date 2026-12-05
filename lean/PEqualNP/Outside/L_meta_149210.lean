import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149210_aux

theorem PEqualNP.Outside.L_meta_149210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727513758454000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149210_aux.witness, PEqualNP.Outside.L_meta_149210_aux.basis, by decide, ?_⟩
  decide +kernel
