import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170415_aux

theorem PEqualNP.Outside.L_meta_170415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657973980592880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170415_aux.witness, PEqualNP.Outside.L_meta_170415_aux.basis, by decide, ?_⟩
  decide +kernel
