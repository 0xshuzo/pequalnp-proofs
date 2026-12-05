import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158947_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158947_aux

theorem PEqualNP.Outside.L_meta_158947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18139368708965661354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158947_aux.witness, PEqualNP.Outside.L_meta_158947_aux.basis, by decide, ?_⟩
  decide +kernel
