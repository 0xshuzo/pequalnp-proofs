import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149327_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149327_aux

theorem PEqualNP.Outside.L_meta_149327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474032800251699 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149327_aux.witness, PEqualNP.Outside.L_meta_149327_aux.basis, by decide, ?_⟩
  decide +kernel
