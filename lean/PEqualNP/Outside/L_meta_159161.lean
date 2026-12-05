import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159161_aux

theorem PEqualNP.Outside.L_meta_159161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868926511669837824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159161_aux.witness, PEqualNP.Outside.L_meta_159161_aux.basis, by decide, ?_⟩
  decide +kernel
