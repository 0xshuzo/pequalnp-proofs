import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171357_aux

theorem PEqualNP.Outside.L_meta_171357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107379214385152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171357_aux.witness, PEqualNP.Outside.L_meta_171357_aux.basis, by decide, ?_⟩
  decide +kernel
