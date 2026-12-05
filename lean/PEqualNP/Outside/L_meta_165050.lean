import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165050_aux

theorem PEqualNP.Outside.L_meta_165050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349106799703927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165050_aux.witness, PEqualNP.Outside.L_meta_165050_aux.basis, by decide, ?_⟩
  decide +kernel
