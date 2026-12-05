import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149302_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149302_aux

theorem PEqualNP.Outside.L_meta_149302 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3221258240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149302_aux.witness, PEqualNP.Outside.L_meta_149302_aux.basis, by decide, ?_⟩
  decide +kernel
