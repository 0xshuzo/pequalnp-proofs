import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171351_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171351_aux

theorem PEqualNP.Outside.L_meta_171351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069700915507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171351_aux.witness, PEqualNP.Outside.L_meta_171351_aux.basis, by decide, ?_⟩
  decide +kernel
