import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165068_aux

theorem PEqualNP.Outside.L_meta_165068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630684855391573 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165068_aux.witness, PEqualNP.Outside.L_meta_165068_aux.basis, by decide, ?_⟩
  decide +kernel
