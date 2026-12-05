import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158940_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158940_aux

theorem PEqualNP.Outside.L_meta_158940 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518678104060672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158940_aux.witness, PEqualNP.Outside.L_meta_158940_aux.basis, by decide, ?_⟩
  decide +kernel
