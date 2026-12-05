import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158881_aux

theorem PEqualNP.Outside.L_meta_158881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072277893794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158881_aux.witness, PEqualNP.Outside.L_meta_158881_aux.basis, by decide, ?_⟩
  decide +kernel
