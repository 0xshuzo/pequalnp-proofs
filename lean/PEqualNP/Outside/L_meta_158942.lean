import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158942_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158942_aux

theorem PEqualNP.Outside.L_meta_158942 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961133735313408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158942_aux.witness, PEqualNP.Outside.L_meta_158942_aux.basis, by decide, ?_⟩
  decide +kernel
