import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158600_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [12, 7]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158600_aux

theorem PEqualNP.Outside.L_meta_158600 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294136348689 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158600_aux.witness, PEqualNP.Outside.L_meta_158600_aux.basis, by decide, ?_⟩
  decide +kernel
