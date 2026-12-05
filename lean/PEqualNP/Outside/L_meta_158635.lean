import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158635_aux

theorem PEqualNP.Outside.L_meta_158635 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086039514480895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158635_aux.witness, PEqualNP.Outside.L_meta_158635_aux.basis, by decide, ?_⟩
  decide +kernel
