import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158998_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [12, 7]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158998_aux

theorem PEqualNP.Outside.L_meta_158998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446459287312858364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158998_aux.witness, PEqualNP.Outside.L_meta_158998_aux.basis, by decide, ?_⟩
  decide +kernel
