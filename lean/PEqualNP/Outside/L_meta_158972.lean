import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158972_aux

theorem PEqualNP.Outside.L_meta_158972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635607269088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158972_aux.witness, PEqualNP.Outside.L_meta_158972_aux.basis, by decide, ?_⟩
  decide +kernel
