import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158930_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158930_aux

theorem PEqualNP.Outside.L_meta_158930 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923207111573503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158930_aux.witness, PEqualNP.Outside.L_meta_158930_aux.basis, by decide, ?_⟩
  decide +kernel
