import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166436_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166436_aux

theorem PEqualNP.Outside.L_meta_166436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083678660336025600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166436_aux.witness, PEqualNP.Outside.L_meta_166436_aux.basis, by decide, ?_⟩
  decide +kernel
