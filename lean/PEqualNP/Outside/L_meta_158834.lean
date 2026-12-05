import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158834_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158834_aux

theorem PEqualNP.Outside.L_meta_158834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072867335628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158834_aux.witness, PEqualNP.Outside.L_meta_158834_aux.basis, by decide, ?_⟩
  decide +kernel
