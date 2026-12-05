import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165400_aux

theorem PEqualNP.Outside.L_meta_165400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378344610675621640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165400_aux.witness, PEqualNP.Outside.L_meta_165400_aux.basis, by decide, ?_⟩
  decide +kernel
