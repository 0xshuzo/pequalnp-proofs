import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169593_aux

theorem PEqualNP.Outside.L_meta_169593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297783021888635008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169593_aux.witness, PEqualNP.Outside.L_meta_169593_aux.basis, by decide, ?_⟩
  decide +kernel
