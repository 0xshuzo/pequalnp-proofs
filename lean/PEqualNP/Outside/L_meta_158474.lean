import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158474_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158474_aux

theorem PEqualNP.Outside.L_meta_158474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750701759121658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158474_aux.witness, PEqualNP.Outside.L_meta_158474_aux.basis, by decide, ?_⟩
  decide +kernel
