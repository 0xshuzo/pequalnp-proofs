import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158624_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158624_aux

theorem PEqualNP.Outside.L_meta_158624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9290926033428545536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158624_aux.witness, PEqualNP.Outside.L_meta_158624_aux.basis, by decide, ?_⟩
  decide +kernel
