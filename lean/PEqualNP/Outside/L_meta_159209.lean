import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159209_aux

theorem PEqualNP.Outside.L_meta_159209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382470937226 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159209_aux.witness, PEqualNP.Outside.L_meta_159209_aux.basis, by decide, ?_⟩
  decide +kernel
