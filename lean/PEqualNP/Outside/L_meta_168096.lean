import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168096_aux

theorem PEqualNP.Outside.L_meta_168096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818344406950048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168096_aux.witness, PEqualNP.Outside.L_meta_168096_aux.basis, by decide, ?_⟩
  decide +kernel
