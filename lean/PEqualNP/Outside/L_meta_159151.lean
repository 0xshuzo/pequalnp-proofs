import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159151_aux

theorem PEqualNP.Outside.L_meta_159151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635809647344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159151_aux.witness, PEqualNP.Outside.L_meta_159151_aux.basis, by decide, ?_⟩
  decide +kernel
