import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159077_aux

theorem PEqualNP.Outside.L_meta_159077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967542331473920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159077_aux.witness, PEqualNP.Outside.L_meta_159077_aux.basis, by decide, ?_⟩
  decide +kernel
