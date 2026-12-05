import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149264_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149264_aux

theorem PEqualNP.Outside.L_meta_149264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152654306369801468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149264_aux.witness, PEqualNP.Outside.L_meta_149264_aux.basis, by decide, ?_⟩
  decide +kernel
