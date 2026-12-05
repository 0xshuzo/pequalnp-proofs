import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149061_aux

theorem PEqualNP.Outside.L_meta_149061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899648728891391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149061_aux.witness, PEqualNP.Outside.L_meta_149061_aux.basis, by decide, ?_⟩
  decide +kernel
