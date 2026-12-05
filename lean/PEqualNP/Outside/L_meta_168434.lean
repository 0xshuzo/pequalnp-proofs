import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168434_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168434_aux

theorem PEqualNP.Outside.L_meta_168434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727538085458160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168434_aux.witness, PEqualNP.Outside.L_meta_168434_aux.basis, by decide, ?_⟩
  decide +kernel
