import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142315_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142315_aux

theorem PEqualNP.Outside.L_meta_142315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12152963598754250751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142315_aux.witness, PEqualNP.Outside.L_meta_142315_aux.basis, by decide, ?_⟩
  decide +kernel
