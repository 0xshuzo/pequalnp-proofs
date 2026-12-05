import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142928_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142928_aux

theorem PEqualNP.Outside.L_meta_142928 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483966590975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142928_aux.witness, PEqualNP.Outside.L_meta_142928_aux.basis, by decide, ?_⟩
  decide +kernel
