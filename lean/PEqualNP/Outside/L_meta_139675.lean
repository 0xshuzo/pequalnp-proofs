import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139675_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139675_aux

theorem PEqualNP.Outside.L_meta_139675 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708568560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139675_aux.witness, PEqualNP.Outside.L_meta_139675_aux.basis, by decide, ?_⟩
  decide +kernel
