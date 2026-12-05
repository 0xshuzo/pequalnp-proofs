import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142734_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142734_aux

theorem PEqualNP.Outside.L_meta_142734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709538440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142734_aux.witness, PEqualNP.Outside.L_meta_142734_aux.basis, by decide, ?_⟩
  decide +kernel
