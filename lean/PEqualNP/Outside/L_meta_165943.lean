import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165943_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165943_aux

theorem PEqualNP.Outside.L_meta_165943 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302054897563791600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165943_aux.witness, PEqualNP.Outside.L_meta_165943_aux.basis, by decide, ?_⟩
  decide +kernel
