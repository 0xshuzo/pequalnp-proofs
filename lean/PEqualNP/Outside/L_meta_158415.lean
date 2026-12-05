import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158415_aux

theorem PEqualNP.Outside.L_meta_158415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966856579503615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158415_aux.witness, PEqualNP.Outside.L_meta_158415_aux.basis, by decide, ?_⟩
  decide +kernel
