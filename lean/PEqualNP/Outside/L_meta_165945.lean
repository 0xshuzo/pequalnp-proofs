import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165945_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165945_aux

theorem PEqualNP.Outside.L_meta_165945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876494606368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165945_aux.witness, PEqualNP.Outside.L_meta_165945_aux.basis, by decide, ?_⟩
  decide +kernel
