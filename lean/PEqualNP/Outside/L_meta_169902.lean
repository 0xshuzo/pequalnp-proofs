import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169902_aux

theorem PEqualNP.Outside.L_meta_169902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612321861205947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_169902_aux.witness, PEqualNP.Outside.L_meta_169902_aux.basis, by decide, ?_⟩
  decide +kernel
