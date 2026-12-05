import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165599_aux

theorem PEqualNP.Outside.L_meta_165599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738485957095616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165599_aux.witness, PEqualNP.Outside.L_meta_165599_aux.basis, by decide, ?_⟩
  decide +kernel
