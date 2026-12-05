import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139376_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139376_aux

theorem PEqualNP.Outside.L_meta_139376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445320141726740720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139376_aux.witness, PEqualNP.Outside.L_meta_139376_aux.basis, by decide, ?_⟩
  decide +kernel
