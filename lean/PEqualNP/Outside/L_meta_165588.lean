import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165588_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165588_aux

theorem PEqualNP.Outside.L_meta_165588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374348709126899848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165588_aux.witness, PEqualNP.Outside.L_meta_165588_aux.basis, by decide, ?_⟩
  decide +kernel
