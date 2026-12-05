import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165061_aux

theorem PEqualNP.Outside.L_meta_165061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519769059229951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165061_aux.witness, PEqualNP.Outside.L_meta_165061_aux.basis, by decide, ?_⟩
  decide +kernel
