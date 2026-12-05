import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168563_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168563_aux

theorem PEqualNP.Outside.L_meta_168563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414588693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168563_aux.witness, PEqualNP.Outside.L_meta_168563_aux.basis, by decide, ?_⟩
  decide +kernel
