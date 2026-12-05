import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166895_aux

theorem PEqualNP.Outside.L_meta_166895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14714328926981652735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_166895_aux.witness, PEqualNP.Outside.L_meta_166895_aux.basis, by decide, ?_⟩
  decide +kernel
