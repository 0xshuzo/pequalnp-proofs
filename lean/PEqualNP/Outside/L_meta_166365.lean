import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166365_aux

theorem PEqualNP.Outside.L_meta_166365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6193856863674826752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166365_aux.witness, PEqualNP.Outside.L_meta_166365_aux.basis, by decide, ?_⟩
  decide +kernel
