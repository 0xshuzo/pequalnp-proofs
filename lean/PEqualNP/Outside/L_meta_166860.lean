import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166860_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166860_aux

theorem PEqualNP.Outside.L_meta_166860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316969682320997307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166860_aux.witness, PEqualNP.Outside.L_meta_166860_aux.basis, by decide, ?_⟩
  decide +kernel
