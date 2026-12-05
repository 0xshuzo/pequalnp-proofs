import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158892_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158892_aux

theorem PEqualNP.Outside.L_meta_158892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54044023598140620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158892_aux.witness, PEqualNP.Outside.L_meta_158892_aux.basis, by decide, ?_⟩
  decide +kernel
