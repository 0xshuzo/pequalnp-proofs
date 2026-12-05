import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165069_aux

theorem PEqualNP.Outside.L_meta_165069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344644166089150223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165069_aux.witness, PEqualNP.Outside.L_meta_165069_aux.basis, by decide, ?_⟩
  decide +kernel
