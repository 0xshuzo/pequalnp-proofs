import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142461_aux

theorem PEqualNP.Outside.L_meta_142461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9836011122040276992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142461_aux.witness, PEqualNP.Outside.L_meta_142461_aux.basis, by decide, ?_⟩
  decide +kernel
