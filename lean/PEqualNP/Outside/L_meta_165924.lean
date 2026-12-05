import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165924_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165924_aux

theorem PEqualNP.Outside.L_meta_165924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492891087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165924_aux.witness, PEqualNP.Outside.L_meta_165924_aux.basis, by decide, ?_⟩
  decide +kernel
