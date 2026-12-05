import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158469_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158469_aux

theorem PEqualNP.Outside.L_meta_158469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14196970028926354693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158469_aux.witness, PEqualNP.Outside.L_meta_158469_aux.basis, by decide, ?_⟩
  decide +kernel
