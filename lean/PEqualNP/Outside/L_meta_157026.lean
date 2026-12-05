import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157026_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157026_aux

theorem PEqualNP.Outside.L_meta_157026 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157443869215821840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157026_aux.witness, PEqualNP.Outside.L_meta_157026_aux.basis, by decide, ?_⟩
  decide +kernel
