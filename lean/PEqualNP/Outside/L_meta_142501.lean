import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142501_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142501_aux

theorem PEqualNP.Outside.L_meta_142501 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829380182385186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142501_aux.witness, PEqualNP.Outside.L_meta_142501_aux.basis, by decide, ?_⟩
  decide +kernel
