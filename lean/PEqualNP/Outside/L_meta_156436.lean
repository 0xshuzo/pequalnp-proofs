import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156436_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156436_aux

theorem PEqualNP.Outside.L_meta_156436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11822129414602815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156436_aux.C0, PEqualNP.Outside.L_meta_156436_aux.fan, by decide, by decide +kernel⟩
