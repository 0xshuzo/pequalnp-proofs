import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148482_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148482_aux

theorem PEqualNP.Outside.L_meta_148482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217033712653766403 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148482_aux.C0, PEqualNP.Outside.L_meta_148482_aux.fan, by decide, by decide +kernel⟩
