import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165162_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165162_aux

theorem PEqualNP.Outside.L_meta_165162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170079845266227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165162_aux.C0, PEqualNP.Outside.L_meta_165162_aux.fan, by decide, by decide +kernel⟩

