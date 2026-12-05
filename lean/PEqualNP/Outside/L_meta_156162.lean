import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156162_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156162_aux

theorem PEqualNP.Outside.L_meta_156162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567539794175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156162_aux.C0, PEqualNP.Outside.L_meta_156162_aux.fan, by decide, by decide +kernel⟩
