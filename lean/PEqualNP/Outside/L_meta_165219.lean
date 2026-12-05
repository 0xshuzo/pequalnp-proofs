import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165219_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165219_aux

theorem PEqualNP.Outside.L_meta_165219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082423308305 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165219_aux.C0, PEqualNP.Outside.L_meta_165219_aux.fan, by decide, by decide +kernel⟩

