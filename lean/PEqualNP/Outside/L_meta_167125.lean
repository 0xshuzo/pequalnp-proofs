import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167125_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167125_aux

theorem PEqualNP.Outside.L_meta_167125 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402595661335756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167125_aux.C0, PEqualNP.Outside.L_meta_167125_aux.fan, by decide, by decide +kernel⟩
