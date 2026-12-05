import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167112_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167112_aux

theorem PEqualNP.Outside.L_meta_167112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135451106884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167112_aux.C0, PEqualNP.Outside.L_meta_167112_aux.fan, by decide, by decide +kernel⟩
