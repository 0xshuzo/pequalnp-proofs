import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158162_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158162_aux

theorem PEqualNP.Outside.L_meta_158162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691272300407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158162_aux.C0, PEqualNP.Outside.L_meta_158162_aux.fan, by decide, by decide +kernel⟩
