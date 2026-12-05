import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171143_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171143_aux

theorem PEqualNP.Outside.L_meta_171143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125175870283841295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171143_aux.C0, PEqualNP.Outside.L_meta_171143_aux.fan, by decide, by decide +kernel⟩
