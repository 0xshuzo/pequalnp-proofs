import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165752_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 3]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165752_aux

theorem PEqualNP.Outside.L_meta_165752 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529407460603334400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165752_aux.C0, PEqualNP.Outside.L_meta_165752_aux.fan, by decide, by decide +kernel⟩
