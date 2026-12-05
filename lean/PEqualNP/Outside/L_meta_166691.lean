import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166691_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166691_aux

theorem PEqualNP.Outside.L_meta_166691 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135462203456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166691_aux.C0, PEqualNP.Outside.L_meta_166691_aux.fan, by decide, by decide +kernel⟩
