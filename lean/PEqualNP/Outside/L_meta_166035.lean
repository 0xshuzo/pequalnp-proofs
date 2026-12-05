import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166035_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166035_aux

theorem PEqualNP.Outside.L_meta_166035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027808254 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166035_aux.C0, PEqualNP.Outside.L_meta_166035_aux.fan, by decide, by decide +kernel⟩
