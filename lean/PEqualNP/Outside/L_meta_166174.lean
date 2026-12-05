import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166174_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166174_aux

theorem PEqualNP.Outside.L_meta_166174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532142843248639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166174_aux.C0, PEqualNP.Outside.L_meta_166174_aux.fan, by decide, by decide +kernel⟩
