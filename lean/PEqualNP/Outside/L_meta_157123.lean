import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157123_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157123_aux

theorem PEqualNP.Outside.L_meta_157123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027747327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157123_aux.C0, PEqualNP.Outside.L_meta_157123_aux.fan, by decide, by decide +kernel⟩
