import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165241_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165241_aux

theorem PEqualNP.Outside.L_meta_165241 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505978427647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165241_aux.C0, PEqualNP.Outside.L_meta_165241_aux.fan, by decide, by decide +kernel⟩

