import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168282_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168282_aux

theorem PEqualNP.Outside.L_meta_168282 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727447891083264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168282_aux.C0, PEqualNP.Outside.L_meta_168282_aux.fan, by decide, by decide +kernel⟩
