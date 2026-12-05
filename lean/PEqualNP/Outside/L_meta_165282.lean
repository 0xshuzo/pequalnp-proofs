import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165282_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165282_aux

theorem PEqualNP.Outside.L_meta_165282 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709529791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165282_aux.C0, PEqualNP.Outside.L_meta_165282_aux.fan, by decide, by decide +kernel⟩
