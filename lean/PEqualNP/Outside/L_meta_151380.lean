import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151380_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151380_aux

theorem PEqualNP.Outside.L_meta_151380 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6072256152119606476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151380_aux.C0, PEqualNP.Outside.L_meta_151380_aux.fan, by decide, by decide +kernel⟩
