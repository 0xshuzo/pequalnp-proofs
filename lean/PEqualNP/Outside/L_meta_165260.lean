import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165260_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165260_aux

theorem PEqualNP.Outside.L_meta_165260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818189573553920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165260_aux.C0, PEqualNP.Outside.L_meta_165260_aux.fan, by decide, by decide +kernel⟩
