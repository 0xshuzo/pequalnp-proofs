import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165150_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165150_aux

theorem PEqualNP.Outside.L_meta_165150 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719114078010526924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165150_aux.C0, PEqualNP.Outside.L_meta_165150_aux.fan, by decide, by decide +kernel⟩

