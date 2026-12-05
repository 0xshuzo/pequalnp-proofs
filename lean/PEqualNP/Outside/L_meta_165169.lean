import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165169_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165169_aux

theorem PEqualNP.Outside.L_meta_165169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757450445861485306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165169_aux.C0, PEqualNP.Outside.L_meta_165169_aux.fan, by decide, by decide +kernel⟩
