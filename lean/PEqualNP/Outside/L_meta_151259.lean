import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151259_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151259_aux

theorem PEqualNP.Outside.L_meta_151259 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658122851652141050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151259_aux.C0, PEqualNP.Outside.L_meta_151259_aux.fan, by decide, by decide +kernel⟩
