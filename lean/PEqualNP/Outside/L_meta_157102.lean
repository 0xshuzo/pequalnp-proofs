import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157102_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157102_aux

theorem PEqualNP.Outside.L_meta_157102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365880162888970480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157102_aux.C0, PEqualNP.Outside.L_meta_157102_aux.fan, by decide, by decide +kernel⟩
