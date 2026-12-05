import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165832_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165832_aux

theorem PEqualNP.Outside.L_meta_165832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6072070852878073036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165832_aux.C0, PEqualNP.Outside.L_meta_165832_aux.fan, by decide, by decide +kernel⟩
