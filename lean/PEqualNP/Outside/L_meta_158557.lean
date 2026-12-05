import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158557_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [2]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158557_aux

theorem PEqualNP.Outside.L_meta_158557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085091597454872335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158557_aux.C0, PEqualNP.Outside.L_meta_158557_aux.fan, by decide, by decide +kernel⟩

