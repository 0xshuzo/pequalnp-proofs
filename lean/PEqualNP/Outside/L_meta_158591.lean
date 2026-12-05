import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158591_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158591_aux

theorem PEqualNP.Outside.L_meta_158591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297642830568502271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158591_aux.C0, PEqualNP.Outside.L_meta_158591_aux.fan, by decide, by decide +kernel⟩
