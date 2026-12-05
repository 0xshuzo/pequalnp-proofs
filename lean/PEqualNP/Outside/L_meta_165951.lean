import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165951_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165951_aux

theorem PEqualNP.Outside.L_meta_165951 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369817934823658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165951_aux.C0, PEqualNP.Outside.L_meta_165951_aux.fan, by decide, by decide +kernel⟩
