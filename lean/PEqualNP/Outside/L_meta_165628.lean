import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165628_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165628_aux

theorem PEqualNP.Outside.L_meta_165628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708762099 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165628_aux.C0, PEqualNP.Outside.L_meta_165628_aux.fan, by decide, by decide +kernel⟩
