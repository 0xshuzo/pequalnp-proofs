import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167726_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167726_aux

theorem PEqualNP.Outside.L_meta_167726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654203997780705280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167726_aux.C0, PEqualNP.Outside.L_meta_167726_aux.fan, by decide, by decide +kernel⟩
