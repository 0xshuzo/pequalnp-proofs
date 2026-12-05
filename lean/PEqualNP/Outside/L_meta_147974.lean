import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147974_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147974_aux

theorem PEqualNP.Outside.L_meta_147974 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382472999458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147974_aux.C0, PEqualNP.Outside.L_meta_147974_aux.fan, by decide, by decide +kernel⟩
