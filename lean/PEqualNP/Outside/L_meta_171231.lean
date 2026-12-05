import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171231_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171231_aux

theorem PEqualNP.Outside.L_meta_171231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17198946460929534634 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171231_aux.C0, PEqualNP.Outside.L_meta_171231_aux.fan, by decide, by decide +kernel⟩
