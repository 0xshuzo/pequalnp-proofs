import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146457_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146457_aux

theorem PEqualNP.Outside.L_meta_146457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528785152576542207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146457_aux.C0, PEqualNP.Outside.L_meta_146457_aux.fan, by decide, by decide +kernel⟩
