import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146923_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146923_aux

theorem PEqualNP.Outside.L_meta_146923 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787125522517458944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146923_aux.C0, PEqualNP.Outside.L_meta_146923_aux.fan, by decide, by decide +kernel⟩
