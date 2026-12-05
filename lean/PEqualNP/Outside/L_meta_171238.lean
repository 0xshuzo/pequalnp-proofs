import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171238_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171238_aux

theorem PEqualNP.Outside.L_meta_171238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3743406080595804159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171238_aux.C0, PEqualNP.Outside.L_meta_171238_aux.fan, by decide, by decide +kernel⟩
