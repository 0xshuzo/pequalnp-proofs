import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171211_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171211_aux

theorem PEqualNP.Outside.L_meta_171211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18077713753337557216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171211_aux.C0, PEqualNP.Outside.L_meta_171211_aux.fan, by decide, by decide +kernel⟩
