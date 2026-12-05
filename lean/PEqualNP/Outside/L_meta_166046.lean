import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166046_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166046_aux

theorem PEqualNP.Outside.L_meta_166046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9268549460506484896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166046_aux.C0, PEqualNP.Outside.L_meta_166046_aux.fan, by decide, by decide +kernel⟩
