import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166033_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166033_aux

theorem PEqualNP.Outside.L_meta_166033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670231331327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166033_aux.C0, PEqualNP.Outside.L_meta_166033_aux.fan, by decide, by decide +kernel⟩
