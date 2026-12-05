import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166864_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166864_aux

theorem PEqualNP.Outside.L_meta_166864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387973707268095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166864_aux.C0, PEqualNP.Outside.L_meta_166864_aux.fan, by decide, by decide +kernel⟩
