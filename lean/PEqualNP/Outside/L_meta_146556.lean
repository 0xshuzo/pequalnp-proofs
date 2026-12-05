import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146556_aux

theorem PEqualNP.Outside.L_meta_146556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225179779255500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146556_aux.C0, PEqualNP.Outside.L_meta_146556_aux.fan, by decide, by decide +kernel⟩
