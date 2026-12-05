import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146911_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [13, 11]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146911_aux

theorem PEqualNP.Outside.L_meta_146911 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086454577788160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_146911_aux.C0, PEqualNP.Outside.L_meta_146911_aux.fan, by decide, by decide +kernel⟩
