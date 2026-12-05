import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146839_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146839_aux

theorem PEqualNP.Outside.L_meta_146839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11595820080019860716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146839_aux.C0, PEqualNP.Outside.L_meta_146839_aux.fan, by decide, by decide +kernel⟩
