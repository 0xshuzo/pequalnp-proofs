import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146947_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146947_aux

theorem PEqualNP.Outside.L_meta_146947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297834967362178879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146947_aux.C0, PEqualNP.Outside.L_meta_146947_aux.fan, by decide, by decide +kernel⟩
