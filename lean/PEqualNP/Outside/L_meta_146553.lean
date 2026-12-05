import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146553_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146553_aux

theorem PEqualNP.Outside.L_meta_146553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17188138099558353032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146553_aux.C0, PEqualNP.Outside.L_meta_146553_aux.fan, by decide, by decide +kernel⟩
