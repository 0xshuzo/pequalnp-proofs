import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146522_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146522_aux

theorem PEqualNP.Outside.L_meta_146522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069420154999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146522_aux.C0, PEqualNP.Outside.L_meta_146522_aux.fan, by decide, by decide +kernel⟩
