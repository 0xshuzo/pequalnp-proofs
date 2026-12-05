import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157120_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157120_aux

theorem PEqualNP.Outside.L_meta_157120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148838528581435392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157120_aux.C0, PEqualNP.Outside.L_meta_157120_aux.fan, by decide, by decide +kernel⟩
