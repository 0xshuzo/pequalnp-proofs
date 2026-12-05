import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150722_aux

theorem PEqualNP.Outside.L_meta_150722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153151201460398752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150722_aux.C0, PEqualNP.Outside.L_meta_150722_aux.fan, by decide, by decide +kernel⟩
