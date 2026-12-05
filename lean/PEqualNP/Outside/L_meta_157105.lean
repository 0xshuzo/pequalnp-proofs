import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157105_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157105_aux

theorem PEqualNP.Outside.L_meta_157105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906360549120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157105_aux.C0, PEqualNP.Outside.L_meta_157105_aux.fan, by decide, by decide +kernel⟩
