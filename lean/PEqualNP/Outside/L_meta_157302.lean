import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157302_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157302_aux

theorem PEqualNP.Outside.L_meta_157302 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3680341477509239571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157302_aux.C0, PEqualNP.Outside.L_meta_157302_aux.fan, by decide, by decide +kernel⟩
