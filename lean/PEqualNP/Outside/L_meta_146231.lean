import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146231_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146231_aux

theorem PEqualNP.Outside.L_meta_146231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296775008628961006 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146231_aux.C0, PEqualNP.Outside.L_meta_146231_aux.fan, by decide, by decide +kernel⟩
