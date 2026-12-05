import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157808_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157808_aux

theorem PEqualNP.Outside.L_meta_157808 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38281180948201608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157808_aux.C0, PEqualNP.Outside.L_meta_157808_aux.fan, by decide, by decide +kernel⟩
