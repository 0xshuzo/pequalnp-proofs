import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146928_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146928_aux

theorem PEqualNP.Outside.L_meta_146928 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107374933966848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146928_aux.C0, PEqualNP.Outside.L_meta_146928_aux.fan, by decide, by decide +kernel⟩
