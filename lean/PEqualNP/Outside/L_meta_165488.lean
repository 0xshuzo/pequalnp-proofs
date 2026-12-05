import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165488_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165488_aux

theorem PEqualNP.Outside.L_meta_165488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72344588047613952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165488_aux.C0, PEqualNP.Outside.L_meta_165488_aux.fan, by decide, by decide +kernel⟩
