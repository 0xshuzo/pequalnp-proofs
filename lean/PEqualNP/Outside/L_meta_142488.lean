import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142488_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142488_aux

theorem PEqualNP.Outside.L_meta_142488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258765475840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_142488_aux.C0, PEqualNP.Outside.L_meta_142488_aux.fan, by decide, by decide +kernel⟩
