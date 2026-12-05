import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170406_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170406_aux

theorem PEqualNP.Outside.L_meta_170406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608349213314646016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170406_aux.C0, PEqualNP.Outside.L_meta_170406_aux.fan, by decide, by decide +kernel⟩
