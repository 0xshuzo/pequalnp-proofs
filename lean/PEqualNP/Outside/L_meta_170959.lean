import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170959_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170959_aux

theorem PEqualNP.Outside.L_meta_170959 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080968364173557760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170959_aux.C0, PEqualNP.Outside.L_meta_170959_aux.fan, by decide, by decide +kernel⟩

