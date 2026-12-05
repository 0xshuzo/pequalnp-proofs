import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150809_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150809_aux

theorem PEqualNP.Outside.L_meta_150809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24113388082670335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150809_aux.C0, PEqualNP.Outside.L_meta_150809_aux.fan, by decide, by decide +kernel⟩
