import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154855_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154855_aux

theorem PEqualNP.Outside.L_meta_154855 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12177637361236027560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154855_aux.C0, PEqualNP.Outside.L_meta_154855_aux.fan, by decide, by decide +kernel⟩
