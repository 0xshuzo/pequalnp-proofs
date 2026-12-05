import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158977_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158977_aux

theorem PEqualNP.Outside.L_meta_158977 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2290647168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158977_aux.C0, PEqualNP.Outside.L_meta_158977_aux.fan, by decide, by decide +kernel⟩

