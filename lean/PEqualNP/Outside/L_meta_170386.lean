import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170386_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170386_aux

theorem PEqualNP.Outside.L_meta_170386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770585891250926 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_170386_aux.C0, PEqualNP.Outside.L_meta_170386_aux.fan, by decide, by decide +kernel⟩
