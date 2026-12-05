import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167127_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167127_aux

theorem PEqualNP.Outside.L_meta_167127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228415959713984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167127_aux.C0, PEqualNP.Outside.L_meta_167127_aux.fan, by decide, by decide +kernel⟩
