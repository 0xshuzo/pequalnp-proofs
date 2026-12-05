import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167128_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167128_aux

theorem PEqualNP.Outside.L_meta_167128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442146653384977067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167128_aux.C0, PEqualNP.Outside.L_meta_167128_aux.fan, by decide, by decide +kernel⟩
