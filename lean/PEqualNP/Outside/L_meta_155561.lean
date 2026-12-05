import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155561_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155561_aux

theorem PEqualNP.Outside.L_meta_155561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160125689615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155561_aux.C0, PEqualNP.Outside.L_meta_155561_aux.fan, by decide, by decide +kernel⟩
