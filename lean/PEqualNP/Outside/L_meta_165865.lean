import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165865_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165865_aux

theorem PEqualNP.Outside.L_meta_165865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987926783330865103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165865_aux.C0, PEqualNP.Outside.L_meta_165865_aux.fan, by decide, by decide +kernel⟩
