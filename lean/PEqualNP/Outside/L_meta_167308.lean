import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167308_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167308_aux

theorem PEqualNP.Outside.L_meta_167308 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477632950272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167308_aux.C0, PEqualNP.Outside.L_meta_167308_aux.fan, by decide, by decide +kernel⟩
