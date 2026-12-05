import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151882_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151882_aux

theorem PEqualNP.Outside.L_meta_151882 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442239378848808704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151882_aux.C0, PEqualNP.Outside.L_meta_151882_aux.fan, by decide, by decide +kernel⟩
