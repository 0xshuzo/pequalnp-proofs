import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152335_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152335_aux

theorem PEqualNP.Outside.L_meta_152335 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301969900211535872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152335_aux.C0, PEqualNP.Outside.L_meta_152335_aux.fan, by decide, by decide +kernel⟩
