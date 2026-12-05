import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146939_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146939_aux

theorem PEqualNP.Outside.L_meta_146939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872351744123207679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146939_aux.C0, PEqualNP.Outside.L_meta_146939_aux.fan, by decide, by decide +kernel⟩
