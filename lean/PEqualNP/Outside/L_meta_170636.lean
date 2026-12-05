import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170636_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170636_aux

theorem PEqualNP.Outside.L_meta_170636 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818343834421384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170636_aux.C0, PEqualNP.Outside.L_meta_170636_aux.fan, by decide, by decide +kernel⟩
