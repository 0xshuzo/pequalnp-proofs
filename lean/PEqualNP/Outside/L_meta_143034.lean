import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143034_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143034_aux

theorem PEqualNP.Outside.L_meta_143034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027807484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143034_aux.C0, PEqualNP.Outside.L_meta_143034_aux.fan, by decide, by decide +kernel⟩
