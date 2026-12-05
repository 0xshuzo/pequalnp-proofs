import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168620_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168620_aux

theorem PEqualNP.Outside.L_meta_168620 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085099281151364622 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168620_aux.C0, PEqualNP.Outside.L_meta_168620_aux.fan, by decide, by decide +kernel⟩
