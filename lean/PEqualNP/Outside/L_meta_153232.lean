import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153232_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153232_aux

theorem PEqualNP.Outside.L_meta_153232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407396527147535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153232_aux.C0, PEqualNP.Outside.L_meta_153232_aux.fan, by decide, by decide +kernel⟩
