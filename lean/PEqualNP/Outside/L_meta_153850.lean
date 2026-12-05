import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153850_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153850_aux

theorem PEqualNP.Outside.L_meta_153850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730815145456435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153850_aux.C0, PEqualNP.Outside.L_meta_153850_aux.fan, by decide, by decide +kernel⟩
