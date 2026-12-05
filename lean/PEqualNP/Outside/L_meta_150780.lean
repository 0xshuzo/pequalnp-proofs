import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150780_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150780_aux

theorem PEqualNP.Outside.L_meta_150780 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814741905971 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150780_aux.C0, PEqualNP.Outside.L_meta_150780_aux.fan, by decide, by decide +kernel⟩
