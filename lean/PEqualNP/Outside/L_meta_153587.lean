import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153587_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153587_aux

theorem PEqualNP.Outside.L_meta_153587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709516799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153587_aux.C0, PEqualNP.Outside.L_meta_153587_aux.fan, by decide, by decide +kernel⟩
