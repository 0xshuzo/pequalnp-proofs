import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167120_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167120_aux

theorem PEqualNP.Outside.L_meta_167120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069419847760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167120_aux.C0, PEqualNP.Outside.L_meta_167120_aux.fan, by decide, by decide +kernel⟩
