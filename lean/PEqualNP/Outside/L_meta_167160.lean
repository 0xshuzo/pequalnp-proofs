import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167160_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167160_aux

theorem PEqualNP.Outside.L_meta_167160 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297844629606938760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167160_aux.C0, PEqualNP.Outside.L_meta_167160_aux.fan, by decide, by decide +kernel⟩
