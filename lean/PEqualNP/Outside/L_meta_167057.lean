import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167057_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [2, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167057_aux

theorem PEqualNP.Outside.L_meta_167057 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364458472912646906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167057_aux.C0, PEqualNP.Outside.L_meta_167057_aux.fan, by decide, by decide +kernel⟩
