import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167675_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167675_aux

theorem PEqualNP.Outside.L_meta_167675 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14739310491701349580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167675_aux.C0, PEqualNP.Outside.L_meta_167675_aux.fan, by decide, by decide +kernel⟩
