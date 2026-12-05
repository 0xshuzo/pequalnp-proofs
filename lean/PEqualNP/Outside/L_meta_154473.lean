import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154473_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154473_aux

theorem PEqualNP.Outside.L_meta_154473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4450616102342607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_154473_aux.C0, PEqualNP.Outside.L_meta_154473_aux.fan, by decide, by decide +kernel⟩
