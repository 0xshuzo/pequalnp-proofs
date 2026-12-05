import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167730_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167730_aux

theorem PEqualNP.Outside.L_meta_167730 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119313862415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167730_aux.C0, PEqualNP.Outside.L_meta_167730_aux.fan, by decide, by decide +kernel⟩
