import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146526_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146526_aux

theorem PEqualNP.Outside.L_meta_146526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138401525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146526_aux.C0, PEqualNP.Outside.L_meta_146526_aux.fan, by decide, by decide +kernel⟩
