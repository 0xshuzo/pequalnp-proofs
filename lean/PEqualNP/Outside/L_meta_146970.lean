import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146970_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [9, 13]⟩], 14⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146970_aux

theorem PEqualNP.Outside.L_meta_146970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481139056880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨PEqualNP.Outside.L_meta_146970_aux.C0, PEqualNP.Outside.L_meta_146970_aux.fan, by decide, by decide +kernel⟩
