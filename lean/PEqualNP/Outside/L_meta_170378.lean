import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170378_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170378_aux

theorem PEqualNP.Outside.L_meta_170378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8319119874441871360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170378_aux.C0, PEqualNP.Outside.L_meta_170378_aux.fan, by decide, by decide +kernel⟩
