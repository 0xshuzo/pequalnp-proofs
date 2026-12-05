import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148625_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148625_aux

theorem PEqualNP.Outside.L_meta_148625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289080546981259047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148625_aux.C0, PEqualNP.Outside.L_meta_148625_aux.fan, by decide, by decide +kernel⟩
