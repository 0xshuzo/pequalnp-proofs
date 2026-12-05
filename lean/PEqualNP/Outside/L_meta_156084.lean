import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156084_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 3]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156084_aux

theorem PEqualNP.Outside.L_meta_156084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857133260544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_156084_aux.C0, PEqualNP.Outside.L_meta_156084_aux.fan, by decide, by decide +kernel⟩
