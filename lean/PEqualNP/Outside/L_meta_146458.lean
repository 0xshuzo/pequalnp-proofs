import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146458_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 4]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146458_aux

theorem PEqualNP.Outside.L_meta_146458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207409751252533247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146458_aux.C0, PEqualNP.Outside.L_meta_146458_aux.fan, by decide, by decide +kernel⟩
