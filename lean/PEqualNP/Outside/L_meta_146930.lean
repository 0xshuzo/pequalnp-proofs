import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146930_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146930_aux

theorem PEqualNP.Outside.L_meta_146930 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960989433360110 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146930_aux.C0, PEqualNP.Outside.L_meta_146930_aux.fan, by decide, by decide +kernel⟩
