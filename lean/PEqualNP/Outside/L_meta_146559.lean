import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146559_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146559_aux

theorem PEqualNP.Outside.L_meta_146559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743983515238336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146559_aux.C0, PEqualNP.Outside.L_meta_146559_aux.fan, by decide, by decide +kernel⟩
