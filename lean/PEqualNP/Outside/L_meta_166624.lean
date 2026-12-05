import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166624_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166624_aux

theorem PEqualNP.Outside.L_meta_166624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316338012905292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_166624_aux.C0, PEqualNP.Outside.L_meta_166624_aux.fan, by decide, by decide +kernel⟩
