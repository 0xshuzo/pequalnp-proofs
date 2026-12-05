import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165719_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165719_aux

theorem PEqualNP.Outside.L_meta_165719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13513050681925173248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165719_aux.C0, PEqualNP.Outside.L_meta_165719_aux.fan, by decide, by decide +kernel⟩

