import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146988_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146988_aux

theorem PEqualNP.Outside.L_meta_146988 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922840961412778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146988_aux.C0, PEqualNP.Outside.L_meta_146988_aux.fan, by decide, by decide +kernel⟩
