import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146565_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146565_aux

theorem PEqualNP.Outside.L_meta_146565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54099489677390643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146565_aux.C0, PEqualNP.Outside.L_meta_146565_aux.fan, by decide, by decide +kernel⟩
