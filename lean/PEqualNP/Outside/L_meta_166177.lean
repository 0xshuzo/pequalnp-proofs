import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166177_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166177_aux

theorem PEqualNP.Outside.L_meta_166177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958779773578956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166177_aux.C0, PEqualNP.Outside.L_meta_166177_aux.fan, by decide, by decide +kernel⟩
