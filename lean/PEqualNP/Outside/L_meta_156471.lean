import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156471_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156471_aux

theorem PEqualNP.Outside.L_meta_156471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799986723067825152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156471_aux.C0, PEqualNP.Outside.L_meta_156471_aux.fan, by decide, by decide +kernel⟩
