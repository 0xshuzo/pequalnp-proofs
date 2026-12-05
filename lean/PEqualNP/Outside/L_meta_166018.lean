import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166018_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166018_aux

theorem PEqualNP.Outside.L_meta_166018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1009068000533343744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_166018_aux.C0, PEqualNP.Outside.L_meta_166018_aux.fan, by decide, by decide +kernel⟩
