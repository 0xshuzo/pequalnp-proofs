import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166813_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166813_aux

theorem PEqualNP.Outside.L_meta_166813 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13511894957817855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166813_aux.C0, PEqualNP.Outside.L_meta_166813_aux.fan, by decide, by decide +kernel⟩
