import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166819_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166819_aux

theorem PEqualNP.Outside.L_meta_166819 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375717834446842370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166819_aux.C0, PEqualNP.Outside.L_meta_166819_aux.fan, by decide, by decide +kernel⟩
