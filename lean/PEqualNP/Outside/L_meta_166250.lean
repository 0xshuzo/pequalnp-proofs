import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166250_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 0]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166250_aux

theorem PEqualNP.Outside.L_meta_166250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675339253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166250_aux.C0, PEqualNP.Outside.L_meta_166250_aux.fan, by decide, by decide +kernel⟩
