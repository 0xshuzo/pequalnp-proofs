import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166722_aux

theorem PEqualNP.Outside.L_meta_166722 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246779701620637696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166722_aux.C0, PEqualNP.Outside.L_meta_166722_aux.fan, by decide, by decide +kernel⟩
