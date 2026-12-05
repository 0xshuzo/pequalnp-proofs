import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166315_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166315_aux

theorem PEqualNP.Outside.L_meta_166315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5714803010855440143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_166315_aux.C0, PEqualNP.Outside.L_meta_166315_aux.fan, by decide, by decide +kernel⟩
