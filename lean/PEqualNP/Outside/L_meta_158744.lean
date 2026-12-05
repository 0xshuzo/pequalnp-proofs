import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158744_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158744_aux

theorem PEqualNP.Outside.L_meta_158744 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967649962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158744_aux.C0, PEqualNP.Outside.L_meta_158744_aux.fan, by decide, by decide +kernel⟩
