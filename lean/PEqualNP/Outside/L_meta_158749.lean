import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158749_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158749_aux

theorem PEqualNP.Outside.L_meta_158749 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474960981775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158749_aux.C0, PEqualNP.Outside.L_meta_158749_aux.fan, by decide, by decide +kernel⟩
