import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158581_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158581_aux

theorem PEqualNP.Outside.L_meta_158581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958924944587690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158581_aux.C0, PEqualNP.Outside.L_meta_158581_aux.fan, by decide, by decide +kernel⟩
