import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149570_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149570_aux

theorem PEqualNP.Outside.L_meta_149570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360287970189639680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149570_aux.C0, PEqualNP.Outside.L_meta_149570_aux.fan, by decide, by decide +kernel⟩
