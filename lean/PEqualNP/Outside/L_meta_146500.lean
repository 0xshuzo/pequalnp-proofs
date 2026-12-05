import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146500_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146500_aux

theorem PEqualNP.Outside.L_meta_146500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8589489510833979187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146500_aux.C0, PEqualNP.Outside.L_meta_146500_aux.fan, by decide, by decide +kernel⟩
