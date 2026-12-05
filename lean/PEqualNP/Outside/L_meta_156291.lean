import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156291_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156291_aux

theorem PEqualNP.Outside.L_meta_156291 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374961400528243210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156291_aux.C0, PEqualNP.Outside.L_meta_156291_aux.fan, by decide, by decide +kernel⟩
