import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149020_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149020_aux

theorem PEqualNP.Outside.L_meta_149020 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785074604081152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_149020_aux.C0, PEqualNP.Outside.L_meta_149020_aux.fan, by decide, by decide +kernel⟩
