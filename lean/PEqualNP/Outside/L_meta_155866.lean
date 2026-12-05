import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155866_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155866_aux

theorem PEqualNP.Outside.L_meta_155866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511106974635327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_155866_aux.C0, PEqualNP.Outside.L_meta_155866_aux.fan, by decide, by decide +kernel⟩
