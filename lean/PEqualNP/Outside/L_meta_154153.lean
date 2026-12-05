import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154153_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154153_aux

theorem PEqualNP.Outside.L_meta_154153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367506153701290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154153_aux.C0, PEqualNP.Outside.L_meta_154153_aux.fan, by decide, by decide +kernel⟩
