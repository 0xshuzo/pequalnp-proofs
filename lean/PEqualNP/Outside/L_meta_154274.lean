import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154274_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154274_aux

theorem PEqualNP.Outside.L_meta_154274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343565111261 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154274_aux.C0, PEqualNP.Outside.L_meta_154274_aux.fan, by decide, by decide +kernel⟩
