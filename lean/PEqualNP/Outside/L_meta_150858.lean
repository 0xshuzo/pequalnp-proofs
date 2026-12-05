import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150858_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150858_aux

theorem PEqualNP.Outside.L_meta_150858 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15403671665460150400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150858_aux.C0, PEqualNP.Outside.L_meta_150858_aux.fan, by decide, by decide +kernel⟩
