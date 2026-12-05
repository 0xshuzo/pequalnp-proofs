import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153787_aux

theorem PEqualNP.Outside.L_meta_153787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_153787_aux.C0, PEqualNP.Outside.L_meta_153787_aux.fan, by decide, by decide +kernel⟩
