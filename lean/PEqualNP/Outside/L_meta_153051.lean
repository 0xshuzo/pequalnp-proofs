import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153051_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153051_aux

theorem PEqualNP.Outside.L_meta_153051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844424930131968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_153051_aux.C0, PEqualNP.Outside.L_meta_153051_aux.fan, by decide, by decide +kernel⟩
