import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148292_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148292_aux

theorem PEqualNP.Outside.L_meta_148292 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14482108531202509050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148292_aux.C0, PEqualNP.Outside.L_meta_148292_aux.fan, by decide, by decide +kernel⟩
