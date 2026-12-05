import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156120_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156120_aux

theorem PEqualNP.Outside.L_meta_156120 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081443362038484738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156120_aux.C0, PEqualNP.Outside.L_meta_156120_aux.fan, by decide, by decide +kernel⟩
