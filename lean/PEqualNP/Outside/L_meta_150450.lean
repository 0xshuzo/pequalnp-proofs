import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150450_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150450_aux

theorem PEqualNP.Outside.L_meta_150450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481367724265745 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150450_aux.C0, PEqualNP.Outside.L_meta_150450_aux.fan, by decide, by decide +kernel⟩
