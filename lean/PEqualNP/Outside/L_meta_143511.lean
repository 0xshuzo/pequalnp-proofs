import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143511_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143511_aux

theorem PEqualNP.Outside.L_meta_143511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844437815033856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143511_aux.C0, PEqualNP.Outside.L_meta_143511_aux.fan, by decide, by decide +kernel⟩
