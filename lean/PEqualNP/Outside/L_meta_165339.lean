import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165339_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165339_aux

theorem PEqualNP.Outside.L_meta_165339 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408313357166706688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165339_aux.C0, PEqualNP.Outside.L_meta_165339_aux.fan, by decide, by decide +kernel⟩
