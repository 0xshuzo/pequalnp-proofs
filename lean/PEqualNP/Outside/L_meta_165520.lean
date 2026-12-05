import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165520_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165520_aux

theorem PEqualNP.Outside.L_meta_165520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472556787679363071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165520_aux.C0, PEqualNP.Outside.L_meta_165520_aux.fan, by decide, by decide +kernel⟩
