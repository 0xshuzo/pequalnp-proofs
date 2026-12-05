import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165678_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165678_aux

theorem PEqualNP.Outside.L_meta_165678 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229783084278419763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165678_aux.C0, PEqualNP.Outside.L_meta_165678_aux.fan, by decide, by decide +kernel⟩

