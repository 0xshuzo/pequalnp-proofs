import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165651_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165651_aux

theorem PEqualNP.Outside.L_meta_165651 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239353233486599543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165651_aux.C0, PEqualNP.Outside.L_meta_165651_aux.fan, by decide, by decide +kernel⟩

