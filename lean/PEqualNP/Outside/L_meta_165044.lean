import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165044_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165044_aux

theorem PEqualNP.Outside.L_meta_165044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743893320925141 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165044_aux.C0, PEqualNP.Outside.L_meta_165044_aux.fan, by decide, by decide +kernel⟩

