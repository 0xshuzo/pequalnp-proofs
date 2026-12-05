import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165558_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165558_aux

theorem PEqualNP.Outside.L_meta_165558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524622669796868095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165558_aux.C0, PEqualNP.Outside.L_meta_165558_aux.fan, by decide, by decide +kernel⟩
