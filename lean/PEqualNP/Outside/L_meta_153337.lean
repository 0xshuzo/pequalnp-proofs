import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153337_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153337_aux

theorem PEqualNP.Outside.L_meta_153337 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217113204991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153337_aux.C0, PEqualNP.Outside.L_meta_153337_aux.fan, by decide, by decide +kernel⟩
