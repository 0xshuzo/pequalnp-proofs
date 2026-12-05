import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153413_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153413_aux

theorem PEqualNP.Outside.L_meta_153413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743562608377856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_153413_aux.C0, PEqualNP.Outside.L_meta_153413_aux.fan, by decide, by decide +kernel⟩
