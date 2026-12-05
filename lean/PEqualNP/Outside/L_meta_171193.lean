import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171193_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171193_aux

theorem PEqualNP.Outside.L_meta_171193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450601582852862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171193_aux.C0, PEqualNP.Outside.L_meta_171193_aux.fan, by decide, by decide +kernel⟩
