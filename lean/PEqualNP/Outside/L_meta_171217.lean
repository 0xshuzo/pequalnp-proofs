import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171217_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171217_aux

theorem PEqualNP.Outside.L_meta_171217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678305661831935044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171217_aux.C0, PEqualNP.Outside.L_meta_171217_aux.fan, by decide, by decide +kernel⟩
