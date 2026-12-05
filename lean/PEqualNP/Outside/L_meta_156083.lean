import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156083_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156083_aux

theorem PEqualNP.Outside.L_meta_156083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574440899771411628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156083_aux.C0, PEqualNP.Outside.L_meta_156083_aux.fan, by decide, by decide +kernel⟩
