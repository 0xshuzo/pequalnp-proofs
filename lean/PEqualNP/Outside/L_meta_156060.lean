import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156060_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156060_aux

theorem PEqualNP.Outside.L_meta_156060 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048728546902015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_156060_aux.C0, PEqualNP.Outside.L_meta_156060_aux.fan, by decide, by decide +kernel⟩
