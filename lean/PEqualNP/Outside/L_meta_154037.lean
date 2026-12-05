import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154037_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154037_aux

theorem PEqualNP.Outside.L_meta_154037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578448964979733042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154037_aux.C0, PEqualNP.Outside.L_meta_154037_aux.fan, by decide, by decide +kernel⟩
