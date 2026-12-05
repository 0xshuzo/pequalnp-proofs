import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170811_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170811_aux

theorem PEqualNP.Outside.L_meta_170811 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17317747946418012160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170811_aux.C0, PEqualNP.Outside.L_meta_170811_aux.fan, by decide, by decide +kernel⟩
