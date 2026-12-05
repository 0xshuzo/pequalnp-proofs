import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165427_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165427_aux

theorem PEqualNP.Outside.L_meta_165427 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151741166264999935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_165427_aux.C0, PEqualNP.Outside.L_meta_165427_aux.fan, by decide, by decide +kernel⟩
