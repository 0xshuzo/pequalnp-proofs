import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165730_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165730_aux

theorem PEqualNP.Outside.L_meta_165730 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407379178848257 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_165730_aux.C0, PEqualNP.Outside.L_meta_165730_aux.fan, by decide, by decide +kernel⟩
