import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154989_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154989_aux

theorem PEqualNP.Outside.L_meta_154989 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383552035578 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154989_aux.C0, PEqualNP.Outside.L_meta_154989_aux.fan, by decide, by decide +kernel⟩
