import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155610_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155610_aux

theorem PEqualNP.Outside.L_meta_155610 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262705969670826 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155610_aux.C0, PEqualNP.Outside.L_meta_155610_aux.fan, by decide, by decide +kernel⟩
