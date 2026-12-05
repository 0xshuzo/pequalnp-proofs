import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165983_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165983_aux

theorem PEqualNP.Outside.L_meta_165983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916202341316165632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165983_aux.C0, PEqualNP.Outside.L_meta_165983_aux.fan, by decide, by decide +kernel⟩

