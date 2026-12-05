import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154742_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154742_aux

theorem PEqualNP.Outside.L_meta_154742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889322012129624064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154742_aux.C0, PEqualNP.Outside.L_meta_154742_aux.fan, by decide, by decide +kernel⟩
