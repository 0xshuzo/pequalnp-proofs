import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149192_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149192_aux

theorem PEqualNP.Outside.L_meta_149192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081989806433501183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149192_aux.C0, PEqualNP.Outside.L_meta_149192_aux.fan, by decide, by decide +kernel⟩
