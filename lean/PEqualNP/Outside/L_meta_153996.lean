import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153996_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153996_aux

theorem PEqualNP.Outside.L_meta_153996 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1432289280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153996_aux.C0, PEqualNP.Outside.L_meta_153996_aux.fan, by decide, by decide +kernel⟩
