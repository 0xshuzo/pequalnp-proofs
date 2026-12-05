import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154817_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154817_aux

theorem PEqualNP.Outside.L_meta_154817 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14702790479272660490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154817_aux.C0, PEqualNP.Outside.L_meta_154817_aux.fan, by decide, by decide +kernel⟩
