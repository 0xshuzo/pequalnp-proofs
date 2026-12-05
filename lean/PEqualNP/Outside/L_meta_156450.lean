import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156450_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156450_aux

theorem PEqualNP.Outside.L_meta_156450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777149869883632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156450_aux.C0, PEqualNP.Outside.L_meta_156450_aux.fan, by decide, by decide +kernel⟩
