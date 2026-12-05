import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169817_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169817_aux

theorem PEqualNP.Outside.L_meta_169817 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13903456696903335987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169817_aux.C0, PEqualNP.Outside.L_meta_169817_aux.fan, by decide, by decide +kernel⟩
