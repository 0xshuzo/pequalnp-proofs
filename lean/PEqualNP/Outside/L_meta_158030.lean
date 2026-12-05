import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158030_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158030_aux

theorem PEqualNP.Outside.L_meta_158030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520605549315 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158030_aux.C0, PEqualNP.Outside.L_meta_158030_aux.fan, by decide, by decide +kernel⟩
