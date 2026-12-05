import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158286_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158286_aux

theorem PEqualNP.Outside.L_meta_158286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11673330236862234624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158286_aux.C0, PEqualNP.Outside.L_meta_158286_aux.fan, by decide, by decide +kernel⟩
