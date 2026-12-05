import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149684_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149684_aux

theorem PEqualNP.Outside.L_meta_149684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (88304527626240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149684_aux.C0, PEqualNP.Outside.L_meta_149684_aux.fan, by decide, by decide +kernel⟩
