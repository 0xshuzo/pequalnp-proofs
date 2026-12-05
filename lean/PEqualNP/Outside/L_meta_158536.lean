import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158536_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158536_aux

theorem PEqualNP.Outside.L_meta_158536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639210472448000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158536_aux.C0, PEqualNP.Outside.L_meta_158536_aux.fan, by decide, by decide +kernel⟩

