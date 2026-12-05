import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158197_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158197_aux

theorem PEqualNP.Outside.L_meta_158197 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818700673417215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158197_aux.C0, PEqualNP.Outside.L_meta_158197_aux.fan, by decide, by decide +kernel⟩
