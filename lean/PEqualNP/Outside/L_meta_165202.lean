import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165202_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165202_aux

theorem PEqualNP.Outside.L_meta_165202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555128211708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165202_aux.C0, PEqualNP.Outside.L_meta_165202_aux.fan, by decide, by decide +kernel⟩

