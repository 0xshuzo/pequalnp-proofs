import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148181_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148181_aux

theorem PEqualNP.Outside.L_meta_148181 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445618156622512122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148181_aux.C0, PEqualNP.Outside.L_meta_148181_aux.fan, by decide, by decide +kernel⟩
