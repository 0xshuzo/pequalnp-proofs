import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145538_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145538_aux

theorem PEqualNP.Outside.L_meta_145538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374932774554492928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145538_aux.C0, PEqualNP.Outside.L_meta_145538_aux.fan, by decide, by decide +kernel⟩
