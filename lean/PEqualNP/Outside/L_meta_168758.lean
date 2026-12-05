import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168758_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168758_aux

theorem PEqualNP.Outside.L_meta_168758 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (268373760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_168758_aux.C0, PEqualNP.Outside.L_meta_168758_aux.fan, by decide, by decide +kernel⟩
