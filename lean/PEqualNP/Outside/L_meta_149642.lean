import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149642_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149642_aux

theorem PEqualNP.Outside.L_meta_149642 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639618511053055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149642_aux.C0, PEqualNP.Outside.L_meta_149642_aux.fan, by decide, by decide +kernel⟩
