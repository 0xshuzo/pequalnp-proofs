import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149655_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149655_aux

theorem PEqualNP.Outside.L_meta_149655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929323942445055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149655_aux.C0, PEqualNP.Outside.L_meta_149655_aux.fan, by decide, by decide +kernel⟩
