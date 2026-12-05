import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149049_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149049_aux

theorem PEqualNP.Outside.L_meta_149049 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441902704968003310 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_149049_aux.C0, PEqualNP.Outside.L_meta_149049_aux.fan, by decide, by decide +kernel⟩
