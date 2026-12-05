import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151320_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151320_aux

theorem PEqualNP.Outside.L_meta_151320 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003538856840960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151320_aux.C0, PEqualNP.Outside.L_meta_151320_aux.fan, by decide, by decide +kernel⟩
