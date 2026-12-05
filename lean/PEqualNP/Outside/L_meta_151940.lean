import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151940_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151940_aux

theorem PEqualNP.Outside.L_meta_151940 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957412935073826816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151940_aux.C0, PEqualNP.Outside.L_meta_151940_aux.fan, by decide, by decide +kernel⟩
