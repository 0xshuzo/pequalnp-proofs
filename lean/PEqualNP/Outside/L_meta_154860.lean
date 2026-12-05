import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154860_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154860_aux

theorem PEqualNP.Outside.L_meta_154860 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2315037855589597184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154860_aux.C0, PEqualNP.Outside.L_meta_154860_aux.fan, by decide, by decide +kernel⟩
