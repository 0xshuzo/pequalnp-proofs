import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151269_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151269_aux

theorem PEqualNP.Outside.L_meta_151269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17798048126024507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_151269_aux.C0, PEqualNP.Outside.L_meta_151269_aux.fan, by decide, by decide +kernel⟩
