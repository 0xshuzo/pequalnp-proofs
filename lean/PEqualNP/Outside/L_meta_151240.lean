import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151240_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151240_aux

theorem PEqualNP.Outside.L_meta_151240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657974065463295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151240_aux.C0, PEqualNP.Outside.L_meta_151240_aux.fan, by decide, by decide +kernel⟩
