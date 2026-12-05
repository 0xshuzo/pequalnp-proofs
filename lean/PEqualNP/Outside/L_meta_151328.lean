import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151328_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151328_aux

theorem PEqualNP.Outside.L_meta_151328 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8502644361589127167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151328_aux.C0, PEqualNP.Outside.L_meta_151328_aux.fan, by decide, by decide +kernel⟩
