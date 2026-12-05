import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146948_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146948_aux

theorem PEqualNP.Outside.L_meta_146948 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577816462325773040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146948_aux.C0, PEqualNP.Outside.L_meta_146948_aux.fan, by decide, by decide +kernel⟩
