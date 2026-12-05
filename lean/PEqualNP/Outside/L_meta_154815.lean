import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154815_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154815_aux

theorem PEqualNP.Outside.L_meta_154815 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655523437319619845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154815_aux.C0, PEqualNP.Outside.L_meta_154815_aux.fan, by decide, by decide +kernel⟩
