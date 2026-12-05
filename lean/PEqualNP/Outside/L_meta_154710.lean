import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154710_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154710_aux

theorem PEqualNP.Outside.L_meta_154710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894317296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154710_aux.C0, PEqualNP.Outside.L_meta_154710_aux.fan, by decide, by decide +kernel⟩
