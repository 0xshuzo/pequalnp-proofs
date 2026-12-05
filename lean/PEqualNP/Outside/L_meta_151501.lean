import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151501_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151501_aux

theorem PEqualNP.Outside.L_meta_151501 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3225468992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151501_aux.C0, PEqualNP.Outside.L_meta_151501_aux.fan, by decide, by decide +kernel⟩
