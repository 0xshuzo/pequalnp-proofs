import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149438_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149438_aux

theorem PEqualNP.Outside.L_meta_149438 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444773718807478266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149438_aux.C0, PEqualNP.Outside.L_meta_149438_aux.fan, by decide, by decide +kernel⟩
