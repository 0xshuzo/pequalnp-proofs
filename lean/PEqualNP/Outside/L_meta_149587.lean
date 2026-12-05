import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149587_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149587_aux

theorem PEqualNP.Outside.L_meta_149587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10995706271387654296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149587_aux.C0, PEqualNP.Outside.L_meta_149587_aux.fan, by decide, by decide +kernel⟩
