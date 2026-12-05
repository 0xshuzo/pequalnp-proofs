import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145261_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145261_aux

theorem PEqualNP.Outside.L_meta_145261 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364515656907818255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145261_aux.C0, PEqualNP.Outside.L_meta_145261_aux.fan, by decide, by decide +kernel⟩
