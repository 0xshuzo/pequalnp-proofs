import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159316_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159316_aux

theorem PEqualNP.Outside.L_meta_159316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073221104354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159316_aux.C0, PEqualNP.Outside.L_meta_159316_aux.fan, by decide, by decide +kernel⟩
