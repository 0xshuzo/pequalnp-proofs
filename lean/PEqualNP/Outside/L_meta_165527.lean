import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165527_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165527_aux

theorem PEqualNP.Outside.L_meta_165527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399952801039585039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165527_aux.C0, PEqualNP.Outside.L_meta_165527_aux.fan, by decide, by decide +kernel⟩
