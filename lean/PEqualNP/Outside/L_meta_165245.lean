import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165245_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165245_aux

theorem PEqualNP.Outside.L_meta_165245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443647784540504048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_165245_aux.C0, PEqualNP.Outside.L_meta_165245_aux.fan, by decide, by decide +kernel⟩

