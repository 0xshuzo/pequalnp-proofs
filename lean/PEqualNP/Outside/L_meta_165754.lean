import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165754_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165754_aux

theorem PEqualNP.Outside.L_meta_165754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637331210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165754_aux.C0, PEqualNP.Outside.L_meta_165754_aux.fan, by decide, by decide +kernel⟩
