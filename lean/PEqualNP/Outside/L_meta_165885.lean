import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165885_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165885_aux

theorem PEqualNP.Outside.L_meta_165885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229821343844873215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165885_aux.C0, PEqualNP.Outside.L_meta_165885_aux.fan, by decide, by decide +kernel⟩

