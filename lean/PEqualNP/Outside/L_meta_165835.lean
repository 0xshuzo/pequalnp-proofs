import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165835_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165835_aux

theorem PEqualNP.Outside.L_meta_165835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506321822772232706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165835_aux.C0, PEqualNP.Outside.L_meta_165835_aux.fan, by decide, by decide +kernel⟩
