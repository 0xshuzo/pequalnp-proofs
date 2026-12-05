import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165171_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165171_aux

theorem PEqualNP.Outside.L_meta_165171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629911524247388160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165171_aux.C0, PEqualNP.Outside.L_meta_165171_aux.fan, by decide, by decide +kernel⟩

