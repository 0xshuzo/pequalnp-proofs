import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147440_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147440_aux

theorem PEqualNP.Outside.L_meta_147440 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349626490729456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_147440_aux.C0, PEqualNP.Outside.L_meta_147440_aux.fan, by decide, by decide +kernel⟩
