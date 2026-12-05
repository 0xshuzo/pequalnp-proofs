import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170061_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170061_aux

theorem PEqualNP.Outside.L_meta_170061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17581771470277705728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170061_aux.C0, PEqualNP.Outside.L_meta_170061_aux.fan, by decide, by decide +kernel⟩
