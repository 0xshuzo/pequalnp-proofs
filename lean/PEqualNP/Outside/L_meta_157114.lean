import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157114_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157114_aux

theorem PEqualNP.Outside.L_meta_157114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341374973572870312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157114_aux.C0, PEqualNP.Outside.L_meta_157114_aux.fan, by decide, by decide +kernel⟩
