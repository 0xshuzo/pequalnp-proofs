import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157022_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157022_aux

theorem PEqualNP.Outside.L_meta_157022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686702993145907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157022_aux.C0, PEqualNP.Outside.L_meta_157022_aux.fan, by decide, by decide +kernel⟩
