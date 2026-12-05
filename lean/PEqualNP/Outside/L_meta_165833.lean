import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165833_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165833_aux

theorem PEqualNP.Outside.L_meta_165833 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014585430653009920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165833_aux.C0, PEqualNP.Outside.L_meta_165833_aux.fan, by decide, by decide +kernel⟩
