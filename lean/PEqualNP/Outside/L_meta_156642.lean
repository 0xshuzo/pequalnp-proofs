import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156642_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156642_aux

theorem PEqualNP.Outside.L_meta_156642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073642111984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156642_aux.C0, PEqualNP.Outside.L_meta_156642_aux.fan, by decide, by decide +kernel⟩
