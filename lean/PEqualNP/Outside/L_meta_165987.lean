import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165987_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165987_aux

theorem PEqualNP.Outside.L_meta_165987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776183499096076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165987_aux.C0, PEqualNP.Outside.L_meta_165987_aux.fan, by decide, by decide +kernel⟩

