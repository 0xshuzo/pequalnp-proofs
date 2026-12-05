import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156987_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156987_aux

theorem PEqualNP.Outside.L_meta_156987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743184651321088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156987_aux.C0, PEqualNP.Outside.L_meta_156987_aux.fan, by decide, by decide +kernel⟩
