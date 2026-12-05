import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148968_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148968_aux

theorem PEqualNP.Outside.L_meta_148968 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791268933240968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_148968_aux.C0, PEqualNP.Outside.L_meta_148968_aux.fan, by decide, by decide +kernel⟩
