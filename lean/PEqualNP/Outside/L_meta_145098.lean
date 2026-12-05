import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145098_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145098_aux

theorem PEqualNP.Outside.L_meta_145098 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967645644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_145098_aux.C0, PEqualNP.Outside.L_meta_145098_aux.fan, by decide, by decide +kernel⟩
