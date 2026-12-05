import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170675_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170675_aux

theorem PEqualNP.Outside.L_meta_170675 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259772947660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170675_aux.C0, PEqualNP.Outside.L_meta_170675_aux.fan, by decide, by decide +kernel⟩
