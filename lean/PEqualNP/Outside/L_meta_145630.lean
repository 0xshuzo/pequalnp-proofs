import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145630_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145630_aux

theorem PEqualNP.Outside.L_meta_145630 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967837903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145630_aux.C0, PEqualNP.Outside.L_meta_145630_aux.fan, by decide, by decide +kernel⟩
