import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150965_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150965_aux

theorem PEqualNP.Outside.L_meta_150965 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757324612111698956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_150965_aux.C0, PEqualNP.Outside.L_meta_150965_aux.fan, by decide, by decide +kernel⟩
