import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157220_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157220_aux

theorem PEqualNP.Outside.L_meta_157220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4900009854208333056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_157220_aux.C0, PEqualNP.Outside.L_meta_157220_aux.fan, by decide, by decide +kernel⟩
