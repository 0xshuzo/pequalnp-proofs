import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155082_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155082_aux

theorem PEqualNP.Outside.L_meta_155082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764177543823359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_155082_aux.C0, PEqualNP.Outside.L_meta_155082_aux.fan, by decide, by decide +kernel⟩
