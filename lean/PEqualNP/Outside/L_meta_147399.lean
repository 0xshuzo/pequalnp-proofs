import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147399_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147399_aux

theorem PEqualNP.Outside.L_meta_147399 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446550838835892288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147399_aux.C0, PEqualNP.Outside.L_meta_147399_aux.fan, by decide, by decide +kernel⟩
