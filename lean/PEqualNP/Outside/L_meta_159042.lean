import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159042_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159042_aux

theorem PEqualNP.Outside.L_meta_159042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433981653976420625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159042_aux.C0, PEqualNP.Outside.L_meta_159042_aux.fan, by decide, by decide +kernel⟩
