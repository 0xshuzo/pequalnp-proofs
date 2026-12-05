import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164935_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164935_aux

theorem PEqualNP.Outside.L_meta_164935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5860679915897426261 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164935_aux.C0, PEqualNP.Outside.L_meta_164935_aux.fan, by decide, by decide +kernel⟩

