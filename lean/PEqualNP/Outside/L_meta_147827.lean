import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147827_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147827_aux

theorem PEqualNP.Outside.L_meta_147827 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987159432216497356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_147827_aux.C0, PEqualNP.Outside.L_meta_147827_aux.fan, by decide, by decide +kernel⟩
