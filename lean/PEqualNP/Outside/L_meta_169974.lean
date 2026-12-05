import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169974_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169974_aux

theorem PEqualNP.Outside.L_meta_169974 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967951779452415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169974_aux.C0, PEqualNP.Outside.L_meta_169974_aux.fan, by decide, by decide +kernel⟩
