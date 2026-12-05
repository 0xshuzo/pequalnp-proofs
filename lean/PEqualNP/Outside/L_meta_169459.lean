import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169459_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169459_aux

theorem PEqualNP.Outside.L_meta_169459 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871610003436077056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169459_aux.C0, PEqualNP.Outside.L_meta_169459_aux.fan, by decide, by decide +kernel⟩
