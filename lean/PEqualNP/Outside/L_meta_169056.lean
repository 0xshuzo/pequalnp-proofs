import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169056_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169056_aux

theorem PEqualNP.Outside.L_meta_169056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576469548564220416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169056_aux.C0, PEqualNP.Outside.L_meta_169056_aux.fan, by decide, by decide +kernel⟩
