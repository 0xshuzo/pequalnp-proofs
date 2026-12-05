import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157056_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157056_aux

theorem PEqualNP.Outside.L_meta_157056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900366184672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157056_aux.C0, PEqualNP.Outside.L_meta_157056_aux.fan, by decide, by decide +kernel⟩
