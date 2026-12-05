import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141464
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩

set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool,
    wit.eval (List.ofFn x) = (17347865768670326976 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem main :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17347865768670326976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_eval⟩

end PEqualNP.Outside.L_meta_141464

theorem PEqualNP.Outside.L_meta_141464 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17347865768670326976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  PEqualNP.Outside.L_meta_141464.main
