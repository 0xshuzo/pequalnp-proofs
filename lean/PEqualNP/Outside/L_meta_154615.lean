import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154615

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 5]⟩], 13⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414584383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_154615

theorem PEqualNP.Outside.L_meta_154615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414584383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  PEqualNP.Outside.L_meta_154615.main
