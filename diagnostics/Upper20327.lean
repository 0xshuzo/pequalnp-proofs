import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20327_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [7, 8]⟩,
  ⟨.or, [5, 11]⟩,
  ⟨.or, [2, 15]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.or, [17, 20]⟩,
  ⟨.or, [1, 17]⟩,
  ⟨.or, [0, 4]⟩,
  ⟨.or, [12, 23]⟩,
  ⟨.or, [14, 24]⟩,
  ⟨.or, [0, 9]⟩,
  ⟨.or, [16, 26]⟩,
  ⟨.or, [4, 10]⟩,
  ⟨.or, [18, 28]⟩,
  ⟨.or, [6, 13]⟩,
  ⟨.or, [1, 14]⟩,
  ⟨.or, [16, 31]⟩,
  ⟨.or, [18, 32]⟩,
  ⟨.and, [19, 21]⟩,
  ⟨.and, [22, 25]⟩,
  ⟨.and, [27, 29]⟩,
  ⟨.and, [30, 33]⟩,
  ⟨.or, [37, 36]⟩,
  ⟨.or, [38, 35]⟩,
  ⟨.or, [39, 34]⟩], 40⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_20327_aux

theorem PEqualNP.Outside.L_meta_20327 : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (11871860300395540620 : ℕ).testBit (8 * u.val + v.val)) 25 :=
  ⟨PEqualNP.Outside.L_meta_20327_aux.witness, PEqualNP.Outside.L_meta_20327_aux.monoTwoB_sound _ (by decide +kernel), by decide, by decide +kernel⟩
