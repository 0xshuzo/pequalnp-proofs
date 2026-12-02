import PEqualNP.Defs
namespace Control19222
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def circuit : Circuit := ⟨[⟨.or, [0, 20]⟩,
    ⟨.or, [1, 21]⟩,
    ⟨.or, [2, 22]⟩,
    ⟨.or, [3, 23]⟩,
    ⟨.or, [16, 4]⟩,
    ⟨.or, [17, 5]⟩,
    ⟨.or, [18, 6]⟩,
    ⟨.or, [19, 7]⟩,
    ⟨.or, [36, 37]⟩,
    ⟨.or, [38, 39]⟩,
    ⟨.or, [37, 41]⟩,
    ⟨.or, [36, 41]⟩,
    ⟨.or, [40, 39]⟩,
    ⟨.or, [40, 38]⟩,
    ⟨.and, [32, 42]⟩,
    ⟨.and, [33, 43]⟩,
    ⟨.and, [34, 44]⟩,
    ⟨.and, [35, 45]⟩,
    ⟨.or, [46, 47]⟩,
    ⟨.or, [48, 49]⟩,
    ⟨.or, [50, 51]⟩,
    ⟨.or, [8, 28]⟩,
    ⟨.or, [9, 29]⟩,
    ⟨.or, [10, 30]⟩,
    ⟨.or, [11, 31]⟩,
    ⟨.or, [24, 12]⟩,
    ⟨.or, [25, 13]⟩,
    ⟨.or, [26, 14]⟩,
    ⟨.or, [27, 15]⟩,
    ⟨.or, [57, 58]⟩,
    ⟨.or, [59, 60]⟩,
    ⟨.or, [58, 62]⟩,
    ⟨.or, [57, 62]⟩,
    ⟨.or, [61, 60]⟩,
    ⟨.or, [61, 59]⟩,
    ⟨.and, [53, 63]⟩,
    ⟨.and, [54, 64]⟩,
    ⟨.and, [55, 65]⟩,
    ⟨.and, [56, 66]⟩,
    ⟨.or, [67, 68]⟩,
    ⟨.or, [69, 70]⟩,
    ⟨.or, [71, 72]⟩,
    ⟨.or, [52, 73]⟩], 74⟩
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

theorem fortyThree : RepSizeAtMost (fun u v : Fin 16 => decide (u.val / 4 = v.val / 4 ∧ u.val % 4 ≠ v.val % 4)) 43 :=
  ⟨circuit,monoTwoB_sound _ (by decide +kernel),by decide,by decide +kernel⟩
end Control19222
