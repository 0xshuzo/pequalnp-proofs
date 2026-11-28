import PEqualNP.Defs
namespace CloneSheets
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 10000
set_option maxHeartbeats 700000
abbrev V := Fin 10
def target (x : V → Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
def sim (p : Fin 32) (y : Fin 64) : Bool :=
  let g0 := y.val.testBit 5 || p.val.testBit 0
  let g1 := y.val.testBit 2 || p.val.testBit 1
  let g2 := y.val.testBit 3 || y.val.testBit 4
  let g3 := p.val.testBit 2 || p.val.testBit 3
  let g4 := y.val.testBit 4 || g3
  let g5 := y.val.testBit 3 || g3
  let g6 := y.val.testBit 0 && g5
  let g7 := y.val.testBit 1 && g4
  let g8 := y.val.testBit 2 && y.val.testBit 5
  let g9 := g2 && g0
  let g10 := p.val.testBit 4 && g1
  let g11 := g6 || g7
  let g12 := g11 || g8
  let g13 := g12 || g9
  let g14 := g13 || g10
  g14

abbrev X := Fin 1024
abbrev K := Fin 8
abbrev I := Fin 4
def other (p : Fin 32) : Nat := p.val &&& 29
def raw (x : X) (i : V) := x.val.testBit i.val
def lo0 (i : K) : X := ([5, 193, 769, 1, 261, 5, 9, 137] : List X).getD i.val 0
def hi0 (i : K) : X := ([7, 197, 777, 33, 325, 133, 265, 649] : List X).getD i.val 0
def outside0 (x : X) : Fin 64 := ⟨((if x.val.testBit 2 then 1 else 0) + (if x.val.testBit 6 then 2 else 0) + (if x.val.testBit 0 then 4 else 0) + (if x.val.testBit 3 then 8 else 0) + (if x.val.testBit 9 then 16 else 0) + (if x.val.testBit 4 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
def forced0 (i : K) (p q : Fin 32) : Prop :=
    other p = other q → sim p (outside0 (lo0 i)) = target (raw (lo0 i)) →
    sim q (outside0 (hi0 i)) ≠ target (raw (hi0 i))
instance (i : K) (p q : Fin 32) : Decidable (forced0 i p q) := by unfold forced0; infer_instance
theorem cert0 : ∀ i p q, forced0 i p q := by decide +kernel
theorem apart0 : ∀ i j : K, ∀ v : V, raw (lo0 i) v ≠ raw (hi0 i) v →
    raw (lo0 j) v ≠ raw (hi0 j) v → i=j := by decide +kernel
def lo1 (i : K) : X := ([16, 20, 274, 16, 144, 146, 112, 52] : List X).getD i.val 0
def hi1 (i : K) : X := ([17, 22, 278, 24, 176, 210, 240, 308] : List X).getD i.val 0
def outside1 (x : X) : Fin 64 := ⟨((if x.val.testBit 2 then 1 else 0) + (if x.val.testBit 8 then 2 else 0) + (if x.val.testBit 4 then 4 else 0) + (if x.val.testBit 7 then 8 else 0) + (if x.val.testBit 6 then 16 else 0) + (if x.val.testBit 9 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
def forced1 (i : K) (p q : Fin 32) : Prop :=
    other p = other q → sim p (outside1 (lo1 i)) = target (raw (lo1 i)) →
    sim q (outside1 (hi1 i)) ≠ target (raw (hi1 i))
instance (i : K) (p q : Fin 32) : Decidable (forced1 i p q) := by unfold forced1; infer_instance
theorem cert1 : ∀ i p q, forced1 i p q := by decide +kernel
theorem apart1 : ∀ i j : K, ∀ v : V, raw (lo1 i) v ≠ raw (hi1 i) v →
    raw (lo1 j) v ≠ raw (hi1 j) v → i=j := by decide +kernel
def lo2 (i : K) : X := ([80, 64, 72, 100, 193, 73, 84, 64] : List X).getD i.val 0
def hi2 (i : K) : X := ([81, 66, 76, 108, 209, 105, 212, 320] : List X).getD i.val 0
def outside2 (x : X) : Fin 64 := ⟨((if x.val.testBit 3 then 1 else 0) + (if x.val.testBit 5 then 2 else 0) + (if x.val.testBit 6 then 4 else 0) + (if x.val.testBit 4 then 8 else 0) + (if x.val.testBit 7 then 16 else 0) + (if x.val.testBit 9 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
def forced2 (i : K) (p q : Fin 32) : Prop :=
    other p = other q → sim p (outside2 (lo2 i)) = target (raw (lo2 i)) →
    sim q (outside2 (hi2 i)) ≠ target (raw (hi2 i))
instance (i : K) (p q : Fin 32) : Decidable (forced2 i p q) := by unfold forced2; infer_instance
theorem cert2 : ∀ i p q, forced2 i p q := by decide +kernel
theorem apart2 : ∀ i j : K, ∀ v : V, raw (lo2 i) v ≠ raw (hi2 i) v →
    raw (lo2 j) v ≠ raw (hi2 j) v → i=j := by decide +kernel
def lo3 (i : K) : X := ([18, 2, 146, 3, 3, 42, 546, 274] : List X).getD i.val 0
def hi3 (i : K) : X := ([19, 6, 154, 19, 35, 170, 802, 786] : List X).getD i.val 0
def outside3 (x : X) : Fin 64 := ⟨((if x.val.testBit 3 then 1 else 0) + (if x.val.testBit 7 then 2 else 0) + (if x.val.testBit 1 then 4 else 0) + (if x.val.testBit 8 then 8 else 0) + (if x.val.testBit 9 then 16 else 0) + (if x.val.testBit 6 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
def forced3 (i : K) (p q : Fin 32) : Prop :=
    other p = other q → sim p (outside3 (lo3 i)) = target (raw (lo3 i)) →
    sim q (outside3 (hi3 i)) ≠ target (raw (hi3 i))
instance (i : K) (p q : Fin 32) : Decidable (forced3 i p q) := by unfold forced3; infer_instance
theorem cert3 : ∀ i p q, forced3 i p q := by decide +kernel
theorem apart3 : ∀ i j : K, ∀ v : V, raw (lo3 i) v ≠ raw (hi3 i) v →
    raw (lo3 j) v ≠ raw (hi3 j) v → i=j := by decide +kernel
def role (p : Fin 32) (i : I) : Bool :=
  p.val.testBit (([0,2,3,4] : List Nat).getD i.val 0)
theorem otherEq : ∀ p q, (∀ t, role p t = role q t) → other p=other q := by decide +kernel
end CloneSheets
