import PEqualNP.Defs
namespace Grant1796049904.Cut

def flip (m : Nat) := 15 ^^^ m
def variants (m : Nat) : List Nat := [m, flip m]
def gates (a b : Nat) : List Nat :=
  ((variants a).flatMap fun i => (variants b).flatMap fun j => variants (i &&& j))
def table (rare : Fin 4) : List Nat :=
  [0,15,3,5,1 <<< rare.val,flip (1 <<< rare.val)]
def noParity (rare : Fin 4) : Prop :=
  ∀ a ∈ table rare, ∀ b ∈ table rare, ∀ m ∈ gates a b, m ≠ 6 ∧ m ≠ 9

theorem two_deep (rare : Fin 4) : noParity rare := by
  unfold noParity
  fin_cases rare <;> decide +kernel

def code (a b r : Nat) := (a.testBit r,b.testBit r)
def injects (a b : Fin 16) := ∀ i j : Fin 4, code a.val b.val i.val=code a.val b.val j.val → i=j
def raw_or_parity (a : Fin 16) : Prop := a.val∈[3,5,6,9,10,12]
instance (a b : Fin 16) : Decidable (injects a b) := by unfold injects; infer_instance
instance (a : Fin 16) : Decidable (raw_or_parity a) := by unfold raw_or_parity; infer_instance

theorem two_bits : ∀ a b : Fin 16, injects a b → raw_or_parity a ∧ raw_or_parity b := by
  decide +kernel

theorem force_three (x y : Bool) :
    ([(true,true),(true,false),(false,true),(false,false)].filter
      (fun (t : Bool × Bool) => t.1 == x || t.2 == y)).length = 3 := by
  cases x <;> cases y <;> decide

end Grant1796049904.Cut
