import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9829.PairCode

/-- Truth tables on assignments 00, 01, 10, 11, least-significant bit first. -/
def sources : Finset Nat := {0, 15, 12, 10}
def outputs (S : Finset Nat) : Finset Nat :=
  (S.image (fun a => a ^^^ 15)) ∪
  S.biUnion (fun a => S.biUnion fun b => {a &&& b, a ||| b})

def banks : Nat → Finset (Finset Nat)
  | 0 => {sources}
  | k+1 => (banks k).biUnion fun S => (outputs S).image (fun a => insert a S)

inductive Run : Nat → Finset Nat → Prop
  | initial : Run 0 sources
  | gate {k S a} : Run k S → a ∈ outputs S → Run (k+1) (insert a S)

theorem covered {k S} (r : Run k S) : S ∈ banks k := by
  induction r with
  | initial => simp [banks]
  | gate tail live ih =>
    exact Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_image.mpr ⟨_,live,rfl⟩⟩

def separates (a b : Nat) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    decide (i = j) || (a.testBit i != a.testBit j) || (b.testBit i != b.testBit j)

def literal (a : Nat) : Bool := a == 3 || a == 5 || a == 10 || a == 12

def rawPrice (a b : Nat) : Nat :=
  (if a = 3 ∨ b = 3 then 1 else 0) + (if a = 5 ∨ b = 5 then 1 else 0)

def bad (S : Finset Nat) (k a : Nat) : Finset Nat :=
  S.filter fun b => separates a b = true ∧
    ¬ (literal a = true ∧ literal b = true ∧ rawPrice a b ≤ k)
def badRows (S : Finset Nat) (k : Nat) : Finset Nat :=
  S.filter fun a => (bad S k a).Nonempty
def badBanks (k : Nat) : Finset (Finset Nat) :=
  (banks k).filter fun S => (badRows S k).Nonempty

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
theorem table0 : badBanks 0 = ∅ := by decide +kernel
theorem table1 : badBanks 1 = ∅ := by decide +kernel
theorem table2 : badBanks 2 = ∅ := by decide +kernel
theorem table3 : badBanks 3 = ∅ := by decide +kernel

theorem two_ports {k S a b} (r : Run k S) (small : k ≤ 3) (ha : a ∈ S) (hb : b ∈ S)
    (faithful : separates a b = true) :
    literal a = true ∧ literal b = true ∧ rawPrice a b ≤ k := by
  have t : badBanks k = ∅ := by
    interval_cases k <;> first | exact table0 | exact table1 | exact table2 | exact table3
  by_contra h
  have bbad : b ∈ bad S k a := Finset.mem_filter.mpr ⟨hb,faithful,h⟩
  have abad : a ∈ badRows S k := Finset.mem_filter.mpr ⟨ha,⟨b,bbad⟩⟩
  have sbad : S ∈ badBanks k := Finset.mem_filter.mpr ⟨covered r,⟨a,abad⟩⟩
  rw [t] at sbad
  exact Finset.notMem_empty _ sbad

/-- Signed binary gate on two different raw literals has minority fiber of size one. -/
def biased : Finset Nat := {1,2,4,8,7,11,13,14}

theorem one_biased_port : ∀ a b : Fin 16, a.val ∈ biased → separates a.val b.val = false := by
  decide +kernel

end PEqualNP.Outside.L_meta_9829.PairCode
