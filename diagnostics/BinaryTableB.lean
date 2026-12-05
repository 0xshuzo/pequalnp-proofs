import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_236.BinaryTable
open Polynomial
open scoped BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000

theorem period (n k : ℕ) (hk : k<16) :
    (((n+16).choose k : ℕ) : ZMod 2) = (n.choose k : ℕ) := by
  induction n generalizing k with
  | zero =>
    interval_cases k <;> decide
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      change (((n+16+1).choose (k+1) : ℕ) : ZMod 2) = ((n+1).choose (k+1) : ℕ)
      rw [Nat.choose_succ_succ (n+16) k,Nat.choose_succ_succ n k]
      push_cast
      rw [ih k (by omega),ih (k+1) hk]

theorem residue (n k : ℕ) (hk : k<16) :
    (n.choose k : ZMod 2) = ((n%16).choose k : ℕ) := by
  have blocks (v m : ℕ) : ((v+16*m).choose k : ZMod 2)=(v.choose k : ℕ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,period _ _ hk,ih]
  conv_lhs => rw [←Nat.mod_add_div n 16]
  exact blocks _ _

def place (r i : Fin 3) : Fin 9 := ⟨3*r.val+i.val, by omega⟩
def nodes : Fin 9 → Nat := ![0, 1, 2, 5, 6, 8, 4, 9, 14]
def weights : Fin 9 → Nat := ![66, 38, 61, 45, 70, 50, 35, 58, 59]
def combo : Fin 9 → Nat := ![5, 520, 64, 128, 1, 1280, 4224, 8, 256]
def left : Fin 10 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]
def mid : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 2, 1, 1, 2, 2]
def right : Fin 10 → Fin 3 := ![0, 1, 2, 1, 2, 2, 1, 2, 2, 2]
def mult : Fin 10 → Nat := ![1, 3, 3, 3, 6, 3, 1, 3, 3, 1]
abbrev Jet := Fin 13

def moment (d : Fin 9 → ℕ) (r : Fin 3) (t : Fin 10) :=
  d (place r (left t))+d (place r (mid t))+d (place r (right t))
def selected (i : Fin 9) (k : Jet) : ℤ := if (combo i).testBit k.val then 1 else 0
def coeff (d : Fin 9 → ℕ) (i : Fin 9) (r : Fin 3) (t : Fin 10) : ℤ :=
  (mult t : ℤ) * ∑ k : Jet, selected i k * ((moment d r t).choose k.val : ℕ)
def delta (i : Fin 9) (r : Fin 3) (t : Fin 10) : ℤ :=
  if place r (left t)=i ∧ place r (mid t)=i ∧ place r (right t)=i then 1 else 0

theorem moment_mod (d : Fin 9 → ℕ) (hd : ∀ i,d i%16=nodes i) (r : Fin 3) (t : Fin 10) :
    moment d r t %16 = moment nodes r t %16 := by
  have a := hd (place r (left t))
  have b := hd (place r (mid t))
  have c := hd (place r (right t))
  unfold moment
  omega

def jetBits (n : Fin 16) (k : Jet) : ZMod 2 := if n.val &&& k.val = k.val then 1 else 0
theorem small (n : Fin 16) (k : Jet) : (n.val.choose k.val : ZMod 2)=jetBits n k := by
  revert n k
  decide +kernel
def rc (i : Fin 9) (r : Fin 3) (t : Fin 10) : ZMod 2 :=
  (mult t : ZMod 2) * ∑ k : Jet, (selected i k : ZMod 2) *
    jetBits ⟨moment nodes r t %16, Nat.mod_lt _ (by decide)⟩ k
theorem entryResidue (d : Fin 9 → ℕ) (hd : ∀ i,d i%16=nodes i) (i : Fin 9) (r : Fin 3) (t : Fin 10) :
    (coeff d i r t : ZMod 2)=rc i r t := by
  unfold coeff rc
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [residue _ _ (by have := k.isLt; omega),moment_mod d hd]
  exact small ⟨moment nodes r t % 16,Nat.mod_lt _ (by decide)⟩ k
theorem fixed : ∀ i r t, moment weights r t < 3*weights i ∨
    rc i r t = (delta i r t : ZMod 2) := by decide +kernel
theorem physicalEntries (d : Fin 9 → ℕ) (hd : ∀ i,d i%16=nodes i) (i : Fin 9) (r : Fin 3) (t : Fin 10) :
    moment weights r t < 3*weights i ∨ ((coeff d i r t-delta i r t : ℤ) : ZMod 2)=0 := by
  rcases fixed i r t with cheap|even
  · exact Or.inl cheap
  · right
    rw [Int.cast_sub,entryResidue d hd,even,sub_self]
end PEqualNP.Outside.L_gct_236.BinaryTable
