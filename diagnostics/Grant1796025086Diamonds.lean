import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Diamonds

def bit (w : Fin 64) (i : Nat) := (w.val.testBit i).toNat
def pairCap (w : Fin 64) (left right : Bool) : Prop :=
  bit w 0 + bit w 3 = left.toNat ∧ bit w 2 + bit w 5 = right.toNat ∧
  bit w 0 + bit w 1 = 1 ∧ bit w 1 + bit w 2 = 1 ∧
  bit w 3 + bit w 4 = 1 ∧ bit w 4 + bit w 5 = 1
instance (w : Fin 64) (l r : Bool) : Decidable (pairCap w l r) := by unfold pairCap; infer_instance

def diamond (l r : Bool) := (Finset.univ.filter (fun w : Fin 64 => pairCap w l r)).card
def diagonal (z : Nat) (l r : Bool) : Nat := if l=r then if l then z else 1 else 0

theorem base : ∀ l r, diamond l r = diagonal 2 l r := by decide +kernel

def combine (f g : Bool → Bool → Nat) (l r : Bool) : Nat :=
    f l false * g false r + f l true * g true r

theorem tensor (x y : Nat) : combine (diagonal x) (diagonal y) = diagonal (x*y) := by
  funext l r
  cases l <;> cases r <;> simp [combine,diagonal]

def ways : Nat → Bool → Bool → Nat
  | 0 => diagonal 1
  | q+1 => combine (ways q) diamond

theorem chain (q : Nat) : ways q = diagonal (2^q) := by
  induction q with
  | zero => simp [ways]
  | succ q ih =>
    rw [ways,ih,show diamond=diagonal 2 from funext fun l => funext (base l), tensor,pow_succ]

def internalVertices : Nat → Nat
  | 0 => 0
  | q+1 => 6*q + 4
def edgeCount : Nat → Nat
  | 0 => 1
  | q+1 => 7*q + 6

theorem growth (q : Nat) : internalVertices q ≤ 6*q ∧ edgeCount q ≤ 1+7*q := by
  cases q <;> simp [internalVertices,edgeCount] <;> omega
end PEqualNP.Outside.L_meta_33669.Diamonds
