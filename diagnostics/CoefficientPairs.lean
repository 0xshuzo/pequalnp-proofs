import PEqualNP.Defs

namespace MiddleBand.CoefficientPairs

-- A rank-a observation is joined by d additional coordinates on the rank-(a+d) side.
-- B is the common background weight and E is the sum of those d positive weights.
structure Prices where
  z : Nat
  anchor : Nat
  B : Nat
  E : Nat
  selector : Nat → Nat
  level : Nat → Bool → Nat

def positive (v : Prices) (i : Nat) (b : Bool) :=
  v.B + v.selector i + v.level i b + (if i=0 then v.anchor else v.z)

def negative (v : Prices) (i : Nat) :=
  v.B + v.selector i + v.E +
    (match i with | 0 => v.z+v.anchor | j+1 => v.level j false+v.level j true)

def agrees (v : Prices) (k t : Nat) : Prop :=
  ∀ i, i≤k → (∀ b, t≤positive v i b) ∧ negative v i<t

def u (d : Nat) : Nat → Nat
  | 0 => d+2
  | i+1 => 2*u d i+d

theorem u_closed (d i : Nat) : u d i+d=2^(i+1)*(d+1) := by
  induction i with
  | zero => simp [u];omega
  | succ i ih =>
    rw [u, pow_succ _ (i+1)]
    nlinarith [ih]

theorem u_mono (d : Nat) : Monotone (u d) := by
  apply monotone_nat_of_le_succ
  intro i;rw [u];omega

theorem floor (k d t : Nat) (v : Prices) (hn : 1≤v.z) (he : d≤v.E)
    (ok : agrees v k t) : ∀ i≤k, ∀ b, v.z + u d i ≤ v.level i b + 1 := by
  intro i
  induction i with
  | zero =>
    intro hi b
    obtain ⟨hp,hq⟩ := ok 0 hi
    have hb := hp b
    simp [positive,negative,u] at hb hq ⊢
    omega
  | succ i ih =>
    intro hi b
    obtain ⟨hp,hq⟩ := ok (i+1) hi
    have hb := hp b
    have l := ih (by omega) false
    have r := ih (by omega) true
    simp [positive,negative,u] at hb hq ⊢
    omega

def attaining (d k bkg : Nat) : Prices where
  z := 1
  anchor := 1
  B := bkg
  E := d
  selector i := u d k+1-u d i
  level i _ := u d i

theorem sharp (k d bkg : Nat) :
    agrees (attaining d k bkg) k (bkg+u d k+2) ∧
    (∀ i≤k, 1≤(attaining d k bkg).selector i ∧ (attaining d k bkg).selector i≤u d k) ∧
    (∀ v t, 1≤v.z → d≤v.E → agrees v k t → ∀ b, u d k≤v.level k b) := by
  constructor
  · intro i hi
    have hm := u_mono d hi
    cases i with
    | zero =>
      simp [attaining,positive,negative,u] at hm ⊢
      omega
    | succ i =>
      simp only [u] at hm
      simp [attaining,positive,negative,u]
      omega
  constructor
  · intro i hi
    have hm := u_mono d hi
    have hl := u_mono d (Nat.zero_le i)
    simp [attaining,u] at hl ⊢
    omega
  · intro v t hz he ok b
    have h := floor k d t v hz he ok k (by omega) b
    omega

end MiddleBand.CoefficientPairs
