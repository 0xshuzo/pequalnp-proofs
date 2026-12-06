import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_26063_aux
structure Network (I V : Type) where
  size : I → Nat
  var : (i : I) → Fin (size i) → V
  neg : (i : I) → Fin (size i) → Bool

abbrev Port {I V} (B : Network I V) := (i : I) × Fin (B.size i)

def NAE {P : Type} (b : P → Bool) := ∃ p q, b p ≠ b q

def works {I V} (B : Network I V) (A : V → Bool) (i : I) :=
  NAE (fun p => xor (A (B.var i p)) (B.neg i p))

def Bad {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ¬ ∃ A, ∀ i, sat A i

def Minimal {I V : Type} (sat : (V → Bool) → I → Prop) :=
  ∀ i, ∃ A, ∀ j, j≠i → sat A j


def Flipped {I V} [DecidableEq V] (B : Network I V) (v : V) (g : I → Bool) (A : V → Bool) (i : I) : Prop :=
  NAE fun p => xor (xor (A (B.var i p)) (B.neg i p))
    (g i && decide (B.var i p=v))

def NoSplit {I V} [DecidableEq V] (B : Network I V) := ∀ v (g : I → Bool),
    (∃ i p, B.var i p=v ∧ g i=true) → (∃ i p, B.var i p=v ∧ g i=false) →
    ∃ A : V → Bool, ∀ i, Flipped B v g A i


def baseSize (i : Fin 7) := if i=0 then 2 else 3
def baseLit (i : Fin 7) (j : Nat) := (![![0,6,0],![2,7,9],![6,9,11],![0,5,8],![2,6,11],
  ![0,3,5],![4,7,11]] : Fin 7 → Fin 3 → Nat) i ⟨j%3,Nat.mod_lt _ (by decide)⟩
def seedB : Network (Fin 7) (Fin 6) where
  size := baseSize
  var i j := ⟨(baseLit i j.val/2)%6,Nat.mod_lt _ (by decide)⟩
  neg i j := baseLit i j.val%2==1

def readN {n : Nat} (k : Nat) (i : Fin n) := k.testBit i.val

theorem encodeBits (n : ℕ) (a : Fin n → Bool) :
    ∃ k : Fin (2^n),∀ i, readN k.val i=a i := by
  induction n with
  | zero => exact ⟨0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i => a i.castSucc)
    have pos : 0<2^n := Nat.two_pow_pos n
    let t := if a (Fin.last n) then 2^n+k.val else k.val
    have low : k.val<2^n := k.isLt
    have lt : t<2^(n+1) := by unfold t;rw [pow_succ];split <;> omega
    refine ⟨⟨t,lt⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change t.testBit n=a (Fin.last n)
      cases h : a (Fin.last n) <;> simp [t,h,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt low]
    · change t.testBit j.val=a j.castSucc
      cases h : a (Fin.last n) <;> simpa [t,h,Nat.testBit_two_pow_add_gt j.isLt,readN] using hk j

theorem oldShape : ∀ i,seedB.size i=2 ∨ seedB.size i=3 := by decide +kernel
theorem oldDistinct : ∀ i,Function.Injective (seedB.var i) := by
  unfold Function.Injective
  decide +kernel
theorem oldUsed : ∀ v,∃ i p,seedB.var i p=v := by decide +kernel
theorem oldTwo : ∀i (p : Fin (seedB.size i)), ∃q : Fin (seedB.size i), q≠p := by decide +kernel

theorem seedFail : ∀k : Fin 64,¬∀ i,works seedB (readN k.val) i := by
  unfold works NAE
  decide +kernel

theorem seedMini : ∀i : Fin 7,∃k : Fin 64,∀j,j≠i → works seedB (readN k.val) j := by
  unfold works NAE
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
theorem seedMask : ∀v : Fin 6,∀g : Fin 128,
    (∃i p,seedB.var i p=v ∧ readN g.val i=true) →
    (∃i p,seedB.var i p=v ∧ readN g.val i=false) →
    ∃a : Fin 64,∀i,Flipped seedB v (readN g.val) (readN a.val) i := by
  intro v
  unfold Flipped NAE
  fin_cases v <;> decide +kernel

theorem oldBad : Bad (works seedB) := by
  rintro ⟨a,h⟩
  obtain ⟨k,hk⟩ := encodeBits 6 a
  exact seedFail k ((funext hk).symm ▸ h)

theorem oldMin : Minimal (works seedB) := by
  intro i
  obtain ⟨k,h⟩ := seedMini i
  exact ⟨_,h⟩

theorem oldSplit : NoSplit seedB := by
  intro v g t f
  obtain ⟨k,hk⟩ := encodeBits 7 g
  have eq : readN k.val = g := funext hk
  rw [←eq] at t f ⊢
  obtain ⟨a,h⟩ := seedMask v k t f
  exact ⟨_,h⟩


end PEqualNP.Outside.L_lib_26063_aux
