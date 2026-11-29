import Mathlib

namespace StripeFrame
open Finset
open scoped BigOperators
abbrev K := ZMod 2
abbrev P := Fin 25
abbrev D := Fin 6

-- The six affine coordinates are y and x + b y (b = 0,1,2,3,4).
def level (d : D) (p : P) : Nat :=
  if d.val=0 then p.val%5 else (p.val/5 + (d.val-1)*(p.val%5))%5

def coeff (d : D) (p q : P) : K := if level d p = level d q then 0 else 1
def part (d : D) (f : P → K) (p : P) : K := ∑ q, coeff d p q * f q
def total (f : P → K) : K := ∑ q, f q

set_option maxHeartbeats 2400000 in
theorem diagonal : ∀ p q : P, (1:K) + ∑ d : D, coeff d p q = if p=q then 1 else 0 := by
  decide +kernel

theorem recover (f : P → K) (p : P) : total f + ∑ d : D, part d f p = f p := by
  classical
  unfold total part
  rw [Finset.sum_comm (s := (univ : Finset D)) (t := (univ : Finset P))]
  calc
    _ = ∑ q : P, ((1:K) + ∑ d : D, coeff d p q) * f q := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      rw [add_mul,one_mul,Finset.sum_mul]
    _ = ∑ q : P, (if p=q then (1:K) else 0) * f q := by
      exact Finset.sum_congr rfl fun q _ => congrArg (fun t : K => t*f q) (diagonal p q)
    _ = _ := by simp [ite_mul]

theorem stripe (d : D) (f : P → K) {p q : P} (same : level d p = level d q) :
    part d f p = part d f q := by simp [part,coeff,same]

-- Every nonzero element of the even five-cycle module generates all fifteen others.
abbrev Five := Fin 32
abbrev Four := Fin 16
def weight (w : Five) : Nat := ((List.range 5).filter fun j => w.val.testBit j).length
def cycle (w i : Nat) : Nat := ((w <<< i) ||| (w >>> (5-i))) &&& 31
def mixture (w : Five) (s : Four) : Nat :=
  (if s.val.testBit 0 then w.val else 0) ^^^
  (if s.val.testBit 1 then cycle w.val 1 else 0) ^^^
  (if s.val.testBit 2 then cycle w.val 2 else 0) ^^^
  (if s.val.testBit 3 then cycle w.val 3 else 0)
set_option maxHeartbeats 2000000 in
theorem cycleSpan : ∀ w : Five, w.val ≠ 0 → weight w % 2 = 0 →
    ∀ z : Five, weight z % 2 = 0 → ∃ s : Four, mixture w s = z.val := by decide +kernel
end StripeFrame
