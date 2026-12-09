import Mathlib

namespace RingPacked

set_option maxRecDepth 100000
set_option maxHeartbeats 48000000

def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0


def repeatBlock (span base : Nat) : Nat → Nat
  | 0 => base
  | k+1 => let v := repeatBlock span base k
           v ||| (v <<< (span*2^k))

def flag (r : Nat) (pos : Bool) : Nat :=
  let d := 2048 * 2^r
  let ones := 2^d - 1
  repeatBlock (2*d) (if pos then ones <<< d else ones) (8-r)

def valid := repeatBlock 2048 (2^1152-1) 9

def row (p j r : Nat) : Nat :=
  let d := 2048 * 2^r
  let lo := p &&& flag r false
  let hi := p &&& flag r true
  let c := hi >>> d
  let even := j%2=0
  let zero := if (j=0 ∨ j=10) ∧ r=0 then (lo ||| c) <<< 128
    else if (even ∧ r=0) ∨ (¬even ∧ r=8) then lo ||| (c <<< 128)
    else let v := if even then r-1 else r+1
         (lo &&& flag v false) ||| (((lo &&& flag v true) ||| c) <<< 128)
  let one := (hi ||| (lo <<< d)) <<< cellWeight (20*r+j)
  (zero ||| one) &&& valid

def run (s j0 : Nat) : Nat :=
  (List.range 180).foldl (fun p z =>
    let j := (j0+1+z/9)%20
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) (2^(2048*s))

def badMask := (List.range 9).foldl (fun v k =>
    v ||| ((2^31-1) <<< (32+128*k))) 0

def closing (s j : Nat) : Nat := ((run s j) >>> (2048*s)) &&& badMask

def hit (p i : Nat) := p.testBit i = true

private theorem hit_orl {p q i : Nat} (h : hit p i) : hit (p ||| q) i := by
  simp [hit, Nat.testBit_or, (show _ = true from h)]
private theorem hit_orr {p q i : Nat} (h : hit q i) : hit (p ||| q) i := by
  simp [hit, Nat.testBit_or, (show _ = true from h)]
private theorem hit_and {p q i : Nat} (h : hit p i) (g : hit q i) : hit (p &&& q) i := by
  simp [hit, Nat.testBit_and, (show _ = true from h), (show _ = true from g)]
private theorem hit_shl {p i : Nat} (h : hit p i) (d : Nat) : hit (p <<< d) (d+i) := by
  simp [hit, Nat.testBit_shiftLeft, (show _ = true from h)]
private theorem hit_shr {p i d : Nat} (h : hit p (d+i)) : hit (p >>> d) i := by
  simpa [hit,Nat.testBit_shiftRight,Nat.add_comm] using h

private theorem repeat_mem (span base n : Nat) {t i : Nat} (ht : t < 2^n) (hb : hit base i) :
    hit (repeatBlock span base n) (span*t+i) := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp_all [repeatBlock]
  | succ n ih =>
    by_cases lo : t < 2^n
    · exact hit_orl (ih lo)
    · have hleft : t-2^n < 2^n := by rw [pow_succ] at ht; omega
      have hsum : t = 2^n + (t-2^n) := by omega
      have step := hit_shl (ih hleft) (span*2^n)
      have eqn : span*t+i = span*2^n+(span*(t-2^n)+i) := by
        conv_lhs => rw [hsum]
        ring
      rw [eqn]
      exact hit_orr step

private theorem coord : ∀ r : Fin 9, ∀ s : Fin 512,
    let d := 2048*2^r.val
    let t := s.val/(2*2^r.val)
    let e := 2048*(s.val%2^r.val)
    t < 2^(8-r.val) ∧ e+2048 ≤ d ∧
      2048*s.val = (2*d)*t+(if s.val.testBit r.val then d else 0)+e := by decide +kernel

private theorem flag_hit (r : Fin 9) (s : Fin 512) {u : Nat} (hu : u<2048) :
    hit (flag r.val (s.val.testBit r.val)) (2048*s.val+u) := by
  let d := 2048*2^r.val
  let e := 2048*(s.val%2^r.val)
  let t := s.val/(2*2^r.val)
  obtain ⟨ht,he,eqn⟩ := coord r s
  have v : e+u < d := by change e+2048 ≤ d at he; omega
  have z : hit (2^d-1) (e+u) := by simp [hit,Nat.testBit_two_pow_sub_one,v]
  cases h : s.val.testBit r.val with
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at eqn
    change hit (repeatBlock (2*d) (2^d-1) (8-r.val)) _
    have hq := repeat_mem (2*d) (2^d-1) (8-r.val) ht z
    change 2048*s.val = (2*d)*t+e at eqn
    change hit _ ((2*d)*t+(e+u)) at hq
    rwa [eqn,Nat.add_assoc]
  | true =>
    simp only [h, ↓reduceIte] at eqn
    change hit (repeatBlock (2*d) ((2^d-1) <<< d) (8-r.val)) _
    have hq := repeat_mem (2*d) ((2^d-1) <<< d) (8-r.val) ht (hit_shl z d)
    change 2048*s.val = (2*d)*t+d+e at eqn
    change hit _ ((2*d)*t+(d+(e+u))) at hq
    rw [eqn]; simpa only [Nat.add_assoc] using hq

private theorem valid_hit (s : Fin 512) {c w : Nat} (hc : c≤8) (hw : w<128) :
    hit valid (2048*s.val+(128*c+w)) := by
  apply repeat_mem 2048 (2^1152-1) 9 (by exact s.isLt)
  simp [hit,Nat.testBit_two_pow_sub_one,show 128*c+w<1152 by omega]

end RingPacked
