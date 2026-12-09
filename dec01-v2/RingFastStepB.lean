import Mathlib

namespace RingPacked

set_option maxRecDepth 100000
set_option Elab.async false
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

def neighbor (j r : Nat) := if j%2=0 then r-1 else min 8 (r+1)

def extra (j r : Nat) (o a b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r=0 then 1
  else if o then 1 else if (j%2=0 ∧ r=0) ∨ (j%2=1 ∧ r=8) then 0
  else if a then 1 else 0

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

def listPack (L : List Nat) (v : Nat) := L.foldr (fun s z => (v <<< (2048*s)) ||| z) 0
def badMask := (List.range 9).foldr (fun k z => ((2^31-1) <<< (32+128*k)) ||| z) 0
def flow (P : Nat) := (List.range 180).foldl (fun p z =>
    let j := z/9
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) P

def safe (L : List Nat) := (flow (listPack L 1) &&& listPack L badMask)=0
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
def clear (s : Fin 512) (r : Fin 9) := s.val - (if s.val.testBit r.val then 2^r.val else 0)
def updated (s : Fin 512) (r : Fin 9) (b : Bool) := clear s r + (if b then 2^r.val else 0)
def inc (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r.val=0 then 1
  else if s.val.testBit r.val then 1
  else if (j%2=0 ∧ r.val=0) ∨ (¬j%2=0 ∧ r.val=8) then 0
  else if s.val.testBit (if j%2=0 then r.val-1 else r.val+1) then 1 else 0

private theorem shape : ∀ r : Fin 9, ∀ s : Fin 512,
 s.val = clear s r + (if s.val.testBit r.val then 2^r.val else 0) ∧
 updated s r true < 512 ∧ updated s r false < 512 := by decide +kernel

private theorem step_hit (p : Nat) (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool)
    (c w : Nat) (prev : hit p (2048*s.val+(128*c+w)))
    (hc : c+inc s r j b≤8) (hw : w+(if b then cellWeight (20*r.val+j) else 0)<128) :
    hit (row p j r.val) (2048*updated s r b+(128*(c+inc s r j b)+(w+(if b then cellWeight (20*r.val+j) else 0)))) := by
  let d := 2048*2^r.val
  let lo := p &&& flag r.val false
  let hi := p &&& flag r.val true
  let u := 128*c+w
  have hu : u<2048 := by dsimp [u]; omega
  obtain ⟨orig,lt1,lt0⟩ := shape r s
  have small : updated s r b < 512 := by cases b <;> assumption
  apply hit_and _ (valid_hit ⟨_,small⟩ hc hw)
  have flagOrig := flag_hit r s hu
  cases b with
  | true =>
    apply hit_orr
    have upper : hit (hi ||| (lo <<< d)) (2048*updated s r true+u) := by
      cases h : s.val.testBit r.val with
      | true =>
        have hh := hit_and prev (by simpa [h] using flagOrig)
        simp only [h,↓reduceIte] at orig
        apply hit_orl
        simpa only [hi,updated,Bool.true_eq,↓reduceIte,←orig,u] using hh
      | false =>
        have ll := hit_and prev (by simpa [h] using flagOrig)
        have sh := hit_shl ll d
        simp only [h,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at orig
        apply hit_orr
        have ee : d+(2048*s.val+u) = 2048*updated s r true+u := by simp [updated,←orig,d];ring
        rwa [←ee]
    have lifted := hit_shl upper (cellWeight (20*r.val+j))
    simpa only [inc,Bool.true_eq,↓reduceIte,Nat.add_zero,u, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using lifted
  | false =>
    apply hit_orl
    let zero := hi >>> d
    have zeroOfTrue (old : s.val.testBit r.val=true) : hit zero (2048*clear s r+u) := by
      apply hit_shr
      have hh := hit_and prev (by simpa [old] using flagOrig)
      simp only [old,↓reduceIte] at orig
      have eqn : d+(2048*clear s r+u)=2048*s.val+u := by rw [orig];dsimp [d];ring
      rwa [eqn]
    have loOfFalse (old : s.val.testBit r.val=false) : hit lo (2048*clear s r+u) := by
      have ll := hit_and prev (by simpa [old] using flagOrig)
      simp only [old,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at orig
      simpa only [←orig,lo,u] using ll
    by_cases pin : (j=0 ∨ j=10) ∧ r.val=0
    · simp only [inc,updated,Bool.false_eq_true,↓reduceIte,if_pos pin,Nat.add_zero]
      have hx : hit (lo ||| zero) (2048*clear s r+u) := by
        cases h:s.val.testBit r.val with
        | false => exact hit_orl (loOfFalse h)
        | true => exact hit_orr (zeroOfTrue h)
      have ix : 2048*clear s r + (128*(c+1)+w)=128+(2048*clear s r+u) := by dsimp [u];ring
      rw [ix]
      exact hit_shl hx 128
    · by_cases boundary : (j%2=0 ∧ r.val=0) ∨ (¬j%2=0 ∧ r.val=8)
      · cases h:s.val.testBit r.val with
        | false =>
          simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
          exact
            (hit_orl (q:=zero <<< 128) (loOfFalse h))
        | true =>
          have hh := hit_orr (p:=lo) (hit_shl (zeroOfTrue h) 128)
          simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
          convert hh using 1 <;> dsimp [u,lo,zero,hi,d] <;> ring
      · let v := if j%2=0 then r.val-1 else r.val+1
        have vlt : v<9 := by dsimp [v]; split <;> omega
        cases h:s.val.testBit r.val with
        | true =>
          have hh := hit_orr (p:=lo &&& flag v false)
            (hit_shl (hit_orr (p:=lo &&& flag v true) (zeroOfTrue h)) 128)
          simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
          convert hh using 1 <;> dsimp [u,lo,zero,hi,d,v] <;> ring
        | false =>
          have same : s.val=clear s r := by simpa [h] using orig
          have f := flag_hit (⟨v,vlt⟩ : Fin 9) s hu
          change hit (flag v (s.val.testBit v)) (2048*s.val+u) at f
          rw [same] at f
          cases adj:s.val.testBit v with
          | true =>
            have adj' : (clear s r).testBit v=true := same ▸ adj
            have hh := hit_orr (p:=lo &&& flag v false) (hit_shl
              (hit_orl (q:=zero) (hit_and (loOfFalse h) (by simpa [adj'] using f))) 128)
            simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero,show (if j%2=0 then r.val-1 else r.val+1)=v from rfl,adj]
            convert hh using 1 <;> dsimp [u,lo,zero,hi,d,v] <;> ring
          | false =>
            have adj' : (clear s r).testBit v=false := same ▸ adj
            have hh := hit_orl (q:=((lo &&& flag v true) ||| zero) <<< 128)
              (hit_and (loOfFalse h) (by simpa [adj'] using f))
            simp only [row,pin,boundary,inc,updated,h,Bool.false_eq_true,↓reduceIte,Nat.add_zero,show (if j%2=0 then r.val-1 else r.val+1)=v from rfl,adj]
            exact hh

def charge (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) :=
 extra j r.val (s.val.testBit r.val) (s.val.testBit (neighbor j r.val)) b

private theorem charge_eq (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) : charge s r j b=inc s r j b := by
  unfold charge inc extra neighbor
  by_cases even : j%2=0
  · have odd : j%2≠1 := by omega
    simp [even,odd]
  · have odd : j%2=1 := by omega
    by_cases tip : r.val=8
    · simp [even,odd,tip]
    · have h : min 8 (r.val+1)=r.val+1 := by omega
      simp [even,odd,tip,h]
theorem bit_step (p : Nat) (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool)
    (c w : Nat) (prev : hit p (2048*s.val+(128*c+w)))
    (hc : c+charge s r j b ≤ 8) (hw : w+(if b then cellWeight (20*r.val+j) else 0)<128) :
    hit (row p j r.val) (2048*updated s r b+(128*(c+charge s r j b)+(w+(if b then cellWeight (20*r.val+j) else 0)))) := by
  rw [charge_eq] at hc ⊢
  exact step_hit p s r j b c w prev hc hw
end RingPacked
