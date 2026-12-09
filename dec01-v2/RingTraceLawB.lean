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

def neighbor (j r : Nat) := if j%2=0 then r-1 else min 8 (r+1)

def extra (j r : Nat) (o a b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r=0 then 1
  else if o then 1 else if (j%2=0 ∧ r=0) ∨ (j%2=1 ∧ r=8) then 0
  else if a then 1 else 0

def branch (p j r : Nat) (o a b : Bool) : Nat :=
  let d := 2048*2^r
  let selected := (p &&& flag r o) &&& flag (neighbor j r) a
  let base := if o then selected >>> d else selected
  let s := if b then base <<< d else base
  s <<< (128*extra j r o a b+(if b then cellWeight (20*r+j) else 0))

def choices (f : Bool → Nat) := f false ||| f true
def row (p j r : Nat) := (choices fun o => choices fun a => choices fun b => branch p j r o a b) &&& valid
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
private theorem shape : ∀ r : Fin 9, ∀ s : Fin 512,
 s.val = clear s r + (if s.val.testBit r.val then 2^r.val else 0) ∧
 updated s r true < 512 ∧ updated s r false < 512 := by decide +kernel

private theorem choose_mem (f : Bool → Nat) (b : Bool) {i : Nat} (h : hit (f b) i) :
    hit (choices f) i := by cases b <;> first | exact hit_orl h | exact hit_orr h

def charge (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool) :=
  extra j r.val (s.val.testBit r.val) (s.val.testBit (neighbor j r.val)) b

theorem bit_step (p : Nat) (s : Fin 512) (r : Fin 9) (j : Nat) (b : Bool)
    (c w : Nat) (prev : hit p (2048*s.val+(128*c+w)))
    (hc : c+charge s r j b ≤ 8) (hw : w+(if b then cellWeight (20*r.val+j) else 0)<128) :
    hit (row p j r.val) (2048*updated s r b+(128*(c+charge s r j b)+(w+(if b then cellWeight (20*r.val+j) else 0)))) := by
  let u := 128*c+w
  let d := 2048*2^r.val
  let o := s.val.testBit r.val
  let a := s.val.testBit (neighbor j r.val)
  let add := if b then cellWeight (20*r.val+j) else 0
  let selected := (p &&& flag r.val o) &&& flag (neighbor j r.val) a
  have vl : neighbor j r.val<9 := by dsimp [neighbor];split <;> omega
  have hu : u < 2048 := by dsimp [u];omega
  have sel : hit selected (2048*s.val+u) :=
    hit_and (hit_and prev (flag_hit r s hu)) (flag_hit ⟨_,vl⟩ s hu)
  obtain ⟨orig,lt1,lt0⟩ := shape r s
  have h1 : hit (if o then selected >>> d else selected) (2048*clear s r+u) := by
    cases ho:s.val.testBit r.val with
    | false =>
      have e : s.val = clear s r := by simpa [ho] using orig
      simp only [o,ho,Bool.false_eq_true,↓reduceIte]
      rwa [←e]
    | true =>
      have e : s.val = clear s r + 2^r.val := by simpa [ho] using orig
      simp only [o,ho,↓reduceIte]
      apply hit_shr
      have eqn : d+(2048*clear s r+u)=2048*s.val+u := by rw [e];dsimp [d];ring
      rwa [eqn]
  let base := if o then selected >>> d else selected
  have h2 : hit (if b then base <<< d else base) (2048*updated s r b+u) := by
    cases b with
    | false => simpa only [updated,Bool.false_eq_true,↓reduceIte,Nat.add_zero,base] using h1
    | true =>
      have h := hit_shl h1 d
      have e : d+(2048*clear s r+u)=2048*updated s r true+u := by simp [updated,d];ring
      rw [e] at h
      exact h
  have h3 := hit_shl h2 (128*charge s r j b+add)
  let addr := 2048*updated s r b+(128*(c+charge s r j b)+(w+add))
  have eqn : (128*charge s r j b+add)+(2048*updated s r b+u)=addr := by dsimp [addr,u];ring
  rw [eqn] at h3
  have h4 : hit (branch p j r.val o a b) addr := h3
  have small : updated s r b < 512 := by cases b <;> assumption
  exact hit_and (choose_mem _ o (choose_mem _ a (choose_mem _ b h4))) (valid_hit ⟨_,small⟩ hc hw)

private theorem packed_mem (L : List Nat) (v : Nat) {i t : Nat} (hi : i ∈ L) (ht : hit v t) :
    hit (listPack L v) (2048*i+t) := by
  induction L with
  | nil => simp at hi
  | cons a rest ih =>
    rcases List.mem_cons.mp hi with rfl|hr
    · exact hit_orl (hit_shl ht (2048*i))
    · exact hit_orr (ih hr)

private theorem bad_bit : ∀ c : Fin 9, ∀ w : Fin 63, 32≤w.val → hit badMask (128*c.val+w.val) := by
  unfold hit
  decide +kernel

def rr (z : Nat) : Fin 9 := ⟨if (z/9)%2=0 then z%9 else 8-z%9,by split <;> omega⟩
def site (z : Nat) : Fin 180 := ⟨(20*(rr z).val+z/9)%180,by omega⟩
def node (z r : Nat) : Fin 180 :=
  let j := (z/9)%20
  let n := if j%2=0 then r else 8-r
  ⟨(20*r+(if n<z%9 then j else (j+19)%20))%180,by omega⟩

section
variable (word : (Fin 180→Bool) → Nat → Fin 512)
variable (word_step : ∀ (x : Fin 180→Bool) (z : Fin 180), (word x (z.val+1)).val=updated (word x z.val) (rr z.val) (x (site z.val)))
variable (word_end : ∀ x, word x 180 = word x 0)
set_option maxHeartbeats 1000000
def fee (x : Fin 180→Bool) (z : Nat) := charge (word x z) (rr z) (z/9) (x (site z))
def value (x : Fin 180→Bool) (z : Nat) :=
  if x (site z) then cellWeight (20*(rr z).val+z/9) else 0
def acc (f : Nat→Nat) (k : Nat) := ∑ z ∈ Finset.range k, f z
private theorem acc_sub (f : Nat→Nat) {a b : Nat} (h:a≤b) : acc f a≤acc f b :=
 Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros;omega)
private theorem acc_step (f : Nat→Nat) (z : Nat) : acc f (z+1)=acc f z+f z := by
 simp only [acc,Finset.sum_range_succ]
def path (p : Nat) (k : Nat) := (List.range k).foldl (fun v z=>row v (z/9) (rr z).val) p

include word_step word_end in
theorem forbid_trace (x : Fin 180→Bool) (g : List Nat) (inside : (word x 0).val∈g)
    (safeG : safe g) (feasible : acc (fee word x) 180 ≤ 8)
    (low : 32≤acc (value x) 180) (high : acc (value x) 180≤62) : False := by
  let e := fee word x
  let v := value x
  let p := listPack g 1
  have trace : ∀ z≤180, hit (path p z) (2048*(word x z).val+(128*acc e z+acc v z)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have start := packed_mem g 1 (i:=(word x 0).val) (t:=0) inside (by rfl)
      simpa [path,p,acc] using start
    | succ k ih =>
      intro hk
      let z : Fin 180 := ⟨k,by omega⟩
      have ce : acc e (k+1)≤8 := (acc_sub e hk).trans feasible
      have cv : acc v (k+1)≤62 := (acc_sub v hk).trans high
      rw [acc_step] at ce cv
      have one := bit_step (path p k) (word x k) (rr k) (k/9) (x (site k)) (acc e k) (acc v k)
        (ih (by omega)) ce (by change acc v k + v k < 128; omega)
      have next := word_step x z
      change (word x (k+1)).val = _ at next
      rw [←next] at one
      simpa only [path,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        acc_step,e,v,fee,value] using one
  have endbit := trace 180 (le_refl _)
  change hit (flow p) _ at endbit
  rw [word_end x] at endbit
  have mask := packed_mem g badMask inside (bad_bit ⟨_,feasible⟩ ⟨_,by omega⟩ low)
  have imposs := hit_and endbit mask
  change flow p &&& listPack g badMask = 0 at safeG
  unfold hit at imposs
  rw [safeG] at imposs
  simp at imposs

end
end RingPacked
