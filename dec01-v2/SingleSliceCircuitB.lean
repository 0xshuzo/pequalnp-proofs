import Mathlib

namespace MatchingRectangleFloor.ThresholdAmplification

def step (q : ℚ) : ℚ := 3*q^2-2*q^3

def err (q : ℚ) : ℕ → ℚ
  | 0 => q
  | i+1 => step (err q i)

private theorem closed {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) :
    0 ≤ step q ∧ step q ≤ q := by
  constructor
  · unfold step
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 3-2*q by linarith)]
  · unfold step
    nlinarith [mul_nonneg (mul_nonneg hq (show 0 ≤ 1-q by linarith)) (show 0 ≤ 1-2*q by linarith)]

private theorem valid {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i : ℕ) :
    0 ≤ err q i ∧ err q i ≤ 1/2 := by
  induction i with
  | zero => exact ⟨hq,hb⟩
  | succ i ih => exact ⟨(closed ih.1 ih.2).1, (closed ih.1 ih.2).2.trans ih.2⟩

private theorem bias {q : ℚ} (hq : 1/4 ≤ q) (hb : q ≤ 1/2) :
    (11/8)*(1/2-q) ≤ 1/2-step q := by
  unfold step
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1/2-q by linarith) (show 0 ≤ 3/4-q by linarith))
    (show 0 ≤ q-1/4 by linarith)]

private theorem first_phase {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i : ℕ) :
    err q i ≤ 1/4 ∨ (11/8 : ℚ)^i*(1/2-q) ≤ 1/2-err q i := by
  induction i with
  | zero => right; simp [err]
  | succ i ih =>
    obtain ⟨h0,h1⟩ := valid hq hb i
    by_cases small : err q i ≤ 1/4
    · exact Or.inl ((closed h0 h1).2.trans small)
    · have h := ih.resolve_left small
      have b := bias (le_of_not_ge small) h1
      right
      change _ ≤ 1/2-step (err q i)
      rw [pow_succ]
      nlinarith

private theorem second_phase {q : ℚ} (hq : 0 ≤ q) (hb : q ≤ 1/2) (i t : ℕ) :
    3*err q (i+t) ≤ (3*err q i)^(2^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hz,_⟩ := valid hq hb (i+t)
    have hp : 0 ≤ 3*err q (i+t) := by linarith
    have bound := mul_self_le_mul_self hp ih
    change 3*step (err q (i+t)) ≤ (3*err q i)^(2^(t+1))
    rw [pow_succ 2, pow_mul, pow_two]
    unfold step
    nlinarith [mul_nonneg (sq_nonneg (err q (i+t))) hz]

/-- Each starting error at least `1/(4m)` below one half becomes smaller
than `2^(-m)` using `4h+2` recursive majorities, for every `m ≤ 2^h`. -/
theorem amplified (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h)
    (q : ℚ) (hq : 0 ≤ q) (start : 4*(m:ℚ)*(1/2-q) ≥ 1) :
    (2:ℚ)^m * err q (3*h+(h+2)) < 1 := by
  have p : 0 < (m:ℚ) := by exact_mod_cast hm
  have hb : q ≤ 1/2 := by
    by_contra ng
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*(m:ℚ) by positivity) (show 1/2-q < 0 by linarith)
    linarith
  have head : err q (3*h) ≤ 1/4 := by
    rcases first_phase hq hb (3*h) with ok | budget
    · exact ok
    · have base : (2:ℚ) ≤ (11/8:ℚ)^3 := by norm_num
      have a : (m:ℚ) ≤ (2:ℚ)^h := by exact_mod_cast hh
      have grow := (a.trans (pow_le_pow_left₀ (by norm_num) base h))
      rw [←pow_mul] at grow
      have scale := mul_le_mul_of_nonneg_right grow (show 0 ≤ 1/2-q by linarith)
      linarith
  have tail := second_phase hq hb (3*h) (h+2)
  have sane := valid hq hb (3*h)
  have monot := pow_le_pow_left₀ (show 0 ≤ 3*err q (3*h) by linarith [sane.1])
    (show 3*err q (3*h) ≤ (3:ℚ)/4 by linarith) (2^(h+2))
  have space : 4*m ≤ 2^(h+2) := by rw [pow_add]; omega
  have decrease := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3:ℚ)/4 ≤ 1) space
  have bound : 3*err q (3*h+(h+2)) ≤ (1/2:ℚ)^m := by
    apply ((tail.trans monot).trans decrease).trans
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℚ)^m by positivity)
  rw [←mul_pow] at prod
  norm_num at prod
  linarith

end MatchingRectangleFloor.ThresholdAmplification


namespace MatchingRectangleFloor.MajoritySamples
open Finset

def bit (b : Bool) : ℚ := if b then 1 else 0
def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

def mean {S : Type} [Fintype S] (f : S → ℚ) : ℚ := (∑ s, f s) / Fintype.card S

theorem one {S : Type} [Fintype S] [Nonempty S] : mean (fun _ : S => (1:ℚ)) = 1 := by
  have p : (Fintype.card S:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,p]

theorem add {S : Type} [Fintype S] (f g : S → ℚ) :
    mean (fun s => f s+g s) = mean f+mean g := by simp [mean,sum_add_distrib,add_div]

theorem sub {S : Type} [Fintype S] (f g : S → ℚ) :
    mean (fun s => f s-g s) = mean f-mean g := by simp [mean,sum_sub_distrib,sub_div]

theorem prod {S T : Type} [Fintype S] [Fintype T] (f : S → ℚ) (g : T → ℚ) :
    mean (fun p : S×T => f p.1*g p.2) = mean f*mean g := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [←mul_sum]
  rw [←sum_mul,div_mul_div_comm]

theorem triple {S : Type} [Fintype S] (f g h : S → ℚ) :
    mean (fun p : S×S×S => f p.1*(g p.2.1*h p.2.2)) = mean f*(mean g*mean h) := by
  exact (prod f (fun p : S×S => g p.1*h p.2)).trans (by rw [prod g h])

def hit (qt : Bool) (x : Bool) := decide (x ≠ qt)

theorem step_error {S : Type} [Fintype S] [Nonempty S] (b : S → Bool) (t : Bool) :
    let q := mean (fun s => bit (hit t (b s)))
    mean (fun p : S×S×S => bit (hit t (maj (b p.1) (b p.2.1) (b p.2.2)))) = 3*q^2-2*q^3 := by
  let e := fun s => bit (hit t (b s))
  let u := fun _ : S => (1:ℚ)
  let term (f g h : S→ℚ) := fun p : S×S×S => f p.1*(g p.2.1*h p.2.2)
  have exact_bit (a b c t : Bool) : bit (hit t (maj a b c)) =
      (bit (hit t a)*(bit (hit t b)*1)+bit (hit t a)*(1*bit (hit t c))+1*(bit (hit t b)*bit (hit t c))) -
      (bit (hit t a)*(bit (hit t b)*bit (hit t c))+bit (hit t a)*(bit (hit t b)*bit (hit t c))) := by
    cases a <;> cases b <;> cases c <;> cases t <;> norm_num [bit,hit,maj]
  have eq : (fun p : S×S×S => bit (hit t (maj (b p.1) (b p.2.1) (b p.2.2)))) =
      fun p => (term e e u p+term e u e p+term u e e p)-(term e e e p+term e e e p) :=
    funext (fun p => exact_bit _ _ _ _)
  dsimp only
  rw [eq,sub,add,add,add]
  have factor (f g h : S → ℚ) : mean (term f g h)=mean f*(mean g*mean h) := triple f g h
  rw [factor e e u, factor e u e, factor u e e, factor e e e]
  simp only [u,one,mul_one,one_mul]
  change _ = 3*(mean e)^2-2*(mean e)^3
  ring

/-- A distribution on formulas whose error is strictly smaller than the
reciprocal of the board count at each board has one correct deterministic seed. -/
theorem fix_seed {S X : Type} [Fintype S] [Nonempty S] [Fintype X] [Nonempty X]
    (wrong : S → X → Bool)
    (small : ∀ x, (Fintype.card X:ℚ)*mean (fun s => bit (wrong s x))<1) :
    ∃ s, ∀ x, wrong s x=false := by
  classical
  have ns : 0 < (Fintype.card S:ℚ) := by exact_mod_cast Fintype.card_pos
  have count (x:X) : Fintype.card X*(univ.filter (fun s => wrong s x=true)).card < Fintype.card S := by
    have bound := small x
    rw [mean, ←mul_div_assoc] at bound
    have smaller := (div_lt_iff₀ ns).mp bound
    simp only [one_mul] at smaller
    have ex : (∑ s,bit (wrong s x)) = ((univ.filter (fun s => wrong s x=true)).card : ℚ) := by
      rw [card_filter,Nat.cast_sum]
      apply sum_congr rfl
      intro s _
      cases hs : wrong s x <;> simp [bit,hs]
    rw [ex] at smaller
    exact_mod_cast smaller
  by_contra ng
  push_neg at ng
  have total : Fintype.card S ≤ ∑ s,(univ.filter (fun x => wrong s x=true)).card := by
    calc
      _ = ∑ _s : S,1 := by simp
      _ ≤ _ := sum_le_sum (fun s _ => by
        obtain ⟨x,hx⟩ := ng s
        exact card_pos.mpr ⟨x, by simpa [hx] using hx⟩)
  have tight := Finset.sum_lt_sum_of_nonempty (s:=(univ:Finset X)) univ_nonempty (fun x _ => count x)
  rw [←mul_sum] at tight
  have transpose : (∑ x,(univ.filter (fun s => wrong s x=true)).card) =
      ∑ s,(univ.filter (fun x => wrong s x=true)).card := by simp only [card_filter];rw [sum_comm]
  rw [transpose] at tight
  simp only [sum_const,card_univ,nsmul_eq_mul] at tight
  exact (not_lt_of_ge (Nat.mul_le_mul_left (Fintype.card X) total)) tight

end MatchingRectangleFloor.MajoritySamples


namespace MatchingRectangleFloor.PositiveThreshold
open Finset MajoritySamples ThresholdAmplification

inductive Tree (i : Type) where
  | var (v : i)
  | lit (b : Bool)
  | and (l r : Tree i)
  | or (l r : Tree i)

namespace Tree
variable {i : Type}

def val (x : i → Bool) : Tree i → Bool
  | .var v => x v
  | .lit b => b
  | .and l r => val x l && val x r
  | .or l r => val x l || val x r

def depth : Tree i → ℕ
  | .var _ | .lit _ => 0
  | .and l r | .or l r => max (depth l) (depth r)+1

def vote (a b c : Tree i) := or (or (and a b) (and a c)) (and b c)

theorem depth_vote {a b c : Tree i} {h:ℕ} (a0 : depth a ≤ h) (b0 : depth b ≤ h) (c0 : depth c ≤ h) :
    depth (vote a b c) ≤ h+3 := by simp only [vote,depth];omega

end Tree

abbrev Leaves (m k : ℕ) := Fin m ⊕ Fin m ⊕ Fin (2*m-2*k+1) ⊕ Fin (2*k-1)

def literal {m k : ℕ} : Leaves m k → Tree (Fin m)
  | .inl v | .inr (.inl v) => .var v
  | .inr (.inr (.inl _)) => .lit true
  | .inr (.inr (.inr _)) => .lit false

private theorem size_leaves (m k : ℕ) (one : 1 ≤ k) (km : k ≤ m) :
    Fintype.card (Leaves m k) = 4*m := by
  simp only [Leaves,Fintype.card_sum,Fintype.card_fin]; omega

private theorem bitsum {m:ℕ} (x : Finset (Fin m)) :
    (∑ i, bit (decide (i ∈ x))) = (x.card:ℚ) := by simp [bit]

private theorem hits_start {m k : ℕ} (one : 1 ≤ k) (km : k ≤ m) (x : Finset (Fin m)) :
    let t := decide (k ≤ x.card)
    let q := mean (fun s : Leaves m k => bit (hit t ((literal s).val (fun i => decide (i∈x)))))
    0 ≤ q ∧ 1 ≤ 4*(m:ℚ)*(1/2-q) := by
  have hm : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
  have nh : 0 < 4*(m:ℚ) := by positivity
  have sizes := size_leaves m k one km
  have probs : (∑ s : Leaves m k, bit ((literal s).val (fun i => decide (i∈x)))) =
      2*(x.card:ℚ)+(2*m-2*k+1:ℕ) := by
    simp only [Leaves,Fintype.sum_sum_type,literal,Tree.val]
    rw [bitsum];simp [bit];ring
  have negbit (b : Bool) : bit (hit true b) = 1-bit b := by cases b <;> norm_num [bit,hit]
  have posbit (b : Bool) : bit (hit false b) = bit b := by cases b <;> norm_num [bit,hit]
  have ks : (2*m-2*k+1:ℕ) = 2*m+1-2*k := by omega
  have cc : ((2*m-2*k+1:ℕ):ℚ)=2*(m:ℚ)+1-2*(k:ℚ) := by
    rw [ks,Nat.cast_sub (by omega : 2*k≤2*m+1)];push_cast;ring
  dsimp only
  constructor
  · unfold mean
    apply div_nonneg
    · apply sum_nonneg
      intro s _
      unfold bit
      split <;> norm_num
    · positivity
  · by_cases lo : k ≤ x.card
    · have ctl : (k:ℚ) ≤ x.card := by exact_mod_cast lo
      simp only [lo,decide_true,mean,negbit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
        sizes,probs,cc,mul_one,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      nlinarith
    · have ctl : (x.card:ℚ)+1 ≤ k := by exact_mod_cast (show x.card+1≤k by omega)
      simp only [lo,decide_false,mean,posbit,sizes,probs,cc,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      nlinarith

abbrev Seeds (S : Type) : ℕ → Type
  | 0 => S
  | n+1 => Seeds S n × Seeds S n × Seeds S n

instance seedFintype (S : Type) [Fintype S] (n : ℕ) : Fintype (Seeds S n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype S)
  | succ n ih =>
    letI : Fintype (Seeds S n) := ih
    exact inferInstanceAs (Fintype (Seeds S n × Seeds S n × Seeds S n))

instance seedNonempty (S : Type) [Nonempty S] (n : ℕ) : Nonempty (Seeds S n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty S)
  | succ n ih =>
    letI : Nonempty (Seeds S n) := ih
    exact inferInstanceAs (Nonempty (Seeds S n × Seeds S n × Seeds S n))

def sample {m k : ℕ} : (i : ℕ) → Seeds (Leaves m k) i → Tree (Fin m)
  | 0, s => literal s
  | i+1, s => Tree.vote (sample i s.1) (sample i s.2.1) (sample i s.2.2)

theorem sample_depth {m k : ℕ} (i : ℕ) (s : Seeds (Leaves m k) i) :
    (sample i s).depth ≤ 3*i := by
  induction i with
  | zero => rcases s with a | b | c | d <;> rfl
  | succ i ih => exact (Tree.depth_vote (ih _) (ih _) (ih _)).trans (by omega)

theorem eval_error {m k : ℕ} [Nonempty (Leaves m k)] (i : ℕ) (x : Fin m → Bool) (t : Bool) :
    mean (fun s : Seeds (Leaves m k) i => bit (hit t ((sample i s).val x))) =
      err (mean (fun s : Leaves m k => bit (hit t ((literal s).val x)))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change mean (fun s : Seeds (Leaves m k) i × Seeds (Leaves m k) i × Seeds (Leaves m k) i =>
      bit (hit t (maj ((sample i s.1).val x) ((sample i s.2.1).val x) ((sample i s.2.2).val x)))) = _
    exact (step_error (fun s : Seeds (Leaves m k) i => (sample i s).val x) t).trans (by rw [ih];rfl)

/-- A deterministic positive threshold formula with explicit logarithmic depth. -/
theorem exists_threshold (m k h : ℕ) (hk : 1 ≤ k) (km : k ≤ m) (height : m ≤ 2^h) :
    ∃ F : Tree (Fin m), F.depth ≤ 12*h+6 ∧
      ∀ x : Finset (Fin m), F.val (fun i => decide (i∈x))=decide (k≤x.card) := by
  letI : Nonempty (Leaves m k) := ⟨Sum.inl ⟨0,by omega⟩⟩
  let it := 3*h+(h+2)
  let wrong := fun (s : Seeds (Leaves m k) it) (x : Finset (Fin m)) =>
    hit (decide (k≤x.card)) ((sample it s).val (fun i => decide (i∈x)))
  have small (x : Finset (Fin m)) : (Fintype.card (Finset (Fin m)):ℚ)*mean (fun s => bit (wrong s x))<1 := by
    obtain ⟨hq,hb⟩ := hits_start hk km x
    have bound := amplified m h (by omega) height _ hq hb
    dsimp only [wrong]
    rw [eval_error it (fun i => decide (i∈x)) (decide (k≤x.card))]
    simpa only [it,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using bound
  obtain ⟨s,hs⟩ := fix_seed wrong small
  refine ⟨sample it s,(sample_depth it s).trans (by dsimp [it];omega),?_⟩
  intro x
  simpa [wrong,hit] using hs x

end MatchingRectangleFloor.PositiveThreshold

namespace MatchingRectangleFloor.PositiveThreshold
open Finset

namespace Tree
variable {i j : Type}

def subst (f : i → Tree j) : Tree i → Tree j
  | .lit a => .lit a
  | .var a => f a
  | .and a b => .and (subst f a) (subst f b)
  | .or a b => .or (subst f a) (subst f b)

theorem subst_val (f : i→Tree j) (x : j→Bool) (z : Tree i) :
    (subst f z).val x=z.val (fun i => (f i).val x) := by induction z <;> simp_all [subst,val]

theorem subst_depth (f : i→Tree j) {B : ℕ} (size : ∀ a,(f a).depth ≤ B) (z : Tree i) :
    (subst f z).depth ≤ z.depth+B := by
  induction z with
  | lit b => simp [subst,depth]
  | var a => simpa [subst,depth] using size a
  | and a b ha hb => simp only [subst,depth];omega
  | or a b ha hb => simp only [subst,depth];omega

end Tree

/-- A signed formula with unrestricted NOT locations. -/
inductive Signed (i : Type) where
  | var (v : i)
  | lit (v : Bool)
  | neg (v : Signed i)
  | and (l r : Signed i)
  | or (l r : Signed i)

namespace Signed
variable {i:Type}

def val (x : i → Bool) : Signed i → Bool
  | .var v => x v
  | .lit b => b
  | .neg t => !(val x t)
  | .and a b => val x a && val x b
  | .or a b => val x a || val x b

def depth : Signed i → ℕ
  | .var _ | .lit _ => 0
  | .neg t => depth t+1
  | .and a b | .or a b => max (depth a) (depth b)+1

/-- Complement flags are pushed down to the leaves without increasing depth. -/
def rails (neg : i → Tree i) (flip : Bool) : Signed i → Tree i
  | .var v => if flip then neg v else .var v
  | .lit b => .lit (if flip then !b else b)
  | .neg t => rails neg (!flip) t
  | .and a b => if flip then .or (rails neg flip a) (rails neg flip b) else .and (rails neg flip a) (rails neg flip b)
  | .or a b => if flip then .and (rails neg flip a) (rails neg flip b) else .or (rails neg flip a) (rails neg flip b)

theorem rails_val (neg : i→Tree i) (x : i→Bool) (correct : ∀ v, (neg v).val x = !(x v))
    (f : Signed i) (flip : Bool) : (rails neg flip f).val x = if flip then !(val x f) else val x f := by
  induction f generalizing flip with
  | var v => cases flip <;> simp [rails,val,Tree.val,correct]
  | lit b => cases flip <;> simp [rails,val,Tree.val]
  | neg t ih => cases flip <;> simp [rails,val,ih]
  | and a b ha hb => cases flip <;> simp [rails,val,Tree.val,ha,hb,Bool.not_and]
  | or a b ha hb => cases flip <;> simp [rails,val,Tree.val,ha,hb,Bool.not_or]

theorem rails_depth {B : ℕ} (neg : i→Tree i) (budget : ∀ v,(neg v).depth ≤ B) (f : Signed i) (flip : Bool) :
    (rails neg flip f).depth ≤ f.depth+B := by
  induction f generalizing flip with
  | var v => cases flip <;> simp [rails,depth,Tree.depth,budget v]
  | lit b => cases flip <;> simp [rails,depth,Tree.depth]
  | neg t ih =>
    change (rails neg (!flip) t).depth ≤ t.depth+1+B
    exact (ih (!flip)).trans (by omega)
  | and a b ha hb => cases flip <;> simp [rails,Tree.depth,depth] <;> (have h0 := ha false;have h1 := hb false;have h2 := ha true;have h3 := hb true;omega)
  | or a b ha hb => cases flip <;> simp [rails,Tree.depth,depth] <;> (have h0 := ha false;have h1 := hb false;have h2 := ha true;have h3 := hb true;omega)

end Signed

/-- Every signed depth-D formula has a positive formula of depth ≤D+12h+6
with the same value at every input of fixed weight k, for n≤2^h. -/
theorem positive_on_slice (n k h : ℕ) (hk : k≤n) (hn : n≤2^h) (f : Signed (Fin n)) :
    ∃ G : Tree (Fin n), G.depth ≤ f.depth+(12*h+6) ∧
      ∀ X : Finset (Fin n), X.card=k → G.val (fun j => decide (j∈X)) = f.val (fun j => decide (j∈X)) := by
  classical
  have obtainCut : ∃ T : Tree (Fin n), T.depth ≤ 12*h+6 ∧
      ∀ X : Finset (Fin n), T.val (fun j => decide (j∈X))=decide (k≤X.card) := by
    by_cases zero : k=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,zero]
    · exact exists_threshold n k h (by omega) hk hn
  obtain ⟨T,small,cut⟩ := obtainCut
  let pin := fun (v j : Fin n) => if j=v then Tree.lit false else Tree.var j
  let neg := fun v => Tree.subst (pin v) T
  have widths (v:Fin n) : (neg v).depth ≤ 12*h+6 := by
    have bound : ∀ j, ((pin v) j).depth ≤ 0 := by intro j;by_cases eq : j=v <;> simp [pin,eq,Tree.depth]
    have sub : (neg v).depth ≤ T.depth := by simpa [neg] using Tree.subst_depth (pin v) bound T
    exact sub.trans small
  refine ⟨Signed.rails neg false f, Signed.rails_depth neg widths f false, ?_⟩
  intro X row
  have reads (v:Fin n) : (neg v).val (fun j => decide (j∈X)) = !(decide (v∈X)) := by
    have same : (fun j => ((pin v) j).val (fun a => decide (a∈X))) = (fun j => decide (j∈X.erase v)) := by
      funext j;by_cases eq : j=v <;> simp [pin,eq,Tree.val]
    change (Tree.subst (pin v) T).val _ = _
    rw [Tree.subst_val,same,cut]
    by_cases mem : v∈X
    · have hp := card_pos.mpr (show X.Nonempty from ⟨v,mem⟩)
      have small' := card_erase_of_mem mem
      have nope : ¬k≤(X.erase v).card := by omega
      simp only [decide_eq_false nope,decide_eq_true mem,Bool.not_true]
    · have un : X.erase v = X := by
        ext j; by_cases eq : j=v <;> simp [eq,mem]
      simp [un,row,mem]
  simpa using Signed.rails_val neg _ reads f false

end MatchingRectangleFloor.PositiveThreshold
