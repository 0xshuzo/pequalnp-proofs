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

private theorem small_bias {q : ℚ} (hq : 1/3 ≤ q) (hb : q ≤ 1/2) :
    (13/9)*(1/2-q) ≤ 1/2-step q := by
  let x := 1/2-q
  have p : 0 ≤ x := by dsimp [x];linarith
  have up : x ≤ 1/6 := by dsimp [x];linarith
  have mag := pow_le_pow_left₀ p up 2
  have z := mul_le_mul_of_nonneg_right mag p
  dsimp [x] at z
  unfold step
  nlinarith only [z]

private theorem quarter_double (q : ℚ) (hq : 0 ≤ q) (hb : q≤1/2) (i : ℕ) :
    err q i ≤ 1/3 ∨ (13/9:ℚ)^i*(1/2-q) ≤ 1/2-err q i := by
  induction i with
  | zero => right;simp [err]
  | succ i ih =>
    obtain ⟨h0,h1⟩ := valid hq hb i
    by_cases small : err q i ≤ 1/3
    · exact Or.inl ((closed h0 h1).2.trans small)
    · right
      have b := small_bias (le_of_not_ge small) h1
      rw [pow_succ]
      change _ ≤ 1/2-step (err q i)
      nlinarith only [ih.resolve_left small,b]

theorem amplified_faster (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h)
    (q : ℚ) (hq : 0 ≤ q) (start : 4*(m:ℚ)*(1/2-q) ≥ 1) :
    (2:ℚ)^m * err q ((2*h+2)+(h+2)) < 1 := by
  have p : 0 < (m:ℚ) := by exact_mod_cast hm
  have hb : q ≤ 1/2 := by
    by_contra ng
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*(m:ℚ) by positivity) (show 1/2-q < 0 by linarith)
    linarith
  have third : err q (2*h) ≤ 1/3 := by
    rcases quarter_double q hq hb (2*h) with ok | budget
    · exact ok
    · have base : (2:ℚ) ≤ (13/9:ℚ)^2 := by norm_num
      have a : (m:ℚ) ≤ (2:ℚ)^h := by exact_mod_cast hh
      have grow := a.trans (pow_le_pow_left₀ (by norm_num) base h)
      rw [←pow_mul] at grow
      have scale := mul_le_mul_of_nonneg_right grow (show 0 ≤ 1/2-q by linarith)
      linarith
  have toquarter (p : ℚ) (hp : 0 ≤ p) (e : p ≤ 1/3) : step (step p) ≤ 1/4 := by
    have mon (a b : ℚ) (le : a≤b) (na : 0≤a) (hb : b≤1/2) : step a≤step b := by
      have t : 0 ≤ 3*a+3*b-2*a^2-2*a*b-2*b^2 := by
        nlinarith only [na,mul_nonneg na (sub_nonneg.mpr hb),mul_nonneg (na.trans le) (sub_nonneg.mpr hb),
          mul_nonneg na (sub_nonneg.mpr (le.trans hb))]
      unfold step
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) t]
    have e1 := mon p (1/3) e hp (by norm_num)
    have e2 := mon (step p) (step (1/3)) e1 (closed hp (by linarith)).1 (by norm_num [step])
    exact e2.trans (by norm_num [step])
  have head : err q (2*h+2) ≤ 1/4 := toquarter _ (valid hq hb _).1 third
  have tail := second_phase hq hb (2*h+2) (h+2)
  have sane := valid hq hb (2*h+2)
  have monot := pow_le_pow_left₀ (show 0 ≤ 3*err q (2*h+2) by linarith [sane.1])
    (show 3*err q (2*h+2) ≤ (3:ℚ)/4 by linarith) (2^(h+2))
  have space : 4*m ≤ 2^(h+2) := by rw [pow_add]; omega
  have decrease := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3:ℚ)/4 ≤ 1) space
  have bound : 3*err q ((2*h+2)+(h+2)) ≤ (1/2:ℚ)^m := by
    apply ((tail.trans monot).trans decrease).trans
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℚ)^m by positivity)
  rw [←mul_pow] at prod
  norm_num at prod
  linarith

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

theorem exists_threshold_fast (m k h : ℕ) (hk : 1 ≤ k) (km : k ≤ m) (height : m ≤ 2^h) :
    ∃ F : Tree (Fin m), F.depth ≤ 9*h+12 ∧
      ∀ x : Finset (Fin m), F.val (fun i => decide (i∈x))=decide (k≤x.card) := by
  letI : Nonempty (Leaves m k) := ⟨Sum.inl ⟨0,by omega⟩⟩
  let it := (2*h+2)+(h+2)
  let wrong := fun (s : Seeds (Leaves m k) it) (x : Finset (Fin m)) =>
    hit (decide (k≤x.card)) ((sample it s).val (fun i => decide (i∈x)))
  have small (x : Finset (Fin m)) : (Fintype.card (Finset (Fin m)):ℚ)*mean (fun s => bit (wrong s x))<1 := by
    obtain ⟨hq,hb⟩ := hits_start hk km x
    have bound := amplified_faster m h (by omega) height _ hq hb
    dsimp only [wrong]
    rw [eval_error it (fun i => decide (i∈x)) (decide (k≤x.card))]
    simpa only [it,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using bound
  obtain ⟨s,hs⟩ := fix_seed wrong small
  refine ⟨sample it s,(sample_depth it s).trans (by dsimp [it];omega),?_⟩
  intro x
  simpa [wrong,hit] using hs x

end MatchingRectangleFloor.PositiveThreshold

namespace MatchingRectangleFloor.PositiveThreshold.Tree
variable {i : Type}

/-- Padded deterministic transcript. True selects the right subtree. -/
def tape : (n : ℕ) → Tree i → (i→Bool) → (i→Bool) → Fin n → Bool
  | 0, _, _, _ => Fin.elim0
  | _+1,.lit _,_,_ | _+1,.var _,_,_ => fun _ => false
  | n+1,.and a b,x,y => Fin.cons (a.val y) (tape n (if a.val y then b else a) x y)
  | n+1,.or a b,x,y => Fin.cons (!(a.val x)) (tape n (if a.val x then a else b) x y)

def read : (n : ℕ) → Tree i → (Fin n→Bool) → Option i
  | _,.var j,_ => some j
  | _,.lit _,_ => none
  | 0,_,_ => none
  | n+1,.and a b,w | n+1,.or a b,w => read n (if w 0 then b else a) (fun j => w j.succ)

private theorem equal_head {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : (Fin.cons a x : Fin (n+1)→Bool) = (Fin.cons b y : Fin (n+1)→Bool)) : a=b := by
  simpa using congrFun h 0

private theorem equal_tail {n:ℕ} {a b:Bool} {x y:Fin n→Bool} (h : (Fin.cons a x : Fin (n+1)→Bool) = (Fin.cons b y : Fin (n+1)→Bool)) : x=y := by
  funext j
  simpa using congrFun h j.succ

theorem tape_cross (n:ℕ) (f : Tree i) (x₁ x₂ y₁ y₂ : i→Bool)
    (eq : tape n f x₁ y₁=tape n f x₂ y₂) : tape n f x₁ y₂=tape n f x₁ y₁ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | var j => rfl
    | lit v => rfl
    | and a b =>
      have same : a.val y₁ = a.val y₂ := equal_head eq
      have tail := equal_tail eq
      change tape n (if a.val y₁ then b else a) x₁ y₁=tape n (if a.val y₂ then b else a) x₂ y₂ at tail
      unfold tape
      rw [←same] at tail ⊢
      rw [ih _ tail]
    | or a b =>
      have rev : (!(a.val x₁))=(!(a.val x₂)) := equal_head eq
      have same : a.val x₁ = a.val x₂ := by simpa using congrArg (!·) rev
      have tail := equal_tail eq
      change tape n (if a.val x₁ then a else b) x₁ y₁=tape n (if a.val x₂ then a else b) x₂ y₂ at tail
      rw [←same] at tail
      unfold tape
      rw [ih _ tail]

theorem tape_answer (n : ℕ) (f : Tree i) (x y : i→Bool) (h : f.depth≤n)
    (hx : f.val x=true) (hy : f.val y=false) :
    ∃ j, read n f (tape n f x y)=some j ∧ x j=true ∧ y j=false := by
  induction n generalizing f with
  | zero =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b => simp [depth] at h
    | or a b => simp [depth] at h
  | succ n ih =>
    cases f with
    | var j => exact ⟨j,rfl,hx,hy⟩
    | lit b => change b=true at hx; change b=false at hy; simp_all
    | and a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have tx := Bool.and_eq_true_iff.mp hx
      cases row : a.val y with
      | false => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) tx.1 row
      | true =>
        have rb : b.val y=false := by simpa [val,row] using hy
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) tx.2 rb
    | or a b =>
      have width : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ h
      have ty := Bool.or_eq_false_iff.mp hy
      cases row : a.val x with
      | false =>
        have rb : b.val x=true := by simpa [val,row] using hx
        simpa [tape,read,row] using ih b ((le_max_right _ _).trans width) rb ty.2
      | true => simpa [tape,read,row] using ih a ((le_max_left _ _).trans width) row ty.1

end MatchingRectangleFloor.PositiveThreshold.Tree

namespace MatchingRectangleFloor.PositiveThreshold
open Finset

/-- The mask, padded threshold-formula transcript, and Alice's preimage suffice
as a public label. The answer is the third component of the label. -/
theorem masked_game {m H : ℕ} (hm : 0 < m)
    (F : Finset (Fin m) → Tree (Fin m)) (budget : ∀ A,(F A).depth ≤ H)
    (rep : ∀ A X : Finset (Fin m), (F A).val (fun i => decide (i∈X)) = decide (A.card≤X.card)) :
    ∃ key : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) →
        Finset (Fin m) × (Fin H → Bool) × Fin m,
    (∀ π₁ π₂ p₁ p₂,key π₁ p₁=key π₂ p₂ → key π₁ p₂=key π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → (key π p).2.2∈p.1 ∧ π (key π p).2.2∈p.2) := by
  classical
  let defaultVertex : Fin m := ⟨0,hm⟩
  let image := fun (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) => A.map π.toEmbedding
  let XX := fun π A (v : Fin m) => decide (v∈image π A)
  let YY := fun (B : Finset (Fin m)) (v:Fin m) => decide (v∈Bᶜ)
  let word := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) =>
    Tree.tape H (F p.1) (XX π p.1) (YY p.2)
  let key := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m)×Finset (Fin m)) => (p.1, word π p, π.symm ((Tree.read H (F p.1) (word π p)).getD defaultVertex))
  refine ⟨key,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ hk
    have same : p₁.1=p₂.1 := congrArg (fun z : Finset (Fin m)×(Fin H → Bool)×Fin m => z.1) hk
    have code : word π₁ p₁=word π₂ p₂ := congrArg (fun z => z.2.1) hk
    have cross : word π₁ p₂=word π₁ p₁ := by
      dsimp only [word] at code ⊢
      rw [←same] at code ⊢
      exact Tree.tape_cross H (F p₁.1) (XX π₁ p₁.1) (XX π₂ p₁.1) (YY p₁.2) (YY p₂.2) code
    simp only [key,cross,←same]
  · intro π p legal
    have hx : (F p.1).val (XX π p.1)=true := by simpa [XX,image] using rep p.1 (image π p.1)
    have fewer : ¬ p.1.card≤p.2ᶜ.card := by
      have cap : p.2.card ≤ m := by simpa using card_le_univ p.2
      rw [card_compl,Fintype.card_fin];omega
    have hy : (F p.1).val (YY p.2)=false := by simpa [YY,fewer] using rep p.1 p.2ᶜ
    obtain ⟨v,out,xv,yv⟩ := Tree.tape_answer H (F p.1) _ _ (budget _) hx hy
    change Tree.read H (F p.1) (word π p)=some v at out
    have inside : v ∈ image π p.1 := of_decide_eq_true xv
    obtain ⟨i,hi,hiv⟩ := mem_map.mp inside
    have eqiv : π i = v := hiv
    have r : v∈p.2 := by simpa [YY] using yv
    simpa [key,out,←eqiv] using And.intro hi (show π i∈p.2 from eqiv.symm ▸ r)

/-- `m+13h+6` is a deterministic rectangle depth upper bound whenever `m≤2^h`. -/
theorem matching_kw_upper (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h) :
    ∃ (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^(m+13*h+6)))
      (ans : Fin (2^(m+13*h+6)) → Fin m),
    (∀ π₁ π₂ p₁ p₂,leaf π₁ p₁=leaf π₂ p₂ → leaf π₁ p₂=leaf π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let H := 12*h+6
  have supply (A : Finset (Fin m)) : ∃ T : Tree (Fin m), T.depth ≤ H ∧
      ∀ X : Finset (Fin m),T.val (fun i => decide (i∈X))=decide (A.card≤X.card) := by
    by_cases empty : A.card=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,empty]
    · apply exists_threshold m A.card h (by omega) _ hh
      simpa using card_le_univ A
  choose F depth good using supply
  obtain ⟨keys,cross,correct⟩ := masked_game hm F depth good
  let L := Finset (Fin m) × (Fin H → Bool) × Fin m
  have fits : Fintype.card L ≤ 2^(m+13*h+6) := by
    simp only [L,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    calc
      _ ≤ 2^m*(2^H*2^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by rw [←pow_add,←pow_add];congr 1;dsimp [H];omega
  let cast : Fin (Fintype.card L) ↪ Fin (2^(m+13*h+6)) :=
    ⟨Fin.castLE fits,fun a b eq => Fin.ext (congrArg (fun z : Fin (2^(m+13*h+6)) => z.val) eq)⟩
  let e := (Fintype.equivFin L).toEmbedding.trans cast
  let ans := fun j : Fin (2^(m+13*h+6)) => if hit : ∃ z:L,e z=j then hit.choose.2.2 else ⟨0,hm⟩
  have get (z : L) : ans (e z)=z.2.2 := by
    have hit : ∃ a:L,e a=e z := ⟨z,rfl⟩
    simp only [ans,dif_pos hit]
    rw [e.injective hit.choose_spec]
  refine ⟨fun π p => e (keys π p),ans,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ eq
    exact congrArg e (cross _ _ _ _ (e.injective eq))
  · intro π p legal
    simpa only [get] using correct π p legal

end MatchingRectangleFloor.PositiveThreshold
namespace MatchingRectangleFloor.PositiveThreshold
open Finset
theorem inverse_mask {m H : ℕ} (hm : 0 < m)
    (F : Finset (Fin m) → Tree (Fin m)) (budget : ∀ A,(F A).depth ≤ H)
    (rep : ∀ A X : Finset (Fin m), (F A).val (fun i => decide (i∈X)) = decide (A.card≤X.card)) :
    ∃ decode : Finset (Fin m) × (Fin H → Bool) → Fin m, ∃ key : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) →
        Finset (Fin m) × (Fin H → Bool),
    (∀ π₁ π₂ p₁ p₂,key π₁ p₁=key π₂ p₂ → key π₁ p₂=key π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → decode (key π p)∈p.1 ∧ π (decode (key π p))∈p.2) := by
  classical
  let defaultVertex : Fin m := ⟨0,hm⟩
  let image := fun (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) => A.map π.toEmbedding
  let XX := fun π A (v : Fin m) => decide (v∈image π A)
  let YY := fun (B : Finset (Fin m)) (v:Fin m) => decide (v∈Bᶜ)
  let word := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) =>
    Tree.tape H (F p.2) (XX π.symm p.2) (YY p.1)
  let decode := fun z : Finset (Fin m) × (Fin H → Bool) => (Tree.read H (F z.1) z.2).getD defaultVertex
  let key := fun (π : Equiv.Perm (Fin m)) (p : Finset (Fin m) × Finset (Fin m)) => (p.2,word π p)
  refine ⟨decode,key,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ hk
    have same : p₁.2=p₂.2 := congrArg (fun z : Finset (Fin m)×(Fin H → Bool) => z.1) hk
    have code : word π₁ p₁=word π₂ p₂ := congrArg (fun z => z.2) hk
    have cross : word π₁ p₂=word π₁ p₁ := by
      dsimp only [word] at code ⊢
      rw [←same] at code ⊢
      exact Tree.tape_cross H (F p₁.2) (XX π₁.symm p₁.2) (XX π₂.symm p₁.2) (YY p₁.1) (YY p₂.1) code
    simp only [key,cross,←same]
  · intro π p legal
    have hx : (F p.2).val (XX π.symm p.2)=true := by simpa [XX,image] using rep p.2 (image π.symm p.2)
    have fewer : ¬ p.2.card≤p.1ᶜ.card := by
      have cap : p.1.card ≤ m := by simpa using card_le_univ p.1
      rw [card_compl,Fintype.card_fin];omega
    have hy : (F p.2).val (YY p.1)=false := by simpa [YY,fewer] using rep p.2 p.1ᶜ
    obtain ⟨v,out,xv,yv⟩ := Tree.tape_answer H (F p.2) _ _ (budget _) hx hy
    change Tree.read H (F p.2) (word π p)=some v at out
    have inside : v ∈ image π.symm p.2 := of_decide_eq_true xv
    obtain ⟨i,hi,hiv⟩ := mem_map.mp inside
    have eqiv : π.symm i = v := hiv
    have r : v∈p.1 := by simpa [YY] using yv
    have ok : π v∈p.2 := by simpa [←eqiv] using hi
    simpa [key,decode,out] using And.intro r ok

theorem matching_kw_faster_upper (m h : ℕ) (hm : 0 < m) (hh : m ≤ 2^h) :
    ∃ (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2^(m+9*h+12)))
      (ans : Fin (2^(m+9*h+12)) → Fin m),
    (∀ π₁ π₂ p₁ p₂,leaf π₁ p₁=leaf π₂ p₂ → leaf π₁ p₂=leaf π₁ p₁) ∧
    (∀ π p,p.1.card+p.2.card=m+1 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let H := 9*h+12
  have supply (A : Finset (Fin m)) : ∃ T : Tree (Fin m), T.depth ≤ H ∧
      ∀ X : Finset (Fin m),T.val (fun i => decide (i∈X))=decide (A.card≤X.card) := by
    by_cases empty : A.card=0
    · refine ⟨.lit true, by simp [Tree.depth], ?_⟩
      intro X; simp [Tree.val,empty]
    · apply exists_threshold_fast m A.card h (by omega) _ hh
      simpa using card_le_univ A
  choose F depth good using supply
  obtain ⟨decode,keys,cross,correct⟩ := inverse_mask hm F depth good
  let L := Finset (Fin m) × (Fin H → Bool)
  have fits : Fintype.card L ≤ 2^(m+9*h+12) := by
    simp only [L,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    calc
      _ = 2^(m+H) := (pow_add 2 m H).symm
      _ = _ := by congr 1;dsimp [H];omega
  let cast : Fin (Fintype.card L) ↪ Fin (2^(m+9*h+12)) :=
    ⟨Fin.castLE fits,fun a b eq => Fin.ext (congrArg (fun z : Fin (2^(m+9*h+12)) => z.val) eq)⟩
  let e := (Fintype.equivFin L).toEmbedding.trans cast
  let ans := fun j : Fin (2^(m+9*h+12)) => if hit : ∃ z:L,e z=j then decode hit.choose else ⟨0,hm⟩
  have get (z : L) : ans (e z)=decode z := by
    have hit : ∃ a:L,e a=e z := ⟨z,rfl⟩
    simp only [ans,dif_pos hit]
    rw [e.injective hit.choose_spec]
  refine ⟨fun π p => e (keys π p),ans,?_,?_⟩
  · intro π₁ π₂ p₁ p₂ eq
    exact congrArg e (cross _ _ _ _ (e.injective eq))
  · intro π p legal
    simpa only [get] using correct π p legal

end MatchingRectangleFloor.PositiveThreshold
