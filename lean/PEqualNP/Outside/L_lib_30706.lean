import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30706_aux

abbrev Index (α : Type) := List (List α)

def indexBuild {α : Type} (n : ℕ) (f : ℕ→α) : Index α :=
  (List.range ((n+11)/12)).map fun b=>
    (List.range (min 12 (n-12*b))).map fun j=>f (12*b+j)

def indexGet? {α : Type} (s : Index α) (i : ℕ) : Option α :=
  (s[i/12]?.getD [])[i %12]?

theorem indexBuild_get {α : Type} {n : ℕ} (f : ℕ→α) {i : ℕ} (hi : i<n) :
    indexGet? (indexBuild n f) i = some (f i) := by
  have hdiv : i/12 < (n+11)/12 := by omega
  have hmod : i %12 < min 12 (n-12*(i/12)) := by
    simp only [lt_min_iff]
    constructor <;> omega
  simp only [indexGet?,indexBuild,List.getElem?_map,List.getElem?_range hdiv,Option.map_some,
    Option.getD_some,List.getElem?_range hmod]
  congr
  omega

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

abbrev Mask := Nat
abbrev Triple := Nat × Nat × Nat

def testB (b i : ℕ) : Bool := decide (b / 2^i % 2 = 1)
theorem testB_eq (b i : ℕ) : testB b i = b.testBit i := by
  exact (Nat.testBit_eq_decide_div_mod_eq).symm

def packMask : List Bool→ℕ
  | [] => 0
  | b::bs=> b.toNat + 2 * packMask bs

def gather (n : ℕ) (p : ℕ→Bool) : Mask :=
  packMask ((List.range n).map p)

def members (n : ℕ) (a : Mask) := (List.range n).filter (testB a)
def minus (a b : Mask) := a ^^^ (a &&& b)

def canonicalMixed (n : ℕ) (repeats : Bool) : List Triple :=
  (List.range n).flatMap fun a=>(List.range n).flatMap fun b=>
    (List.range n).filterMap fun c=>
      if a≤b ∧ (a≠b ∨ repeats=true) ∧ c≠a ∧ c≠b then some (2*a,2*b,2*c+1) else none

def allClauses (n : ℕ) (repeats : Bool) : List Triple :=
  (if repeats then (0,0,2) else (0,2,4)) :: canonicalMixed n repeats

def boolLit (x l : ℕ) := testB x (l/2) != (l %2==1)
def clauseBad (x : ℕ) (c : Triple) : Bool :=
  (boolLit x c.1 == boolLit x c.2.1) && (boolLit x c.2.1 == boolLit x c.2.2)

def topBits (a b c : Mask) : Mask := (a &&& b) ||| (a &&& c) ||| (b &&& c)
abbrev Opt := Mask × Mask
def posMasks (n : ℕ) : List Mask := (List.range n).map (fun i=>gather (3^n) (fun x=>(x/(3^i)%3)==2))
def negMasks (n : ℕ) : List Mask := (List.range n).map (fun i=>gather (3^n) (fun x=>(x/(3^i)%3)==0))

def makeOptions (all : Mask) (p m : ℕ→Mask) (c : Triple) : Mask × Opt :=
  let a := p c.1
  let b := p c.2.1
  let c' := p c.2.2
  let x := m c.1
  let y := m c.2.1
  let z := m c.2.2
  let reach (a b c x y z : Mask) :=
    (a &&& b &&& z) ||| (a &&& y &&& c) ||| (x &&& b &&& c) |||
      minus all ((x ||| y ||| z) ||| topBits a b c)
  (minus all (
      ((a &&& b) &&& minus all z) ||| ((a &&& c') &&& minus all y) ||| ((b &&& c') &&& minus all x) |||
      ((x &&& y) &&& minus all c') ||| ((x &&& z) &&& minus all b) ||| ((y &&& z) &&& minus all a)),
    reach a b c' x y z, reach x y z a b c')

structure Engine where
  width : ℕ
  repeats : Bool
  cols : ℕ
  fullPoints : Mask
  assignAll : Mask
  bad : Index Mask
  point : Index (Mask × Opt)
  varOpts : List Opt
  covers : List Mask
deriving DecidableEq

def buildEngineWith (n : ℕ) (r : Bool) (pos neg : List Mask) : Engine :=
  let cs := allClauses n r
  let bound := 2^(n-1)
  let states := 2^(3^n)-1
  let p := pos.toArray
  let m := neg.toArray
  let filt := fun (l : ℕ)=>if l %2=0 then p[l/2]?.getD 0 else m[l/2]?.getD 0
  let flip := fun (l : ℕ)=>if l %2=0 then m[l/2]?.getD 0 else p[l/2]?.getD 0
  ⟨n,r,cs.length,states,2^bound-1,
    indexBuild cs.length (fun i=>gather bound (fun x=>clauseBad x (cs.getD i (0,0,0)))),
    indexBuild cs.length (fun i=>makeOptions states filt flip (cs.getD i (0,0,0))),
    (List.range n).map (fun i=>(p[i]?.getD 0,m[i]?.getD 0)),
    (List.range bound).map (fun x=>packMask (cs.map (clauseBad x)))⟩

def buildEngine (n : ℕ) (r : Bool) : Engine :=
  buildEngineWith n r (posMasks n) (negMasks n)

def badAt (M : Engine) (i : ℕ) := (indexGet? M.bad i).getD 0
def optAt (M : Engine) (i : ℕ) := (indexGet? M.point i).getD (0,0,0)
def reachAt (M : Engine) (i : ℕ) := (optAt M i).1
def endAt (M : Engine) (i : ℕ) := (optAt M i).2
def lower (M : Engine) := if M.width=7 then 8 else 1

def unionBad (M : Engine) (R : Mask) := (members M.cols R).foldl (fun u i=>u ||| badAt M i) 0
def privateBits (M : Engine) (R : Mask) (i : ℕ) := minus (badAt M i) (unionBad M (minus R (2^i)))
def witnessK (M : Engine) (R : Mask) := (members M.cols R).map (privateBits M R)

def canKeep (M : Engine) (R cov : Mask) (w : List Mask) (i : ℕ) : Bool :=
  testB R i || ((minus (badAt M i) cov != 0) && w.all (fun v=>minus v (badAt M i) != 0))

def unionReach (M : Engine) (P : Mask) : Mask :=
  (members M.cols P).foldl (fun u i=>u ||| reachAt M i) 0

def peelStep (D : Mask) (pm : Opt) : Mask :=
  let p := D &&& pm.1
  let m := D &&& pm.2
  if p=0 then m else if m=0 then p else D

def peel (os : List Opt) : ℕ→Mask→Mask
  | 0, D => D
  | k+1, D =>
    let Z := os.foldl peelStep D
    if Z=D then D else if Z=0 then 0 else peel os k Z


end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def Has (b : Mask) (i : ℕ) : Prop := b.testBit i = true
def Within (W : Set ℕ) (b : Mask) : Prop := ∀ x ∈ W, Has b x
def Endpoint (W : Set ℕ) (pm : Opt) : Prop :=
  Within W pm.1 ∨ Within W pm.2 ∨
    ((∃ x ∈ W, Has pm.1 x) ∧ ∃ x ∈ W, Has pm.2 x)

theorem has_and (a b i : ℕ) : Has (a &&& b) i ↔ Has a i ∧ Has b i := by
  simp [Has]

theorem has_or (a b i : ℕ) : Has (a ||| b) i ↔ Has a i ∨ Has b i := by
  simp [Has]

theorem has_minus (a b i : ℕ) : Has (minus a b) i ↔ Has a i ∧ ¬ Has b i := by
  simp only [minus, Has, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem has_pow (k i : ℕ) : Has (2^k) i ↔ k=i := by simp [Has, Nat.testBit_two_pow]
theorem has_full (k i : ℕ) : Has (2^k-1) i ↔ i<k := by simp [Has]
theorem not_has_zero (i : ℕ) : ¬ Has 0 i := by simp [Has]

theorem has_nonzero {b i : ℕ} (h : Has b i) : b ≠ 0 := by
  rintro rfl
  exact not_has_zero _ h

theorem has_fold_or (f : ℕ→Mask) (xs : List ℕ) (a k : ℕ) :
    Has (xs.foldl (fun b i=>b ||| f i) a) k ↔ Has a k ∨ ∃ i ∈ xs, Has (f i) k := by
  induction xs generalizing a with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, ih, has_or, List.mem_cons]
    constructor
    · rintro ((ha | hi) | ⟨j,hj,hh⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨i, Or.inl rfl, hi⟩
      · exact Or.inr ⟨j, Or.inr hj, hh⟩
    · rintro (ha | ⟨j,hj,hh⟩)
      · exact Or.inl (Or.inl ha)
      · rcases hj with rfl | hj
        · exact Or.inl (Or.inr hh)
        · exact Or.inr ⟨j,hj,hh⟩

theorem pack_bits (bs : List Bool) (j : ℕ) : (packMask bs).testBit j = (bs[j]?).getD false := by
  induction bs generalizing j with
  | nil => simp [packMask]
  | cons b bs ih =>
    cases j with
    | zero =>
      rw [packMask,Nat.testBit_zero]
      simp only [List.getElem?_cons_zero,Option.getD_some]
      have hp : (b.toNat + 2*packMask bs) % 2 = b.toNat := by
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      rw [hp]
      cases b <;> rfl
    | succ j =>
      rw [packMask,Nat.testBit_succ]
      have he : (b.toNat + 2*packMask bs)/2=packMask bs := by
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      rw [he]
      simpa only [List.getElem?_cons_succ] using ih j

theorem has_gather (n k : ℕ) (p : ℕ→Bool) :
    Has (gather n p) k ↔ k<n ∧ p k=true := by
  unfold Has gather
  rw [pack_bits]
  by_cases h : k<n
  · rw [List.getElem?_map,List.getElem?_range h]
    simp [h]
  · rw [List.getElem?_map, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    simp [h]

theorem mem_members (n k : ℕ) (b : Mask) : k ∈ members n b ↔ k<n ∧ Has b k := by
  simp [members, Has,testB_eq]

theorem card_members (n : ℕ) (b : Mask) :
    ((Finset.range n).filter (fun i=>b.testBit i=true)).card = (members n b).length := by
  simp only [members, show testB b=b.testBit from funext fun i=>testB_eq b i]
  rfl

theorem has_fold_and (f : ℕ→Mask) (xs : List ℕ) (a k : ℕ) :
    Has (xs.foldl (fun b i=>b &&& f i) a) k ↔ Has a k ∧ ∀ i ∈ xs, Has (f i) k := by
  induction xs generalizing a with
  | nil => simp
  | cons i is ih => simp [ih, has_and, and_assoc, List.forall_mem_cons]

theorem within_nonzero {W : Set ℕ} {b : Mask} (hne : W.Nonempty) (h : Within W b) : b ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  exact has_nonzero (h x hx)

theorem peelStep_ok {W : Set ℕ} {b : Mask} {pm : Opt}
    (h : Within W b) (ep : Endpoint W pm) : Within W (peelStep b pm) := by
  change Within W (if b &&& pm.1=0 then b &&& pm.2 else if b &&& pm.2=0 then b &&& pm.1 else b)
  split
  · rename_i h0
    have hn (x : ℕ) (hx : x ∈ W) : ¬ Has pm.1 x :=
      fun hp => has_nonzero ((has_and _ _ _).2 ⟨h x hx,hp⟩) h0
    intro x hx
    refine (has_and _ _ _).2 ⟨h x hx, ?_⟩
    rcases ep with he | he | ⟨⟨z,hz,hp⟩,_⟩
    · exact False.elim (hn x hx (he x hx))
    · exact he x hx
    · exact False.elim (hn z hz hp)
  · split
    · rename_i h0
      have hn (x : ℕ) (hx : x ∈ W) : ¬ Has pm.2 x :=
        fun hp => has_nonzero ((has_and _ _ _).2 ⟨h x hx,hp⟩) h0
      intro x hx
      refine (has_and _ _ _).2 ⟨h x hx, ?_⟩
      rcases ep with he | he | ⟨_,⟨z,hz,hp⟩⟩
      · exact he x hx
      · exact False.elim (hn x hx (he x hx))
      · exact False.elim (hn z hz hp)
    · exact h

theorem peelRound_ok {W : Set ℕ} {os : List Opt} {b : Mask}
    (h : Within W b) (ep : ∀ pm ∈ os, Endpoint W pm) :
    Within W (os.foldl peelStep b) := by
  induction os generalizing b with
  | nil => exact h
  | cons a as ih =>
    exact ih (peelStep_ok h (ep a (by simp))) (fun x hx=>ep x (by simp [hx]))

theorem peel_ok {W : Set ℕ} {os : List Opt} {b : Mask} (k : ℕ)
    (h : Within W b) (ep : ∀ pm ∈ os, Endpoint W pm) : Within W (peel os k b) := by
  induction k generalizing b with
  | zero => exact h
  | succ k ih =>
    have ht := peelRound_ok h ep
    change Within W (if os.foldl peelStep b=b then b else
      if os.foldl peelStep b=0 then 0 else peel os k (os.foldl peelStep b))
    split
    · exact h
    · split
      · simpa only [‹os.foldl peelStep b = 0›] using ht
      · exact ih ht

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def repeatTri (z w : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 =>
    let e := w*3^k
    let d := repeatTri z w k
    d ||| (d * 2^e) ||| (d * 2^(2*e))

theorem has_shift (n p x : ℕ) :
    Has (n * 2^p) x ↔ p≤x ∧ Has n (x-p) := by
  simp [Has,Nat.testBit_mul_two_pow]

theorem periodicShift (w k x : ℕ) (h : w*k≤x) : (x-w*k)%w=x %w := by
  have he := Nat.sub_add_cancel h
  calc
    (x-w*k)%w = ((x-w*k)+(w*k))%w := by simp [Nat.add_mod]
    _=x %w := congrArg (·%w) he

theorem has_repeatTri {z w : ℕ} (hz : z < 2^w) (k x : ℕ) :
    Has (repeatTri z w k) x ↔ x < w*3^k ∧ Has z (x %w) := by
  induction k generalizing x with
  | zero =>
    by_cases h : x<w
    · simp [repeatTri,h,Nat.mod_eq_of_lt h]
    · have H := Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
      simp [Has,repeatTri,h,H]
  | succ k ih =>
    simp only [repeatTri,has_or,has_shift,ih]
    let L := w*3^k
    have eq₁ : 2*L = w*(2*3^k) := by dsimp [L]; ring
    have eq₂ : w*3^(k+1)=3*L := by dsimp [L]; rw [Nat.pow_succ]; ring
    change ((x<L ∧ Has z (x %w)) ∨
      (L≤x ∧ x-L<L ∧ Has z ((x-L)%w))) ∨
      (2*L≤x ∧ x-2*L<L ∧ Has z ((x-2*L)%w)) ↔ _ 
    rw [eq₂]
    have splitRange (v len : ℕ) (a b c : Prop)
        (e₁ : len≤v → (b ↔ a)) (e₂ : 2*len≤v → (c ↔ a)) :
        ((v<len ∧ a) ∨ (len≤v ∧ v-len<len ∧ b)) ∨ (2*len≤v ∧ v-2*len<len ∧ c)
          ↔ v<3*len ∧ a := by
      constructor
      · rintro ((⟨hv,ha⟩ | ⟨h₁,hv,hb⟩) | ⟨h₂,hv,hc⟩)
        · exact ⟨by omega,ha⟩
        · exact ⟨by omega,(e₁ h₁).1 hb⟩
        · exact ⟨by omega,(e₂ h₂).1 hc⟩
      · rintro ⟨hv,ha⟩
        by_cases h₁ : v<len
        · exact Or.inl (Or.inl ⟨h₁,ha⟩)
        by_cases h₂ : v<2*len
        · exact Or.inl (Or.inr ⟨by omega,by omega,(e₁ (by omega)).2 ha⟩)
        · exact Or.inr ⟨by omega,by omega,(e₂ (by omega)).2 ha⟩
    apply splitRange
    · intro hv
      rw [periodicShift w (3^k) x hv]
    · intro hv
      rw [eq₁,periodicShift w (2*3^k) x (eq₁ ▸ hv)]

def digitStrip (w d : ℕ) := (2^w-1)*2^(d*w)

theorem digitStrip_has {w d x : ℕ} (hw : 0<w) :
    Has (digitStrip w d) x ↔ x/w=d := by
  simp only [digitStrip,has_shift,has_full]
  rw [show x/w=d ↔ d≤x/w ∧ x/w<d+1 by omega,
    Nat.le_div_iff_mul_le hw,Nat.div_lt_iff_lt_mul hw,Nat.add_mul,Nat.one_mul]
  omega

def ternDigitFast (n i d : ℕ) : Mask :=
  let w := 3^i
  repeatTri (digitStrip w d) (w*3) (n-i-1)

theorem ternDigitFast_eq (n i d : ℕ) (hi : i<n) (hd : d<3) :
    ternDigitFast n i d = gather (3^n) (fun x=>x/3^i %3==d) := by
  let w := 3^i
  have hw : 0<w := by dsimp [w]; positivity
  have hcap : digitStrip w d < 2^(w*3) := by
    have e : 0 < 2^w := by positivity
    have ep : (2^w-1) < 2^w := by omega
    have ee : w + d*w ≤ w*3 := by
      have hm := Nat.mul_le_mul_right w (Nat.le_of_lt_succ hd)
      omega
    calc
      _ < 2^w * 2^(d*w) := Nat.mul_lt_mul_of_pos_right ep (by positivity)
      _ = 2^(w+d*w) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ee
  have hperiod : (w*3)*3^(n-i-1)=3^n := by
    change (3^i*3)*3^(n-i-1)=_
    rw [← Nat.pow_succ,← Nat.pow_add]
    congr
    omega
  apply Nat.eq_of_testBit_eq
  intro x
  have hh : Has (ternDigitFast n i d) x ↔ Has (gather (3^n) (fun x=>x/3^i %3==d)) x := by
    change Has (repeatTri (digitStrip w d) (w*3) (n-i-1)) x ↔ _
    rw [has_repeatTri hcap,hperiod,digitStrip_has hw,Nat.mod_mul_right_div_self,has_gather]
    simp only [beq_iff_eq,w]
  exact Bool.eq_iff_iff.2 hh

def fastPos (n : ℕ) := (List.range n).map (fun i=>ternDigitFast n i 2)
def fastNeg (n : ℕ) := (List.range n).map (fun i=>ternDigitFast n i 0)

theorem posFast_eq (n : ℕ) : posMasks n = fastPos n := by
  unfold posMasks fastPos
  apply List.map_congr_left
  intro i hi
  exact (ternDigitFast_eq n i 2 (List.mem_range.1 hi) (by decide)).symm

theorem negFast_eq (n : ℕ) : negMasks n = fastNeg n := by
  unfold negMasks fastNeg
  apply List.map_congr_left
  intro i hi
  exact (ternDigitFast_eq n i 0 (List.mem_range.1 hi) (by decide)).symm

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

structure Candidate (M : Engine) (S : Finset ℕ) : Prop where
  bound : ∀ i ∈ S, i < M.cols
  large : lower M ≤ S.card
  cover : ∀ A ∈ M.covers, ∃ i ∈ S, Has A i
  privateBit : ∀ i ∈ S, ∃ a, Has M.assignAll a ∧ Has (badAt M i) a ∧
    ∀ j ∈ S, j ≠ i → ¬ Has (badAt M j) a
  pool : ∀ A ∈ M.varOpts, ∃ W : Set ℕ, W.Nonempty ∧ Within W (M.fullPoints &&& A.1) ∧
    (∀ i ∈ S, Within W (reachAt M i)) ∧
    (∀ B ∈ M.varOpts, Endpoint W B) ∧ (∀ i ∈ S, Endpoint W (endAt M i))

abbrev Fits (M : Engine) (S : Finset ℕ) (P R : Mask) :=
  (∀ i ∈ S, Has P i) ∧ ∀ i ∈ members M.cols R, i ∈ S

theorem covered_iff (M : Engine) (R a : ℕ) :
    Has (unionBad M R) a ↔ ∃ i ∈ members M.cols R, Has (badAt M i) a := by
  simp [unionBad, has_fold_or, not_has_zero]

theorem canKeep_ok {M S P R} (h : Candidate M S) (F : Fits M S P R) (i : ℕ) :
    i ∈ S → canKeep M R (unionBad M R) (witnessK M R) i = true := by
  intro hsi
  unfold canKeep
  rw [testB_eq]
  cases hr : R.testBit i
  · have hir : ¬ Has R i := by simp [Has,hr]
    obtain ⟨a, _, ha, hpr⟩ := h.privateBit i hsi
    have hp : Has (minus (badAt M i) (unionBad M R)) a := by
      refine (has_minus _ _ _).2 ⟨ha, ?_⟩
      rw [covered_iff]
      rintro ⟨j,hj,hja⟩
      have hjne : j ≠ i := by rintro rfl; exact hir ((mem_members _ _ _).1 hj).2
      exact hpr j (F.2 j hj) hjne hja
    simp only [Bool.false_or, Bool.and_eq_true, bne_iff_ne,List.all_eq_true]
    refine ⟨has_nonzero hp,?_⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hv
    obtain ⟨b, _, hb, hpj⟩ := h.privateBit j (F.2 j hj)
    have hji : i ≠ j := by rintro rfl; exact hir ((mem_members _ _ _).1 hj).2
    apply has_nonzero (i:=b)
    refine (has_minus _ _ _).2 ⟨(has_minus _ _ _).2 ⟨hb, ?_⟩, hpj i hsi hji⟩
    rw [covered_iff]
    rintro ⟨k,hk,hbk⟩
    obtain ⟨hkb,hkR,hkj⟩ := by
      have hh := (mem_members _ _ _).1 hk
      exact And.intro hh.1 ((has_minus _ _ _).1 hh.2)
    exact hpj k (F.2 k ((mem_members _ _ _).2 ⟨hkb,hkR⟩))
      (fun e=>hkj ((has_pow _ _).2 e.symm)) hbk
  · rfl

theorem private_nonzero {M S P R} (h : Candidate M S) (F : Fits M S P R) :
    ∀ v ∈ witnessK M R, v ≠ 0 := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hv
  obtain ⟨a,_,ha,hpa⟩ := h.privateBit i (F.2 i hi)
  apply has_nonzero (i:=a)
  refine (has_minus _ _ _).2 ⟨ha, ?_⟩
  rw [covered_iff]
  rintro ⟨j,hj,hja⟩
  obtain ⟨hjB,hjP⟩ := (mem_members _ _ _).1 hj
  obtain ⟨hjR,hji⟩ := (has_minus _ _ _).1 hjP
  exact hpa j (F.2 j ((mem_members _ _ _).2 ⟨hjB,hjR⟩))
    (fun e=>hji ((has_pow _ _).2 e.symm)) hja

theorem covered_card {M S P R} (h : Candidate M S) (F : Fits M S P R)
    (hc : unionBad M R = M.assignAll) : S.card ≤ (members M.cols R).length := by
  rw [← card_members]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨a,ha,_,hp⟩ := h.privateBit i hi
  rw [← hc] at ha
  obtain ⟨j,hj,hjb⟩ := (covered_iff M R a).1 ha
  have e : j = i := by by_contra H; exact hp j (F.2 j hj) H hjb
  subst j
  simpa only [Finset.mem_filter, Finset.mem_range,Has] using (mem_members _ _ _).1 hj

theorem bound_card {M S P R} (h : Candidate M S) (F : Fits M S P R) :
    S.card ≤ (members M.cols P).length := by
  rw [← card_members]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.2 ⟨Finset.mem_range.2 (h.bound i hi),F.1 i hi⟩)

def Hits (S : Finset ℕ) (q : Mask) := ∃ i ∈ S, Has q i

theorem reach_for_hit {M S q W} (hit : Hits S q) (hB : ∀ i ∈ S, i<M.cols)
    (h : ∀ i ∈ S, Within W (reachAt M i)) : Within W (unionReach M q) := by
  obtain ⟨i,hi,hq⟩ := hit
  intro k hk
  apply (has_fold_or _ _ _ _).2
  exact Or.inr ⟨i,(mem_members _ _ _).2 ⟨hB i hi,hq⟩, h i hi k hk⟩


end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

open scoped BigOperators

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Lit n

def orient (b : Bool) (x : ℤ) := if b then -x else x
def truth {n : ℕ} (A : Fin n → Bool) (l : Lit n) := A l.1 ^^ l.2
def badClause {n : ℕ} (A : Fin n → Bool) (c : Fin 3 → Lit n) :=
  ∃ b : Bool, ∀ p, truth A (c p) = b

def bothEnds {k : ℕ} (d u : Fin k → ℤ) :=
  (∀ t, u t = d t) ∨ (∀ t, u t = -d t) ∨
    ((∃ t, u t = d t) ∧ ∃ t, u t = -d t)

structure Bracket {n m : ℕ} (C : Formula n m) (a : Fin n) where
  k : ℕ
  nonempty : 0 < k
  d : Fin k → ℤ
  x : Fin k → Fin n → ℤ
  y : Fin k → Fin m → ℤ
  positive : ∀ t, 0 < d t
  boundX : ∀ t v, -d t ≤ x t v ∧ x t v ≤ d t
  boundY : ∀ t c, -d t ≤ y t c ∧ y t c ≤ d t
  fixed : ∀ t, x t a = d t
  eqY : ∀ t c, ∑ p, orient (C c p).2 (x t (C c p).1) = y t c
  endsX : ∀ v, bothEnds d (fun t=>x t v)
  endsY : ∀ c, bothEnds d (fun t=>y t c)

structure CounterSystem {n m : ℕ} (C : Formula n m) : Prop where
  unsat : ∀ A, ∃ c, badClause A (C c)
  privateAssign : ∀ c, ∃ A, badClause A (C c) ∧ ∀ d, d ≠ c → ¬ badClause A (C d)
  pins : ∀ a, Nonempty (Bracket C a)

theorem orient_xor (a b : Bool) (x : ℤ) :
    orient (a ^^ b) x = orient a (orient b x) := by cases a <;> cases b <;> simp [orient]

theorem orient_bound {p x : ℤ} (b : Bool) (hx : -p ≤ x ∧ x ≤ p) :
    -p ≤ orient b x ∧ orient b x ≤ p := by
  cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem orient_end {k : ℕ} {d x : Fin k → ℤ} (b : Bool) (h : bothEnds d x) :
    bothEnds d (fun t=>orient b (x t)) := by
  cases b
  · exact h
  · rcases h with h | h | ⟨⟨t,ht⟩,⟨u,hu⟩⟩
    · exact Or.inr (Or.inl (fun t=>by simp [orient,h t]))
    · exact Or.inl (fun t=>by simp [orient,h t])
    · exact Or.inr (Or.inr ⟨⟨u,by simp [orient,hu]⟩,⟨t,by simp [orient,ht]⟩⟩)

def mappedClause {n : ℕ} (c : Fin 3→Lit n) (e : Equiv.Perm (Fin n))
    (r : Equiv.Perm (Fin 3)) (s : Fin n → Bool) (f : Bool) : Fin 3→Lit n :=
  fun p=>let l := c (r p); (e l.1, f ^^ (s l.1 ^^ l.2))

def transform {n m : ℕ} (C : Formula n m) (e : Equiv.Perm (Fin n))
    (r : Fin m → Equiv.Perm (Fin 3)) (s : Fin n → Bool) (f : Fin m → Bool) :
    Formula n m := fun c=>mappedClause (C c) e (r c) s (f c)

theorem transform_bad {n m : ℕ} (C : Formula n m) (e : Equiv.Perm (Fin n))
    (r : Fin m→Equiv.Perm (Fin 3)) (s : Fin n→Bool) (f : Fin m→Bool)
    (A : Fin n → Bool) (c : Fin m) :
    badClause A (transform C e r s f c) ↔
      badClause (fun v=>s v ^^ A (e v)) (C c) := by
  have eq (p : Fin 3) :
      truth A (transform C e r s f c p) =
        (f c ^^ truth (fun v=>s v ^^ A (e v)) (C c (r c p))) := by
    dsimp only [truth,transform,mappedClause]
    generalize A (e _) = a
    generalize s _ = b
    generalize f c = f'
    generalize (C c (r c p)).2 = g
    cases a <;> cases b <;> cases f' <;> cases g <;> decide
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b ^^ f c, fun p=>?_⟩
    have H := hb ((r c).symm p)
    rw [eq, Equiv.apply_symm_apply] at H
    generalize truth _ (C c p) = v at H ⊢
    generalize f c = z at H ⊢
    cases v <;> cases z <;> cases b <;> simp_all
  · rintro ⟨b,hb⟩
    exact ⟨f c ^^ b,fun p=>by rw [eq,hb]⟩

theorem transform_preserves {n m : ℕ} {C : Formula n m} (h : CounterSystem C)
    (e : Equiv.Perm (Fin n)) (r : Fin m → Equiv.Perm (Fin 3))
    (s : Fin n→Bool) (f : Fin m→Bool) : CounterSystem (transform C e r s f) := by
  constructor
  · intro A
    obtain ⟨c,hc⟩ := h.unsat (fun v=>s v ^^ A (e v))
    exact ⟨c,(transform_bad C e r s f A c).2 hc⟩
  · intro c
    obtain ⟨A,ha,hp⟩ := h.privateAssign c
    let A' (v : Fin n) := A (e.symm v) ^^ s (e.symm v)
    have hh : (fun v=>s v ^^ A' (e v)) = A := by
      funext v
      simp only [A',Equiv.symm_apply_apply]
      cases s v <;> cases A v <;> decide
    refine ⟨A', (transform_bad C e r s f A' c).2 (hh ▸ ha), fun j hj H=>?_⟩
    have hH := (transform_bad C e r s f A' j).1 H
    rw [hh] at hH
    exact hp j hj hH
  · intro a
    let b := e.symm a
    obtain ⟨P⟩ := h.pins b
    let xn (t : Fin P.k) (v : Fin n) := orient (s (e.symm v) ^^ s b) (P.x t (e.symm v))
    let yn (t : Fin P.k) (j : Fin m) := orient (f j ^^ s b) (P.y t j)
    refine ⟨⟨P.k,P.nonempty,P.d,xn,yn,P.positive,
      fun t v=>orient_bound _ (P.boundX t _),fun t j=>orient_bound _ (P.boundY t j),?_,?_,
      fun v=>orient_end _ (P.endsX _),fun c=>orient_end _ (P.endsY c)⟩⟩
    · intro t
      change orient (s b ^^ s b) (P.x t b) = _
      rw [P.fixed]
      cases s b <;> rfl
    · intro t c
      have he (p : Fin 3) :
          orient (transform C e r s f c p).2 (xn t (transform C e r s f c p).1) =
          orient (f c ^^ s b) (orient (C c (r c p)).2 (P.x t (C c (r c p)).1)) := by
        simp only [transform, mappedClause, xn, Equiv.symm_apply_apply, ← orient_xor]
        congr 1
        generalize s (C c (r c p)).1 = x
        generalize (C c (r c p)).2 = y
        generalize f c = z
        generalize s b = u
        cases x <;> cases y <;> cases z <;> cases u <;> decide
      simp only [he, yn]
      have hE : (∑ p, orient (C c (r c p)).2 (P.x t (C c (r c p)).1)) = P.y t c := by
        exact (Equiv.sum_comp (r c) (fun p=>orient (C c p).2 (P.x t (C c p).1))).trans (P.eqY t c)
      cases h : (f c ^^ s b)
      · simpa [orient] using hE
      · simpa [orient, Finset.sum_neg_distrib] using congrArg Neg.neg hE

theorem not_opposite {n m : ℕ} {C : Formula n m} (h : CounterSystem C)
    (c : Fin m) (p q : Fin 3) (hv : (C c p).1=(C c q).1) : (C c p).2=(C c q).2 := by
  obtain ⟨A,⟨b,hb⟩,_⟩ := h.privateAssign c
  have he := (hb p).trans (hb q).symm
  dsimp [truth] at he
  rw [hv] at he
  generalize A (C c q).1 = v at he
  generalize (C c p).2 = x at he ⊢
  generalize (C c q).2 = y at he ⊢
  cases v <;> cases x <;> cases y <;> simp_all

theorem not_single_var {n m : ℕ} {C : Formula n m} (h : CounterSystem C)
    (c : Fin m) : ¬ ((C c 0).1=(C c 1).1 ∧ (C c 1).1=(C c 2).1) := by
  rintro ⟨h01,h12⟩
  have hs := not_opposite h c 0 1 h01
  have ht := not_opposite h c 1 2 h12
  obtain ⟨P⟩ := h.pins (C c 2).1
  let t : Fin P.k := ⟨0,P.nonempty⟩
  have H := P.eqY t c
  rw [Fin.sum_univ_three, h01, h12, hs, ht, P.fixed] at H
  have hb := P.boundY t c
  have hp := P.positive t
  cases (C c 2).2 <;> simp [orient] at H <;> omega

theorem finite_half_bad {n} (c : Fin 3→Lit n) (A : Fin n→Bool) :
    badClause (fun v=>!(A v)) c ↔ badClause A c := by
  have H (v : Fin n) (s : Bool) : ((!A v) ^^ s) = !(A v ^^ s) := by
    cases A v <;> cases s <;> decide
  constructor <;> rintro ⟨b,hb⟩ <;> refine ⟨!b,fun p=>?_⟩
  · simpa [truth,H] using congrArg Bool.not (hb p)
  · have hh : (A (c p).1 ^^ (c p).2) = b := hb p
    change ((!A (c p).1) ^^ (c p).2) = !b
    rw [H,hh]

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def litCode {n : ℕ} (l : Lit n) := 2 * l.1.val + l.2.toNat
def cCode {n : ℕ} (c : Fin 3→Lit n) : Triple := (litCode (c 0),litCode (c 1),litCode (c 2))
def core (r : Bool) : Triple := if r then (0,0,2) else (0,2,4)

theorem placeTwo {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a≠b) (hxy : x≠y) :
    ∃ e : Equiv.Perm α, e a=x ∧ e b=y := by
  let p := Equiv.swap a x
  have ha : p a=x := Equiv.swap_apply_left _ _
  have hb : p b≠x := by rw [← ha]; exact p.injective.ne hab.symm
  refine ⟨p.trans (Equiv.swap (p b) y), ?_, ?_⟩
  · change Equiv.swap (p b) y (p a) = x
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb.symm hxy]
  · exact Equiv.swap_apply_left _ _

theorem placeThree {α : Type*} [DecidableEq α] {a b c x y z : α}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ e : Equiv.Perm α, e a=x ∧ e b=y ∧ e c=z := by
  obtain ⟨p,ha,hb⟩ := placeTwo hab hxy
  have hcx : x ≠ p c := by rw [← ha]; exact p.injective.ne hac
  have hcy : y ≠ p c := by rw [← hb]; exact p.injective.ne hbc
  refine ⟨p.trans (Equiv.swap (p c) z), ?_, ?_, ?_⟩
  · change Equiv.swap (p c) z (p a) = x
    rw [ha,Equiv.swap_apply_of_ne_of_ne hcx hxz]
  · change Equiv.swap (p c) z (p b) = y
    rw [hb,Equiv.swap_apply_of_ne_of_ne hcy hyz]
  · exact Equiv.swap_apply_left _ _

theorem mixed_permute (s : Fin 3→Bool) (h : ¬ ∃ b, ∀ p, s p=b) (v : Fin 3→ℕ) :
    ∃ e : Equiv.Perm (Fin 3), s (e 0)=s (e 1) ∧ s (e 2) ≠ s (e 0) ∧ v (e 0)≤v (e 1) := by
  have hw : ∃ e : Equiv.Perm (Fin 3), s (e 0)=s (e 1) ∧ s (e 2) ≠ s (e 0) := by
    by_cases he : s 0 = s 1
    · refine ⟨Equiv.refl _, he, fun he' => h ⟨s 0,?_⟩⟩
      intro p
      fin_cases p
      · rfl
      · exact he.symm
      · exact he'
    · by_cases hf : s 0 = s 2
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · simpa [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2)] using hf
        · have hne : s 1≠s 0 := fun hg=>he hg.symm
          simpa [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3)≠1) (by decide : (0:Fin 3)≠2)] using hne
      · have hg : s 1=s 2 := by
          have aux (a b c : Bool) (h1 : a≠b) (h2 : a≠c) : b=c := by
            cases a <;> cases b <;> cases c <;> simp_all
          exact aux _ _ _ he hf
        refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · simpa [Equiv.swap_apply_of_ne_of_ne (by decide : (1:Fin 3)≠0) (by decide : (1:Fin 3)≠2)] using hg.symm
        · simpa using hf
  obtain ⟨e,h01,h20⟩ := hw
  by_cases hl : v (e 0) ≤ v (e 1)
  · exact ⟨e,h01,h20,hl⟩
  · refine ⟨(Equiv.swap 0 1).trans e, ?_, ?_, ?_⟩
    · simpa using h01.symm
    · simpa [Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1),
        ← h01] using h20
    · simpa using Nat.le_of_lt (Nat.lt_of_not_ge hl)

theorem mixed_mem {n a b c : ℕ} {r : Bool} (ha : a < n) (hb : b<n) (hc : c<n)
    (hle : a≤b) (hr : a≠b ∨ r=true) (h1 : c≠a) (h2 : c≠b) :
    (2*a,2*b,2*c+1) ∈ canonicalMixed n r := by
  apply List.mem_flatMap.2
  refine ⟨a,List.mem_range.2 ha,List.mem_flatMap.2 ⟨b,List.mem_range.2 hb,?_⟩⟩
  exact List.mem_filterMap.2 ⟨c,List.mem_range.2 hc,by simp [hle,hr,h1,h2]⟩

theorem normalize_prepared {n m} {C : Formula n m} (h : CounterSystem C) (c₀ : Fin m)
    (r : Bool) (h02 : (C c₀ 0).1≠(C c₀ 2).1)
    (hr : r=true → (C c₀ 0).1=(C c₀ 1).1)
    (hn : r=false → ∀ c : Fin m, ∀ p q : Fin 3, p≠q → (C c p).1≠(C c q).1) :
    ∃ D : Formula n m, CounterSystem D ∧ 2 ≤ n ∧ cCode (D c₀)=core r ∧
      ∀ c, c≠c₀ → cCode (D c) ∈ canonicalMixed n r := by
  classical
  have hN : 2≤n := by
    have ha := (C c₀ 0).1.isLt
    have hb := (C c₀ 2).1.isLt
    have hn' : (C c₀ 0).1.val ≠ (C c₀ 2).1.val := fun e=>h02 (Fin.ext e)
    omega
  obtain ⟨A, ⟨b,hb⟩,hpr⟩ := h.privateAssign c₀
  have hplace : ∃ e : Equiv.Perm (Fin n),
      (e (C c₀ 0).1).val=0 ∧
      (e (C c₀ 1).1).val=(if r then 0 else 1) ∧
      (e (C c₀ 2).1).val=(if r then 1 else 2) := by
    cases H : r
    · have h01 := hn H c₀ 0 1 (by decide)
      have h12 := hn H c₀ 1 2 (by decide)
      have h3 : 3 ≤ n := by
        have h0 := (C c₀ 0).1.isLt
        have h1 := (C c₀ 1).1.isLt
        have h2 := (C c₀ 2).1.isLt
        have hh01 : (C c₀ 0).1.val ≠ (C c₀ 1).1.val := fun e=>h01 (Fin.ext e)
        have hh12 : (C c₀ 1).1.val ≠ (C c₀ 2).1.val := fun e=>h12 (Fin.ext e)
        have hh02 : (C c₀ 0).1.val ≠ (C c₀ 2).1.val := fun e=>h02 (Fin.ext e)
        omega
      obtain ⟨e,he0,he1,he2⟩ := placeThree (x:=(⟨0,by omega⟩ : Fin n))
        (y:=⟨1,by omega⟩) (z:=⟨2,by omega⟩) h01 h02 h12 (by intro he; cases he)
          (by intro he; cases he) (by intro he; cases he)
      exact ⟨e,congrArg Fin.val he0,congrArg Fin.val he1,congrArg Fin.val he2⟩
    · obtain ⟨e,he0,he2⟩ := placeTwo (x:=(⟨0,by omega⟩ : Fin n))
        (y:=⟨1,by omega⟩) h02 (by intro he; cases he)
      refine ⟨e,congrArg Fin.val he0, ?_,congrArg Fin.val he2⟩
      rw [← hr H,he0]
      rfl
  obtain ⟨e,he0,he1,he2⟩ := hplace
  have hchoose (c : Fin m) :
      ∃ (u : Equiv.Perm (Fin 3)) (f : Bool),
        if c=c₀ then cCode (mappedClause (C c) e u A f)=core r
        else cCode (mappedClause (C c) e u A f) ∈ canonicalMixed n r := by
    by_cases H : c=c₀
    · subst c
      refine ⟨Equiv.refl _,b,?_⟩
      have hsign (p : Fin 3) : (mappedClause (C c₀) e (Equiv.refl _) A b p).2 = false := by
        change (b ^^ truth A (C c₀ p)) = false
        rw [hb]
        cases b <;> rfl
      simp only [if_pos rfl, cCode, litCode, hsign, Bool.toNat_false, Nat.add_zero]
      change (2 * (e (C c₀ 0).1).val,2 * (e (C c₀ 1).1).val,2 * (e (C c₀ 2).1).val)=core r
      rw [he0,he1,he2]
      cases r <;> rfl
    · obtain ⟨u,hs1,hs2,hle⟩ := mixed_permute (fun p=>truth A (C c p)) (hpr _ H)
        (fun p=>(e (C c p).1).val)
      let D := mappedClause (C c) e u A (truth A (C c (u 0)))
      refine ⟨u,truth A (C c (u 0)),?_⟩
      rw [if_neg H]
      change cCode D ∈ _
      have h0 : (D 0).2=false := by
        change (truth A (C c (u 0)) ^^ truth A (C c (u 0))) = false
        cases truth A (C c (u 0)) <;> rfl
      have h1 : (D 1).2=false := by
        change (truth A (C c (u 0)) ^^ truth A (C c (u 1))) = false
        rw [← hs1]
        exact h0
      have h2 : (D 2).2=true := by
        change (truth A (C c (u 0)) != truth A (C c (u 2))) = true
        exact bne_iff_ne.2 (fun e=>hs2 e.symm)
      have hep (i j : Fin 3) (he : (D i).1.val=(D j).1.val) :
          (D i).2=(D j).2 := by
        have he' : (C c (u i)).1=(C c (u j)).1 := e.injective (Fin.ext he)
        have ht := not_opposite h c (u i) (u j) he'
        simp [D, mappedClause,he',ht]
      simp only [cCode,litCode,h0,h1,h2,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
      refine mixed_mem (D 0).1.isLt (D 1).1.isLt (D 2).1.isLt hle ?_
        (fun he=>Bool.noConfusion (h2.symm.trans ((hep 2 0 he).trans h0)))
        (fun he=>Bool.noConfusion (h2.symm.trans ((hep 2 1 he).trans h1)))
      cases hR : r
      · left
        intro he
        exact hn hR c (u 0) (u 1) (u.injective.ne (by decide)) (e.injective (Fin.ext he))
      · exact Or.inr rfl
  choose u f hf using hchoose
  refine ⟨transform C e u A f,transform_preserves h e u A f,hN,?_,?_⟩
  · simpa [transform] using hf c₀
  · intro c hc
    simpa [transform,hc] using hf c

theorem normal_form {n m} {C : Formula n m} (h : CounterSystem C) :
    ∃ (r : Bool) (D : Formula n m) (c₀ : Fin m),
      CounterSystem D ∧ 2≤n ∧ cCode (D c₀)=core r ∧
        ∀ c, c≠c₀ → cCode (D c) ∈ canonicalMixed n r := by
  classical
  by_cases hd : ∃ c : Fin m, ∃ p q : Fin 3, p≠q ∧ (C c p).1=(C c q).1
  · obtain ⟨c,p,q,hpq,hv⟩ := hd
    obtain ⟨u,hp,hq⟩ := placeTwo hpq (by decide : (0:Fin 3)≠1)
    let U (d : Fin m) := if d=c then u.symm else Equiv.refl _
    let D := transform C (Equiv.refl _) U (fun _=>false) (fun _=>false)
    have hD : CounterSystem D := transform_preserves h _ _ _ _
    have h01 : (D c 0).1=(D c 1).1 := by
      simpa [D,transform,mappedClause,U,← hp,← hq] using hv
    have h02 : (D c 0).1≠(D c 2).1 :=
      fun e=>not_single_var hD c ⟨h01,h01.symm.trans e⟩
    obtain ⟨E,hE,hN,h0,hM⟩ :=
      normalize_prepared hD c true h02 (fun _=>h01) (by intro e; cases e)
    exact ⟨true,E,c,hE,hN,h0,hM⟩
  · obtain ⟨c,_⟩ := h.unsat (fun _=>false)
    have hv (c : Fin m) (p q : Fin 3) (hne : p≠q) :
        (C c p).1≠(C c q).1 := fun H=>hd ⟨c,p,q,hne,H⟩
    obtain ⟨D,hD,hN,h0,hM⟩ := normalize_prepared h c false (hv c 0 2 (by decide))
      (by intro e; cases e) (fun _=>hv)
    exact ⟨false,D,c,hD,hN,h0,hM⟩

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def word (b : ℕ) : (n : ℕ) → (Fin n→ℕ) → ℕ
  | 0,_=>0
  | n+1,f=> f 0 + b * word b n (fun i=>f i.succ)

theorem word_bound {b n : ℕ} (f : Fin n→ℕ) (h : ∀ i, f i<b) :
    word b n f < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hi := ih (fun i=>f i.succ) (fun i=>h i.succ)
    have ho := h 0
    rw [word,Nat.pow_succ, Nat.mul_comm (b^n)]
    calc
      _ < b + b * word b n (fun i=>f i.succ) := Nat.add_lt_add_right ho _
      _ = b * (word b n (fun i=>f i.succ)+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ b * b^n := Nat.mul_le_mul_left b hi

theorem word_digit {b n : ℕ} (f : Fin n→ℕ) (h : ∀ i, f i<b) (i : Fin n) :
    word b n f / b^i.val % b = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hb : 0<b := Nat.zero_lt_of_lt (h 0)
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [word,Nat.add_mod,Nat.mod_eq_of_lt (h 0)]
    · rw [word, Fin.val_succ, Nat.pow_succ, Nat.mul_comm (b^j.val), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h 0), Nat.zero_add]
      exact ih (fun a=>f a.succ) (fun a=>h a.succ) j

def bits (A : ℕ) (n : ℕ) : Fin n → Bool := fun i=>A.testBit i.val
def writeBits {n : ℕ} (A : Fin n→Bool) := word 2 n (fun i=>(A i).toNat)

theorem bits_bound {n : ℕ} (A : Fin n→Bool) : writeBits A < 2^n := by
  exact word_bound _ (fun i=>by cases A i <;> decide)

theorem bits_roundtrip {n : ℕ} (A : Fin n→Bool) : bits (writeBits A) n=A := by
  funext i
  unfold bits writeBits
  rw [Nat.testBit_eq_decide_div_mod_eq, word_digit _ (fun j=>by cases A j <;> decide)]
  cases A i <;> rfl

theorem bits_half {n : ℕ} (hn : 0<n) (A : Fin n→Bool) :
    ∃ x : ℕ, x < 2^(n-1) ∧ (bits x n=A ∨ bits x n=(fun v=>!A v)) := by
  let last : Fin n := ⟨n-1,by omega⟩
  have aux (B : Fin n→Bool) (h : B last=false) :
      writeBits B < 2^(n-1) := by
    by_contra H
    obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_gt H)
    have ht : i<n := by
      by_contra hh
      have bound := (bits_bound B).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hh))
      exact Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans hb)
    have e : (⟨i,ht⟩ : Fin n) = last := Fin.ext (by dsimp [last]; omega)
    have rwB : (writeBits B).testBit i = B ⟨i,ht⟩ := congrFun (bits_roundtrip B) ⟨i,ht⟩
    rw [e,h] at rwB
    exact Bool.noConfusion (hb.symm.trans rwB)
  cases ha : A last
  · exact ⟨writeBits A,aux A ha,Or.inl (bits_roundtrip A)⟩
  · let B : Fin n→Bool := fun v=>!A v
    exact ⟨writeBits B,aux B (by simp [B,ha]),Or.inr (bits_roundtrip B)⟩

theorem lit_code_div {n : ℕ} (l : Lit n) : litCode l / 2 = l.1.val := by
  cases hs : l.2 <;> simp only [litCode,hs,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem lit_code_mod {n : ℕ} (l : Lit n) : litCode l % 2 = l.2.toNat := by
  cases hs : l.2 <;> simp only [litCode,hs,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem litCode_inj {n} : Function.Injective (litCode (n:=n)) := by
  intro x y he
  have h₁ : x.1=y.1 := Fin.ext (by rw [← lit_code_div x,← lit_code_div y,he])
  have h₂ : x.2.toNat=y.2.toNat := by rw [← lit_code_mod x,← lit_code_mod y,he]
  apply Prod.ext h₁
  have h (a b : Bool) (e : a.toNat=b.toNat) : a=b := by
    cases a <;> cases b <;> simp_all
  exact h _ _ h₂

theorem cCode_inj {n} : Function.Injective (cCode (n:=n)) := by
  intro C D h
  funext p
  fin_cases p
  · exact litCode_inj (congrArg Prod.fst h)
  · exact litCode_inj (congrArg (fun z=>z.2.1) h)
  · exact litCode_inj (congrArg (fun z=>z.2.2) h)

theorem bad_triple {n : ℕ} (A : Fin n→Bool) (c : Fin 3→Lit n) :
    badClause A c ↔ truth A (c 0)=truth A (c 1) ∧ truth A (c 1)=truth A (c 2) := by
  constructor
  · rintro ⟨b,h⟩
    rw [h,h,h]
    simp
  · rintro ⟨h0,h1⟩
    refine ⟨truth A (c 0),fun p=>?_⟩
    fin_cases p
    · rfl
    · exact h0.symm
    · exact h1.symm.trans h0.symm

theorem clauseBad_code {n} (x : ℕ) (c : Fin 3→Lit n) :
    clauseBad x (cCode c)=true ↔ badClause (bits x n) c := by
  rw [bad_triple]
  have e (i : Fin 3) : boolLit x (litCode (c i)) = truth (bits x n) (c i) := by
    unfold boolLit
    rw [testB_eq,lit_code_div,lit_code_mod]
    unfold truth bits
    cases (c i).2 <;> rfl
  simp only [clauseBad,cCode,e,Bool.and_eq_true,beq_iff_eq]

def tern (p x : ℤ) : ℕ := if x=p then 2 else if x= -p then 0 else 1

theorem tern_bound (p x : ℤ) : tern p x < 3 := by
  unfold tern
  split <;> try omega
  split <;> omega

theorem tern_hi (p x : ℤ) : tern p x=2 ↔ x=p := by
  unfold tern
  split
  · simp_all
  · split <;> simp_all

theorem tern_lo {p x : ℤ} (hp : 0<p) : tern p x=0 ↔ x= -p := by
  unfold tern
  split
  · omega
  · simp

def pointWord {n : ℕ} {x : Fin n→ℤ} (p : ℤ) : ℕ :=
  word 3 n (fun i=>tern p (x i))

theorem point_bound {n : ℕ} (x : Fin n→ℤ) (p : ℤ) :
    pointWord (x:=x) p < 3^n :=
  word_bound _ (fun _=>tern_bound _ _)

theorem point_digit {n : ℕ} (x : Fin n→ℤ) (p : ℤ) (i : Fin n) :
    pointWord (x:=x) p / 3^i.val % 3 = tern p (x i) :=
  word_digit _ (fun _=>tern_bound _ _) i

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

theorem makeOptions_ok (e : Mask) (plus neg : ℕ→Mask) (c : Triple) (i : ℕ)
    (p x y z w : ℤ) (hp : 0<p) (hx : -p≤x ∧ x≤p) (hy : -p≤y ∧ y≤p)
    (hz : -p≤z ∧ z≤p) (hw : -p≤w ∧ w≤p) (hs : x+y+z=w) (he : Has e i)
    (h1 : Has (plus c.1) i ↔ x=p) (h2 : Has (plus c.2.1) i ↔ y=p)
    (h3 : Has (plus c.2.2) i ↔ z=p)
    (h4 : Has (neg c.1) i ↔ x= -p) (h5 : Has (neg c.2.1) i ↔ y= -p)
    (h6 : Has (neg c.2.2) i ↔ z= -p) :
    Has (makeOptions e plus neg c).1 i ∧
      (w=p → Has (makeOptions e plus neg c).2.1 i) ∧
      (w= -p → Has (makeOptions e plus neg c).2.2 i) := by
  simp only [makeOptions,topBits,has_or,has_and,has_minus,he,true_and,h1,h2,h3,h4,h5,h6]
  refine ⟨?_,fun h=>?_,fun h=>?_⟩ <;> omega

theorem posMask_get {n i w} (h : i<n) :
    Has ((posMasks n).toArray[i]?.getD 0) w ↔ w < 3^n ∧ (w/3^i %3)=2 := by
  have h' : (posMasks n).toArray[i]?.getD 0 =
      gather (3^n) (fun x=>x/3^i %3==2) := by
    simp [posMasks,List.getElem?_range h]
  rw [h',has_gather]
  simp

theorem negMask_get {n i w} (h : i<n) :
    Has ((negMasks n).toArray[i]?.getD 0) w ↔ w < 3^n ∧ (w/3^i %3)=0 := by
  have h' : (negMasks n).toArray[i]?.getD 0 =
      gather (3^n) (fun x=>x/3^i %3==0) := by
    simp [negMasks,List.getElem?_range h]
  rw [h',has_gather]
  simp

def varAt (n i : ℕ) : Opt :=
  ((posMasks n).toArray[i]?.getD 0,(negMasks n).toArray[i]?.getD 0)

def posLitMask (n l : ℕ) : Mask := if l % 2 = 0 then (varAt n (l/2)).1 else (varAt n (l/2)).2
def negLitMask (n l : ℕ) : Mask := if l % 2 = 0 then (varAt n (l/2)).2 else (varAt n (l/2)).1

theorem varPlus_word {n} (x : Fin n→ℤ) (p : ℤ) (i : Fin n) :
    Has (varAt n i.val).1 (pointWord (x:=x) p) ↔ x i=p := by
  rw [varAt,posMask_get i.isLt,point_digit,tern_hi]
  simp [point_bound]

theorem varMinus_word {n} (x : Fin n→ℤ) {p : ℤ} (hp : 0<p) (i : Fin n) :
    Has (varAt n i.val).2 (pointWord (x:=x) p) ↔ x i= -p := by
  rw [varAt,negMask_get i.isLt,point_digit,tern_lo hp]
  simp [point_bound]

theorem mem_varOpts {n r} (A : Opt) :
    A ∈ (buildEngine n r).varOpts ↔ ∃ i : Fin n, A=varAt n i.val := by
  change A ∈ (List.range n).map (varAt n) ↔ _
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩

theorem posLit_word {n} (x : Fin n→ℤ) {p : ℤ} (hp : 0<p) (l : Lit n) :
    Has (posLitMask n (litCode l)) (pointWord (x:=x) p) ↔ orient l.2 (x l.1)=p := by
  unfold posLitMask
  rw [lit_code_div,lit_code_mod]
  cases e : l.2
  · simpa [orient] using varPlus_word x p l.1
  · rw [if_neg (by decide : true.toNat≠0),varMinus_word x hp]
    simp [orient]
    omega

theorem negLit_word {n} (x : Fin n→ℤ) {p : ℤ} (hp : 0<p) (l : Lit n) :
    Has (negLitMask n (litCode l)) (pointWord (x:=x) p) ↔ orient l.2 (x l.1)= -p := by
  unfold negLitMask
  rw [lit_code_div,lit_code_mod]
  cases e : l.2
  · simpa [orient] using varMinus_word x hp l.1
  · rw [if_neg (by decide : true.toNat≠0),varPlus_word x p]
    simp [orient]

theorem optAt_get {n r i} {c : Triple} (h : (allClauses n r)[i]? = some c) :
    optAt (buildEngine n r) i =
      makeOptions (2^(3^n)-1) (posLitMask n) (negLitMask n) c := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.1 h
  simp only [optAt,buildEngine,buildEngineWith,indexBuild_get _ hi,List.getD_eq_getElem?_getD,h,Option.getD_some]
  congr 1 <;> funext i' <;> simp [posLitMask,negLitMask,varAt]

theorem badAt_get {n r i} {c : Triple} (h : (allClauses n r)[i]? = some c) (w : ℕ) :
    Has (badAt (buildEngine n r) i) w ↔ w < 2^(n-1) ∧ clauseBad w c=true := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.1 h
  simp only [badAt,buildEngine,buildEngineWith,indexBuild_get _ hi,List.getD_eq_getElem?_getD,
    h,Option.getD_some,has_gather]

theorem cover_get {n r} {A : Mask} (h : A ∈ (buildEngine n r).covers) :
    ∃ a < 2^(n-1), ∀ i < (allClauses n r).length,
      Has A i ↔ clauseBad a ((allClauses n r).getD i (0,0,0))=true := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 h
  refine ⟨a,List.mem_range.1 ha,fun i hi=>?_⟩
  simp [Has,pack_bits,List.getElem?_eq_getElem hi,List.getD_eq_getElem?_getD]

theorem bracket_option {n m r i} {C : Formula n m} {a : Fin n}
    (P : Bracket C a) (t : Fin P.k) (c : Fin m)
    (hc : (allClauses n r)[i]? = some (cCode (C c))) :
    Has (reachAt (buildEngine n r) i) (pointWord (x:=P.x t) (P.d t)) ∧
      (P.y t c=P.d t → Has (endAt (buildEngine n r) i).1 (pointWord (x:=P.x t) (P.d t))) ∧
      (P.y t c= -P.d t → Has (endAt (buildEngine n r) i).2 (pointWord (x:=P.x t) (P.d t))) := by
  let L := fun u=>orient (C c u).2 (P.x t (C c u).1)
  have hb (u : Fin 3) := orient_bound (C c u).2 (P.boundX t (C c u).1)
  have hs : L 0+L 1+L 2=P.y t c := by simpa only [L,Fin.sum_univ_three] using P.eqY t c
  simp only [reachAt,endAt,optAt_get hc]
  exact makeOptions_ok _ _ _ _ _ (P.d t) (L 0) (L 1) (L 2) (P.y t c) (P.positive t)
    (hb 0) (hb 1) (hb 2) (P.boundY t c) hs
    ((has_full _ _).2 (point_bound _ _))
    (posLit_word _ (P.positive t) _) (posLit_word _ (P.positive t) _) (posLit_word _ (P.positive t) _)
    (negLit_word _ (P.positive t) _) (negLit_word _ (P.positive t) _) (negLit_word _ (P.positive t) _)

theorem endpoints_of_word {k : ℕ} {d v : Fin k→ℤ} (w : Fin k→ℕ) (pm : Opt)
    (h : bothEnds d v)
    (hp : ∀ t, v t=d t → Has pm.1 (w t))
    (hm : ∀ t, v t= -d t → Has pm.2 (w t)) :
    Endpoint (Set.range w) pm := by
  rcases h with h | h | ⟨⟨t,ht⟩,⟨s,hs⟩⟩
  · exact Or.inl (by rintro _ ⟨t,rfl⟩; exact hp t (h t))
  · exact Or.inr (Or.inl (by rintro _ ⟨t,rfl⟩; exact hm t (h t)))
  · exact Or.inr (Or.inr ⟨⟨w t, ⟨t,rfl⟩,hp t ht⟩,⟨w s,⟨s,rfl⟩,hm s hs⟩⟩)

def rowSet (r : Bool) {n m : ℕ} (C : Formula n m) : Finset ℕ :=
  Finset.univ.image (fun c=>(allClauses n r).idxOf (cCode (C c)))

def Realized (n : ℕ) (r : Bool) (S : Finset ℕ) : Prop :=
  ∃ (m : ℕ) (C : Formula n m) (c₀ : Fin m), CounterSystem C ∧ 0<n ∧
    cCode (C c₀)=core r ∧ (∀ c, c≠c₀ → cCode (C c) ∈ canonicalMixed n r) ∧
    (n=7 → 8 ≤ m) ∧ S=rowSet r C

theorem normal_candidate {n m : ℕ} {C : Formula n m} (F : CounterSystem C)
    (hn : 0<n) (r : Bool) (c₀ : Fin m) (H0 : cCode (C c₀) = core r)
    (Hm : ∀ c, c≠c₀ → cCode (C c) ∈ canonicalMixed n r)
    (hbig : n = 7 → 8 ≤ m) :
    ∃ S : Finset ℕ, Candidate (buildEngine n r) S ∧ 0∈S ∧
      (∀ c, (allClauses n r).idxOf (cCode (C c)) ∈ S) ∧ S=rowSet r C := by
  classical
  let Cs := allClauses n r
  let idx (c : Fin m) : ℕ := Cs.idxOf (cCode (C c))
  have hm (c : Fin m) : cCode (C c) ∈ Cs := by
    by_cases hc : c=c₀
    · subst c
      simpa [Cs,allClauses,core,H0]
    · exact List.mem_cons_of_mem _ (Hm c hc)
  have hib (c : Fin m) : idx c<Cs.length := List.idxOf_lt_length_of_mem (hm c)
  have hh (c : Fin m) : Cs[idx c]? = some (cCode (C c)) := by
    rw [List.getElem?_eq_getElem (hib c),List.getElem_idxOf]
  have hI : Function.Injective idx := by
    intro c c' he
    have ho := hh c
    rw [he,hh] at ho
    have hc : C c=C c' := cCode_inj (Option.some.inj ho.symm)
    by_contra hn
    obtain ⟨B, hB, hP⟩ := F.privateAssign c
    apply hP c' (fun e=>hn e.symm)
    simpa only [← hc] using hB
  let S := Finset.univ.image idx
  have Hidx (i : ℕ) : i∈S ↔ ∃ c : Fin m, idx c=i := by
    simp [S]
  have inS (c : Fin m) : idx c∈S := (Hidx _).2 ⟨c,rfl⟩
  have h0 : idx c₀=0 := by
    change Cs.idxOf (cCode (C c₀))=0
    simp [Cs,allClauses,H0,core]
  refine ⟨S,?_, h0 ▸ inS c₀,inS,rfl⟩
  constructor
  · intro i hi
    obtain ⟨c,rfl⟩ := (Hidx _).1 hi
    exact hib c
  · have count : S.card=m := by
      simp [S,Finset.card_image_of_injective _ hI]
    rw [count]
    change (if n = 7 then (8 : ℕ) else 1) ≤ m
    split
    · exact hbig ‹_›
    · have := c₀.isLt
      omega
  · intro A hA
    obtain ⟨a,_,ha⟩ := cover_get hA
    obtain ⟨c,hc⟩ := F.unsat (bits a n)
    refine ⟨idx c,inS c,(ha (idx c) (hib c)).2 ?_⟩
    change clauseBad a (Cs.getD (idx c) (0,0,0))=true
    rw [List.getD_eq_getElem?_getD,hh c,Option.getD_some]
    exact (clauseBad_code a (C c)).2 hc
  · intro i hi
    obtain ⟨c,rfl⟩ := (Hidx _).1 hi
    obtain ⟨B,hB,hP⟩ := F.privateAssign c
    obtain ⟨a,ha,he⟩ := bits_half hn B
    have he' (z : Fin m) : badClause (bits a n) (C z) ↔ badClause B (C z) := by
      rcases he with e | e
      · simp only [e]
      · rw [e,finite_half_bad]
    refine ⟨a,(has_full _ _).2 ha,(badAt_get (hh c) a).2
      ⟨ha,(clauseBad_code a (C c)).2 ((he' c).2 hB)⟩,?_⟩
    intro j hj hne hz
    obtain ⟨d,rfl⟩ := (Hidx _).1 hj
    have hd : d≠c := fun e=>hne (congrArg idx e)
    exact hP d hd ((he' d).1 ((clauseBad_code _ _).1 ((badAt_get (hh d) a).1 hz).2))
  · intro A hA
    obtain ⟨a,rfl⟩ := (mem_varOpts A).1 hA
    obtain ⟨P⟩ := F.pins a
    let w (t : Fin P.k) := pointWord (x:=P.x t) (P.d t)
    let t₀ : Fin P.k := ⟨0,P.nonempty⟩
    refine ⟨Set.range w,⟨w t₀,⟨t₀,rfl⟩⟩,?_,?_,?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      exact (has_and _ _ _).2 ⟨(has_full _ _).2 (point_bound _ _),
        (varPlus_word _ _ _).2 (P.fixed t)⟩
    · intro i hi
      obtain ⟨c,rfl⟩ := (Hidx _).1 hi
      rintro _ ⟨t,rfl⟩
      exact (bracket_option P t c (hh c)).1
    · intro B hB
      obtain ⟨b,rfl⟩ := (mem_varOpts B).1 hB
      exact endpoints_of_word w _ (P.endsX b)
        (fun t=> (varPlus_word _ _ _).2) (fun t=>(varMinus_word _ (P.positive t) _).2)
    · intro i hi
      obtain ⟨c,rfl⟩ := (Hidx _).1 hi
      exact endpoints_of_word w _ (P.endsY c)
        (fun t=>(bracket_option P t c (hh c)).2.1)
        (fun t=>(bracket_option P t c (hh c)).2.2)

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

open scoped BigOperators

abbrev RawClauses := List (List ℕ)
abbrev RawPoints := List (List (List ℕ))
def rawLit (Cl : RawClauses) (c p : ℕ) := (Cl.getD c []).getD p 0
def rawTruth (A l : ℕ) := A.testBit (l / 2) != (l % 2 == 1)
def rawNAE (Cl : RawClauses) (A c : ℕ) :=
  ¬ (rawTruth A (rawLit Cl c 0) = rawTruth A (rawLit Cl c 1) ∧
    rawTruth A (rawLit Cl c 1) = rawTruth A (rawLit Cl c 2))
def rawPN (Q : RawPoints) (a t : ℕ) := ((Q.getD a []).getD t []).getD 0 0
def rawPU (Q : RawPoints) (a t q : ℕ) := ((Q.getD a []).getD t []).getD (q + 1) 0
def rawTM (Q : RawPoints) (a t l : ℕ) :=
  if l %2=0 then rawPU Q a t (l/2) else 2*rawPN Q a t-rawPU Q a t (l/2)

def rawFormula (n m : ℕ) (Cl : RawClauses)
    (h : ∀ c < m, ∀ p < 3, rawLit Cl c p / 2 < n) : Formula n m :=
  fun c p=> (⟨rawLit Cl c.val p.val / 2,h _ c.isLt _ p.isLt⟩, rawLit Cl c.val p.val % 2 == 1)

def rawPin (n m : ℕ) (Cl : RawClauses) (Q : RawPoints) (a : ℕ) : Prop :=
  0 < (Q.getD a []).length ∧
  (∀ t : ℕ, t < (Q.getD a []).length →
      1 ≤ rawPN Q a t ∧ (∀ q : ℕ, q < n + m → rawPU Q a t q ≤ 2 * rawPN Q a t) ∧
      rawPU Q a t a = 2 * rawPN Q a t ∧
      (∀ c : ℕ, c < m →
        rawTM Q a t (rawLit Cl c 0) + rawTM Q a t (rawLit Cl c 1) +
          rawTM Q a t (rawLit Cl c 2) = rawPU Q a t (n+c)+2*rawPN Q a t)) ∧
  (∀ q : ℕ, q < n + m →
      (∀ t : ℕ, t < (Q.getD a []).length → rawPU Q a t q = 2 * rawPN Q a t) ∨
      (∀ t : ℕ, t < (Q.getD a []).length → rawPU Q a t q = 0) ∨
      ((∃ t : ℕ, t < (Q.getD a []).length ∧ rawPU Q a t q = 2 * rawPN Q a t) ∧
       (∃ t : ℕ, t < (Q.getD a []).length ∧ rawPU Q a t q = 0)))

theorem rawBracket {n m Cl Q} (h : ∀ c < m, ∀ p < 3, rawLit Cl c p / 2 < n)
    (a : Fin n) (H : rawPin n m Cl Q a.val) : Nonempty (Bracket (rawFormula n m Cl h) a) := by
  let k := (Q.getD a.val []).length
  let d (t : Fin k) : ℤ := rawPN Q a.val t.val
  let u (t : Fin k) (q : ℕ) : ℤ := (rawPU Q a.val t.val q : ℤ) - d t
  have hp (t : Fin k) : 0<d t := by
    have hh := (H.2.1 _ t.isLt).1
    dsimp [d]
    omega
  have hB (t : Fin k) (q : ℕ) (hq : q<n+m) : -d t≤u t q ∧ u t q≤d t := by
    have hf := (H.2.1 _ t.isLt).2.1 q hq
    dsimp [u,d]
    omega
  have hplus (t : Fin k) (q : ℕ) (hq : rawPU Q a.val t.val q = 2 * rawPN Q a.val t.val) :
      u t q=d t := by dsimp [u,d]; omega
  have hneg (t : Fin k) (q : ℕ) (hq : rawPU Q a.val t.val q = 0) :
      u t q= -d t := by dsimp [u,d]; omega
  have hy (t : Fin k) (c : Fin m) : -d t≤u t (n+c.val) ∧ u t (n+c.val)≤d t :=
    hB t _ (Nat.add_lt_add_left c.isLt n)
  have hvar (t : Fin k) (v : Fin n) : -d t≤u t v.val ∧ u t v.val≤d t :=
    hB t _ (v.isLt.trans_le (Nat.le_add_right n m))
  have hEnds (q : ℕ) (hq : q<n+m) : bothEnds d (fun t=>u t q) := by
    rcases H.2.2 q hq with h | h | ⟨⟨t,ht,hp⟩,⟨s,hs,hm⟩⟩
    · exact Or.inl (fun t=>hplus t q (h _ t.isLt))
    · exact Or.inr (Or.inl (fun t=>hneg t q (h _ t.isLt)))
    · exact Or.inr (Or.inr ⟨⟨⟨t,ht⟩,hplus ⟨t,ht⟩ q hp⟩,⟨⟨s,hs⟩,hneg ⟨s,hs⟩ q hm⟩⟩)
  refine ⟨⟨k,H.1,d,(fun t v=>u t v.val),(fun t c=>u t (n+c.val)),hp,hvar,hy,
    (fun t=>hplus t _ (H.2.1 _ t.isLt).2.2.1),?_,
    (fun v=>hEnds _ (v.isLt.trans_le (Nat.le_add_right n m))),
    (fun c=>hEnds _ (Nat.add_lt_add_left c.isLt n))⟩⟩
  intro t c
  have hCast (p : Fin 3) :
      (rawTM Q a.val t.val (rawLit Cl c.val p.val) : ℤ) =
        orient (rawFormula n m Cl h c p).2 (u t (rawFormula n m Cl h c p).1.val)+d t := by
    let l := rawLit Cl c.val p.val
    have hl : l/2<n := h _ c.isLt _ p.isLt
    have hu := (H.2.1 _ t.isLt).2.1 (l/2) (hl.trans_le (Nat.le_add_right n m))
    change (rawTM Q a.val t.val l : ℤ) = orient (l %2 == 1) (u t (l/2))+d t
    by_cases he : l %2=0
    · simp [rawTM,he,orient,u]
    · have he' : l %2=1 := by omega
      simp only [rawTM,he',Nat.one_ne_zero,beq_self_eq_true,orient,↓reduceIte,u,d]
      omega
  have Ht := (H.2.1 _ t.isLt).2.2.2 c.val c.isLt
  have Hc := congrArg (fun z : ℕ => (z : ℤ)) Ht
  simp only [Int.natCast_add,Int.natCast_mul] at Hc
  rw [Fin.sum_univ_three]
  have h0 := hCast 0
  have h1 := hCast 1
  have h2 := hCast 2
  change (rawTM Q a.val t.val (rawLit Cl c.val 0) : ℤ) = _ at h0
  change (rawTM Q a.val t.val (rawLit Cl c.val 1) : ℤ) = _ at h1
  change (rawTM Q a.val t.val (rawLit Cl c.val 2) : ℤ) = _ at h2
  rw [h0,h1,h2] at Hc
  dsimp [u,d] at Hc ⊢
  omega

theorem rawCounter (n m : ℕ) (Cl : RawClauses) (GA : List ℕ) (Q : RawPoints)
    (h : ∀ c < m, ∀ p < 3, rawLit Cl c p / 2 < n)
    (hu : ∀ A < 2^n, ∃ c < m, ¬ rawNAE Cl A c)
    (hm : ∀ c < m, ∀ c' < m, c'≠c → rawNAE Cl (GA.getD c 0) c')
    (hp : ∀ a < n, rawPin n m Cl Q a) :
    CounterSystem (rawFormula n m Cl h) := by
  classical
  let C := rawFormula n m Cl h
  have H (A : ℕ) (c : Fin m) : badClause (bits A n) (C c) ↔ ¬ rawNAE Cl A c := by
    rw [bad_triple,rawNAE,not_not]
    rfl
  have unsat (A : Fin n→Bool) : ∃ c, badClause A (C c) := by
    obtain ⟨c,hc,hbad⟩ := hu (writeBits A) (bits_bound A)
    refine ⟨⟨c,hc⟩,?_⟩
    simpa [bits_roundtrip] using (H (writeBits A) ⟨c,hc⟩).2 hbad
  refine ⟨unsat,?_,fun a=>rawBracket h a (hp _ a.isLt)⟩
  intro c
  let x := GA.getD c.val 0
  have good (j : Fin m) (hj : j≠c) : ¬badClause (bits x n) (C j) := by
    have he : j.val≠c.val := fun eq=>hj (Fin.ext eq)
    exact fun bad=>(H x j).1 bad (hm c.val c.isLt j.val j.isLt he)
  obtain ⟨j,hj⟩ := unsat (bits x n)
  have eq : j=c := by by_contra he; exact good j he hj
  exact ⟨bits x n,eq ▸ hj,good⟩

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

abbrev Cut := ℕ × ℕ × Option (List ℕ)

inductive Certificate where
  | badPrivate
  | coveredSmall
  | small
  | trim (xs : List ℕ) (tail : Certificate)
  | noCover (a : ℕ)
  | choose (a c : ℕ) (tail : Certificate)
  | noPin (a : ℕ) (qs steps : List ℕ)
  | cut (qs : List ℕ) (cs : List Cut) (tail : Certificate)
  | cases (a : ℕ) (children : List (ℕ × Certificate))
  | assume (i : ℕ)
  | fail

def masksOf (xs : List ℕ) : Mask := xs.foldl (fun y i=>y ||| 2^i) 0
def queryAt (M : Engine) (P a : ℕ) := (M.covers[a]?.getD 0) &&& P
def optQuery (M : Engine) (P : ℕ) (is : List ℕ) : List Mask :=
  (is.filterMap fun i=>M.covers[i]?).map (fun A=>A &&& P)

def scanMask : ℕ→ℕ→ℕ→List ℕ
  | 0,_,_ => []
  | k+1,b,i =>
    if b=0 then [] else
    let tail := scanMask k (b/2) (i+1)
    if b %2=1 then i::tail else tail

theorem scanMask_eq (n b i : ℕ) :
    scanMask n b i = (members n b).map (fun m=>i+m) := by
  induction n generalizing b i with
  | zero => rfl
  | succ n ih =>
    by_cases hb : b=0
    · subst b
      simp [scanMask,members,testB_eq]
    · have e (j : ℕ) : testB b j.succ = testB (b/2) j := by
        simp [testB_eq,Nat.testBit_succ]
      have ez : testB b 0 = decide (b %2=1) := by simp [testB_eq,Nat.testBit_zero]
      rw [scanMask,if_neg hb,ih]
      unfold members
      rw [List.range_succ_eq_map,List.filter_cons,ez,List.filter_map]
      simp only [Function.comp_def,e,List.map_map,Nat.add_zero]
      split <;> rename_i hh <;> simp [hh,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem scanMask_zero (n b : ℕ) : scanMask n b 0 = members n b := by
  have h := scanMask_eq n b 0
  simp only [Nat.zero_add] at h
  exact h.trans (List.map_id _)

def highBit : ℕ→ℕ→ℕ
  | 0,_ => 0
  | k+1,n =>
    let t := 2^k
    let hi := n/2^t
    if hi=0 then highBit k n else t+highBit k hi

def scatterRemaining (M : Engine) : ℕ→Mask→Mask→Option Mask
  | 0,q,D => if D=0 ∨ q=0 then some D else none
  | k+1,q,D =>
    if D=0 ∨ q=0 then some D else
    let i := highBit 8 q
    scatterRemaining M k (minus q (2^i)) (minus D (reachAt M i))

theorem scatter_excludes (M : Engine) (k q D x j : ℕ) (hq : Has q j)
    (hr : Has (reachAt M j) x) {A : Mask} (h : scatterRemaining M k q D=some A) :
    ¬ Has A x := by
  induction k generalizing q D with
  | zero =>
    simp only [scatterRemaining] at h
    split at h
    · obtain ⟨hD | hq',rfl⟩ := And.intro ‹D=0 ∨ q=0› (Option.some.inj h).symm
      · simpa [hD] using not_has_zero x
      · exact False.elim (has_nonzero hq hq')
    · cases h
  | succ k ih =>
    simp only [scatterRemaining] at h
    split at h
    · obtain hd | hq' := ‹D=0 ∨ q=0›
      · subst D
        have hh : A=0 := (Option.some.inj h).symm
        simpa only [hh] using not_has_zero x
      · exact False.elim (has_nonzero hq hq')
    · let i := highBit 8 q
      by_cases he : i=j
      · have rest_not (s q D : ℕ) (hn : ¬ Has D x) (h' : scatterRemaining M s q D=some A) :
            ¬ Has A x := by
          induction s generalizing q D with
          | zero =>
            simp only [scatterRemaining] at h'
            split at h'
            · have e : D=A := Option.some.inj h'
              rwa [← e]
            · cases h'
          | succ s hs =>
            simp only [scatterRemaining] at h'
            split at h'
            · have e : D=A := Option.some.inj h'
              rwa [← e]
            · exact hs _ _ (fun hh=>hn ((has_minus _ _ _).1 hh).1) h'
        apply rest_not k (minus q (2^i)) (minus D (reachAt M i)) ?_ h
        intro hh
        apply ((has_minus _ _ _).1 hh).2
        simpa only [he] using hr
      · apply ih _ _ ((has_minus _ _ _).2 ⟨hq,fun e=>he ((has_pow _ _).1 e)⟩) h

def clipQuery (M : Engine) (D q : Mask) : Mask :=
  match scatterRemaining M M.cols q D with
  | none => D
  | some rem => minus D rem

theorem has_clipQuery (M : Engine) (D q x : ℕ) :
    Has D x ∧ Has (unionReach M q) x → Has (clipQuery M D q) x := by
  rintro ⟨hd,hq⟩
  unfold clipQuery
  cases he : scatterRemaining M M.cols q D with
  | none => exact hd
  | some r =>
    simp only [has_minus]
    refine ⟨hd,?_⟩
    simp only [unionReach,has_fold_or,not_has_zero,false_or] at hq
    obtain ⟨j,hj,hr⟩ := hq
    exact scatter_excludes _ _ _ _ _ _ ((mem_members _ _ _).1 hj).2 hr he

def focusStart (M : Engine) (R : Mask) (qs : List Mask) : Mask :=
  let rows := scanMask M.cols R 0
  let base := rows.foldl (fun D i=>D &&& reachAt M i) M.fullPoints
  qs.foldl (clipQuery M) base

def focusOpts (M : Engine) (R : Mask) : List Opt :=
  M.varOpts ++ (scanMask M.cols R 0).map (endAt M)

def givenSteps (opts : List Opt) (xs : List ℕ) := xs.filterMap (fun i=>opts[i]?)

def directDomain (M : Engine) (R : Mask) (qs : List Mask) (a : Opt) (steps : List ℕ) : Mask :=
  (givenSteps (focusOpts M R) steps).foldl peelStep (focusStart M R qs &&& a.1)

def noEndpoint (M : Engine) (P R : Mask) (a : ℕ) (qs steps : List ℕ) : Bool :=
  match M.varOpts[a]? with
  | none=>false
  | some A=>directDomain M R (optQuery M P qs) A steps==0

def runSteps (os : List Opt) (s : Option (List ℕ)) (D : Mask) : Mask :=
  match s with
  | none => peel os (os.length+1) D
  | some steps => (givenSteps os steps).foldl peelStep D

def noOptional (M : Engine) (base R : Mask) (c a : ℕ) (steps : Option (List ℕ)) : Bool :=
  match M.varOpts[a]? with
  | none=>false
  | some A=>
    let os := focusOpts M R
    let pr := peel os (os.length+1) (base &&& A.1)
    runSteps (os ++ [endAt M c]) steps (pr &&& reachAt M c)==0

def preMasks (M : Engine) (base R : Mask) : List Mask :=
  let os := focusOpts M R
  M.varOpts.map (fun a=>peel os (os.length+1) (base&&&a.1))

def checkOptional (M : Engine) (ds : List Mask) (os : List Opt) (c a : ℕ) (steps : Option (List ℕ)) : Bool :=
  match ds[a]? with
  | none=>false
  | some d=>d=0 || runSteps (os ++ [endAt M c]) steps (d &&& reachAt M c)==0

theorem steps_zero (os : List Opt) (t : Option (List ℕ)) : runSteps os t 0 = 0 := by
  have fold0 (xs : List Opt) : xs.foldl peelStep 0 = 0 := by
    induction xs with
    | nil => rfl
    | cons o xs ih => simpa [peelStep] using ih
  cases t
  · simp [runSteps,peel,fold0]
  · simp [runSteps,fold0]

theorem checkOptional_eq (M : Engine) (base R : Mask) (c a : ℕ) (t : Option (List ℕ)) :
    checkOptional M (preMasks M base R) (focusOpts M R) c a t = noOptional M base R c a t := by
  simp only [checkOptional,preMasks,noOptional,List.getElem?_map]
  cases M.varOpts[a]? with
  | none => rfl
  | some v =>
    let d := peel (focusOpts M R) ((focusOpts M R).length+1) (base&&&v.1)
    change (decide (d=0) || (runSteps (focusOpts M R ++ [endAt M c]) t (d&&&reachAt M c)==0)) =
      (runSteps (focusOpts M R ++ [endAt M c]) t (d&&&reachAt M c)==0)
    by_cases h : d=0 <;> simp [h,steps_zero]

def erase (P : Mask) (c : ℕ) := minus P (2^c)
def sht (R : Mask) (c : ℕ) := R ||| 2^c

theorem presentMasks (l : List ℕ) (c : ℕ) : Has (masksOf l) c ↔ c ∈ l := by
  simp [masksOf,has_fold_or,not_has_zero,has_pow,eq_comm]

theorem safe_add {M S P R c} (F : Fits M S P R) (hc : c ∈ S) :
    Fits M S P (sht R c) := by
  refine ⟨F.1,fun i hi=>?_⟩
  obtain ⟨hb,hs⟩ := (mem_members _ _ _).1 hi
  rcases (has_or _ _ _).1 hs with hr | he
  · exact F.2 i ((mem_members _ _ _).2 ⟨hb,hr⟩)
  · exact (has_pow _ _).1 he ▸ hc

theorem safe_erase {M S P R c} (F : Fits M S P R) (hc : c ∉ S) :
    Fits M S (erase P c) R := by
  exact ⟨fun i hi=>(has_minus _ _ _).2 ⟨F.1 i hi, fun h=>hc ((has_pow _ _).1 h ▸ hi)⟩,F.2⟩

theorem safe_trim {M S P R} (F : Fits M S P R) (xs : List ℕ)
    (h : ∀ c ∈ xs, c ∉ S) : Fits M S (minus P (masksOf xs)) R := by
  exact ⟨fun i hi=>(has_minus _ _ _).2 ⟨F.1 i hi,fun he=>h i ((presentMasks _ _).1 he) hi⟩,F.2⟩

theorem hit_query {M S P R} (h : Candidate M S) (F : Fits M S P R) {a : ℕ}
    (ha : a < M.covers.length) : Hits S (queryAt M P a) := by
  obtain ⟨i,hi,hq⟩ := h.cover M.covers[a] (List.getElem_mem _)
  refine ⟨i,hi,(has_and _ _ _).2 ⟨?_,F.1 i hi⟩⟩
  simpa [List.getElem?_eq_getElem ha] using hq

theorem hit_optQuery {M S P R} (h : Candidate M S) (F : Fits M S P R) (is : List ℕ) :
    ∀ q ∈ optQuery M P is, Hits S q := by
  intro q hq
  obtain ⟨A,hA,rfl⟩ := List.mem_map.1 hq
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.1 hA
  have hj' : A ∈ M.covers := List.mem_of_getElem? hj
  obtain ⟨c,hc,hq⟩ := h.cover A hj'
  exact ⟨c,hc,(has_and _ _ _).2 ⟨hq,F.1 c hc⟩⟩

theorem foldReach_ok {M S W} {qs : List Mask} (h : Candidate M S)
    (hq : ∀ q ∈ qs, Hits S q) (hr : ∀ i∈S, Within W (reachAt M i))
    {D : Mask} (hn : W.Nonempty) (hb : Within W D) :
    Within W (qs.foldl (clipQuery M) D) := by
  induction qs generalizing D with
  | nil => exact hb
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact ih (fun k hk=>hq k (by simp [hk]))
      (fun x hx=>has_clipQuery _ _ _ _ ⟨hb x hx,reach_for_hit (hq q (by simp)) h.bound hr x hx⟩)

theorem focusStart_ok {M S P R W} (h : Candidate M S) (F : Fits M S P R)
    (qs : List ℕ) (hw : W.Nonempty) (hb : Within W M.fullPoints)
    (hr : ∀ i∈S, Within W (reachAt M i)) : Within W (focusStart M R (optQuery M P qs)) := by
  have hAnd : Within W ((members M.cols R).foldl (fun D i=>D &&& reachAt M i) M.fullPoints) :=
    fun x hx=>(has_fold_and _ _ _ _).2 ⟨hb x hx,fun i hi=>hr i (F.2 i hi) x hx⟩
  simpa only [focusStart,scanMask_zero] using
    foldReach_ok h (hit_optQuery h F qs) hr hw hAnd

theorem steps_mem {opts : List Opt} {xs : List ℕ} {o : Opt} (h : o∈givenSteps opts xs) : o∈opts := by
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.1 h
  exact List.mem_of_getElem? hj

theorem runSteps_ok {W : Set ℕ} {D : Mask} {os : List Opt} (s : Option (List ℕ))
    (hD : Within W D) (ho : ∀ o∈os, Endpoint W o) : Within W (runSteps os s D) := by
  cases s
  · exact peel_ok _ hD ho
  · exact peelRound_ok hD (fun o ho'=>ho o (steps_mem ho'))

theorem noEndpoint_false {M S P R} (h : Candidate M S) (F : Fits M S P R)
    (a : ℕ) (qs steps : List ℕ) : noEndpoint M P R a qs steps ≠ true := by
  unfold noEndpoint
  cases H : M.varOpts[a]? with
  | none => change false≠true; decide
  | some A =>
    intro Ht
    have hz : directDomain M R (optQuery M P qs) A steps=0 := beq_iff_eq.1 Ht
    obtain ⟨W,hw,hb,he,hVar,hClause⟩ := h.pool A (List.mem_of_getElem? H)
    refine within_nonzero hw ?_ hz
    apply peelRound_ok
    · intro j hj
      have he' := (has_and _ _ _).1 (hb j hj)
      refine (has_and _ _ _).2 ⟨?_,he'.2⟩
      exact focusStart_ok h F qs hw (fun x hx=>((has_and _ _ _).1 (hb x hx)).1) he j hj
    · intro B hB
      rcases List.mem_append.1 (steps_mem hB) with hB | hB
      · exact hVar B hB
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hB
        exact hClause i (F.2 i (by simpa [scanMask_zero] using hi))

theorem noOptional_false {M S P R} (h : Candidate M S) (F : Fits M S P R)
    (qs : List ℕ) (c a : ℕ) (steps : Option (List ℕ)) (hc : c ∈ S) :
    noOptional M (focusStart M R (optQuery M P qs)) R c a steps ≠ true := by
  unfold noOptional
  cases H : M.varOpts[a]? with
  | none => change false≠true; decide
  | some A =>
    intro Ht
    let common := focusOpts M R
    let pr := peel common (common.length+1) (focusStart M R (optQuery M P qs) &&& A.1)
    let pt := pr &&& reachAt M c
    have hz : runSteps (common ++ [endAt M c]) steps pt=0 := beq_iff_eq.1 Ht
    obtain ⟨W,hw,hb,hr,hv,he⟩ := h.pool A (List.mem_of_getElem? H)
    have optsGood (pm : Opt) (hm : pm∈common) : Endpoint W pm := by
      rcases List.mem_append.1 hm with hv' | he'
      · exact hv pm hv'
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.1 he'
        exact he i (F.2 i (by simpa [scanMask_zero] using hi))
    refine within_nonzero hw ?_ hz
    apply runSteps_ok
    · intro x hx
      have hpr : Within W pr := by
        apply peel_ok _ ?_ optsGood
        intro y hy
        have h0 := (has_and _ _ _).1 (hb y hy)
        have hb' := focusStart_ok h F qs hw (fun z hz=>((has_and _ _ _).1 (hb z hz)).1) hr y hy
        exact (has_and _ _ _).2 ⟨hb',h0.2⟩
      exact (has_and _ _ _).2 ⟨hpr x hx,hr c hc x hx⟩
    · intro pm hpm
      rcases List.mem_append.1 hpm with hp | hp
      · exact optsGood pm hp
      · have h' : pm=endAt M c := by simpa using hp
        simpa [h'] using he c hc


end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def readBytes : ℕ → ℕ → List ℕ
  | 0, _=>[]
  | n+1,x=>x %256 :: readBytes n (x/256)

def unpack (cs : List (ℕ×ℕ)) : List ℕ :=
  cs.flatMap (fun (n,x)=>readBytes n x)

def undoDeltas (i : ℕ) : List ℕ→List ℕ
  | []=>[]
  | d::ds=>(i+d)::undoDeltas (i+d+1) ds

def takeCuts : List ℕ → List ℕ → List Cut × List ℕ
  | [],xs => ([],xs)
  | c::cols,tag::xs =>
    let a := tag %8
    let steps := if tag < 8 then some [] else if tag < 224 then some [tag/8-1] else none
    let (cs,r) := takeCuts cols xs
    ((c,a,steps)::cs,r)
  | _,_ => ([],[])

structure VerifiedBlock (M : Engine) where
  upper : Mask
  lower : Mask
  impossible : ∀ S, Candidate M S → ¬ Fits M S upper lower

def VerifiedBlock.interval {M : Engine} (p : VerifiedBlock M) : Mask×Mask := (p.upper,p.lower)


end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def lowReverse : ℕ→ℕ→ℕ→ℕ
  | 0,_,r=>r
  | k+1,w,r=>lowReverse k (w/2) (2*r+w %2)

def powerRead (k w : ℕ) : ℕ×ℕ := (w % 2^k, w / 2^k)

def lenBase : List ℕ :=
  [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]

def lenRead (i w : ℕ) : ℕ×ℕ :=
  let k := if i<8 ∨ i=28 then 0 else i/4-1
  let (l,w') := powerRead k w
  (lenBase.getD i 0+l,w')

def distRead (w : ℕ) : ℕ×ℕ :=
  let b := lowReverse 5 w 0
  let k := if b<4 then 0 else b/2-1
  let d := if b<4 then b+1 else (2+b %2)*2^k+1
  let (l,w') := powerRead k (w/32)
  (d+l,w')

def takeRank (a b w : ℕ) : ℕ×ℕ :=
  if w %2=0 then ((w/2)%2^a,w/2^(a+1))
  else if w %4=1 then (2^a+(w/4)%2^b,w/2^(b+2))
  else (2^a+2^b+(w/4)%512,w/2048)

def rankSymbol (table : List ℕ) (a b w : ℕ) : ℕ×ℕ :=
  let (r,w') := takeRank a b w
  (table.getD (r/20) 0 / 2^(9*(r %20)) %512,w')

def words6 : ℕ→List ℕ→List ℕ
  | 0,_=>[]
  | k+1,xs=>(xs.take 6).foldr (fun a b=>a+256*b) 0 :: words6 k (xs.drop 6)

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def imitate (n d source : ℕ) : ℕ :=
  let L := 256^n
  if n≤d then source % L else
  let K := 256^d
  (source * ((K^((n+d-1)/d)-1)/(K-1))) % L

def unrankWordLoop (table : List ℕ) (a b : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,h,_=>h
  | k+1,w,h,base=>
    let (s,w') := rankSymbol table a b w
    if s<256 then unrankWordLoop table a b k w' (h+base*s) (256*base)
    else if s=256 then h else
    let (sz,w'') := lenRead (s-257) w'
    let (d,w''') := distRead w''
    let seg := imitate sz d (h/(base/(256^d)))
    unrankWordLoop table a b k w''' (h+base*seg) (256^sz*base)

def unrankWord (dict : ℕ) (dn : ℕ) (table : List ℕ) (a b len code : ℕ) : List ℕ :=
  let d := 256^dn
  readBytes len (unrankWordLoop table a b (len+1) code dict d / d)

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def hsymbol (T : List ℕ) (chunk w : ℕ) : ℕ×ℕ :=
  let ix := w % 2^chunk
  let v := T.getD (ix/32) 0 / 2^(13*(ix %32)) % 8192
  (v/16,w/2^(v %16))

def hdist (T : List ℕ) (chunk w : ℕ) : ℕ×ℕ :=
  let (b,w') := hsymbol T chunk w
  let k := if b<4 then 0 else b/2-1
  let d := if b<4 then b+1 else (2+b %2)*2^k+1
  let (l,w'') := powerRead k w'
  (d+l,w'')

def huffLoop (table dist : List ℕ) (a b : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,h,_=>h
  | k+1,w,h,base=>
    let (s,w') := hsymbol table a w
    if s<256 then huffLoop table dist a b k w' (h+base*s) (256*base)
    else if s=256 then h else
    let (sz,w'') := lenRead (s-257) w'
    let (d,w''') := hdist dist b w''
    let seg := imitate sz d (h/(base/(256^d)))
    huffLoop table dist a b k w''' (h+base*seg) (256^sz*base)

def unHuff (dict : ℕ) (dn : ℕ) (table dist : List ℕ) (a b len code : ℕ) : List ℕ :=
  let d := 256^dn
  readBytes len (huffLoop table dist a b (len+1) code dict d / d)

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

abbrev Continuation := List ℕ
abbrev CheckNext := Mask → Mask → Continuation → Option Continuation
abbrev AssumeCheck := Mask → Mask → ℕ → Bool

def readSteps : ℕ→ℕ→List ℕ
  | 0,_ => []
  | k+1,v => if v=0 then [] else (v %32-1)::readSteps k (v/32)

abbrev CutGroup := (ℕ × Option (List ℕ) × Bool) × List ℕ

def cutTag (words j : ℕ) : ℕ × Option (List ℕ) :=
  let x := words / 2^(24*j) % 2^24
  if 249≤j then (j-249,none) else (x %8,some (readSteps 4 (x/8)))

def tableCuts (words : ℕ) : List ℕ → Continuation → List Cut × Continuation
  | [],xs => ([],xs)
  | c::cs,j::xs =>
    let (a,s) := cutTag words j
    let (ys,zs) := tableCuts words cs xs
    ((c,a,s)::ys,zs)
  | _,_ => ([],[])

def groupCuts (words : ℕ) : ℕ → Continuation → List CutGroup × Continuation
  | 0,xs => ([],xs)
  | k+1,j::n::xs =>
    let (ls,ys) := groupCuts words k (xs.drop (n %128))
    let (a,ss) := cutTag words j
    (((a,ss,decide (128≤n)),undoDeltas 0 (xs.take (n %128)))::ls,ys)
  | _,_ => ([],[])

def decodeGroups (words q n : ℕ) (xs : List ℕ) : List CutGroup × Continuation :=
  if q≥128 then groupCuts words n xs else
  let cs := undoDeltas 0 (xs.take n)
  let (ys,tail) := if words=0 then takeCuts cs (xs.drop n) else tableCuts words cs (xs.drop n)
  (ys.map (fun u=>((u.2.1,u.2.2,false),[u.1])),tail)

def groupedReach (M : Engine) (xs : List ℕ) : Mask :=
  xs.foldl (fun d c=>d ||| reachAt M c) 0

def groupTrial (M : Engine) (ds : List Mask) (os : List Opt) (u : CutGroup) : Bool :=
  match ds[u.1.1]? with
  | none => false
  | some d => runSteps os u.1.2.1 (d &&& groupedReach M u.2)==0

def groupOK (M : Engine) (ds : List Mask) (os : List Opt) (u : CutGroup) : Bool :=
  if u.1.2.2 then groupTrial M ds os u else
    match ds[u.1.1]? with
    | none => false
    | some d => if d=0 then true else
      u.2.all (fun c=>runSteps (os ++ [endAt M c]) u.1.2.1 (d &&& reachAt M c)==0)

theorem groupOK_single {M : Engine} {ds : List Mask} {os : List Opt} {u : CutGroup}
    (ht : u.1.2.2 ≠ true) (h : groupOK M ds os u=true) {c : ℕ} (hc : c ∈ u.2) :
    checkOptional M ds os c u.1.1 u.1.2.1=true := by
  simp only [groupOK,if_neg ht] at h
  unfold checkOptional
  cases he : ds[u.1.1]? with
  | none => simp [he] at h
  | some d =>
    by_cases hd : d=0
    · simp [hd]
    · have hi : (u.2.all fun c=>runSteps (os ++ [endAt M c]) u.1.2.1 (d &&& reachAt M c)==0)=true := by
        simpa [he,hd] using h
      simpa [hd] using List.all_eq_true.1 hi c hc

theorem groupRefutes {M S P R} (h : Candidate M S) (F : Fits M S P R)
    (qs : List ℕ) (u : CutGroup) (c : ℕ) (hc : c∈u.2) (hs : c∈S)
    (hok : groupTrial M (preMasks M (focusStart M R (optQuery M P qs)) R) (focusOpts M R) u=true) :
    False := by
  unfold groupTrial at hok
  let a := u.1.1
  cases hA : M.varOpts[a]? with
  | none =>
    simp [preMasks,a,hA] at hok
  | some A =>
    let B := focusStart M R (optQuery M P qs)
    let os := focusOpts M R
    let d := peel os (os.length+1) (B&&&A.1)
    have hd : (preMasks M B R)[u.1.1]? = some d := by
      simp [preMasks,a,hA,d,os]
    rw [hd] at hok
    obtain ⟨W,hw,hB,hr,hV,hEnd⟩ := h.pool A (List.mem_of_getElem? hA)
    have endGood (e : Opt) (he : e∈os) : Endpoint W e := by
      obtain hv | hs := List.mem_append.1 he
      · exact hV e hv
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hs
        exact hEnd i (F.2 i (by simpa [scanMask_zero] using hi))
    have hdW : Within W d := by
      apply peel_ok _ ?_ endGood
      intro w hW
      have wh := (has_and _ _ _).1 (hB w hW)
      refine (has_and _ _ _).2 ⟨?_,wh.2⟩
      exact focusStart_ok h F qs hw (fun z hz=>((has_and _ _ _).1 (hB z hz)).1) hr w hW
    refine within_nonzero hw (runSteps_ok _ ?_ endGood) (beq_iff_eq.1 hok)
    intro w hW
    apply (has_and _ _ _).2
    exact ⟨hdW w hW,(has_fold_or _ _ _ _).2 (Or.inr ⟨c,hc,hr c hs w hW⟩)⟩

def streamArms (f : CheckNext) (R : Mask) :
    ℕ → Mask → Continuation → Option (Mask×Continuation)
  | 0,P,xs => some (P,xs)
  | k+1,P,c::xs =>
    match f P (sht R c) xs with
    | some ys => streamArms f R k (erase P c) ys
    | none => none
  | _,_,[] => none

def stream (M : Engine) (cutCodes : ℕ) (assume : AssumeCheck) : ℕ → CheckNext
  | 0,_,_,_ => none
  | k+1,P,R,code =>
    let cont := stream M cutCodes assume k
    match code with
    | 0::xs => if (witnessK M R).contains 0 then some xs else none
    | 1::xs =>
      if (unionBad M R == M.assignAll) && decide ((scanMask M.cols R 0).length<lower M)
      then some xs else none
    | 2::xs => if (scanMask M.cols P 0).length<lower M then some xs else none
    | 3::n::xs =>
      let cs := undoDeltas 0 (xs.take n)
      let V := unionBad M R
      let K := witnessK M R
      if cs.all (fun c=>!(canKeep M R V K c))
      then cont (minus P (masksOf cs)) R (xs.drop n) else none
    | 4::a::xs =>
      if a < M.covers.length ∧ queryAt M P a = 0 then some xs else none
    | 5::a::c::xs =>
      if a < M.covers.length ∧ queryAt M P a = 2^c then cont P (sht R c) xs else none
    | 6::a::n::xs =>
      match xs.drop n with
      | t::ys =>
        if noEndpoint M P R a (xs.take n) (ys.take t) then some (ys.drop t) else none
      | _ => none
    | 7::n::xs =>
      match xs.drop (n %128) with
      | m::ys =>
        let qs := xs.take (n %128)
        let (cs,rest) := decodeGroups cutCodes n m ys
        let base := focusStart M R (optQuery M P qs)
        let ds := preMasks M base R
        let os := focusOpts M R
        if cs.all (groupOK M ds os)
        then cont (minus P (masksOf (cs.flatMap Prod.snd))) R rest else none
      | _ => none
    | 8::a::n::xs =>
      if a<M.covers.length then
        match streamArms cont R n P xs with
        | some (T,ys) => if queryAt M T a=0 then some ys else none
        | none => none
      else none
    | 9::i::xs => if assume P R i then some xs else none
    | _ => none

theorem arms_fits {M S} (f : CheckNext) (R : Mask)
    (hf : ∀ P R xs, Fits M S P R → f P R xs=none)
    (n : ℕ) (P : Mask) (xs : Continuation) (F : Fits M S P R)
    {T : Mask} {ys : Continuation} (h : streamArms f R n P xs=some (T,ys)) :
    Fits M S T R := by
  induction n generalizing P xs with
  | zero =>
    have e : (P,xs)=(T,ys) := Option.some.inj h
    have he : P=T := congrArg Prod.fst e
    exact he ▸ F
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (by simpa [streamArms] using h)
    | cons c zs =>
      by_cases hc : c∈S
      · have hz := hf P (sht R c) zs (safe_add F hc)
        simp [streamArms,hz] at h
      · have hnext := safe_erase F hc
        cases H : f P (sht R c) zs with
        | none => simp [streamArms,H] at h
        | some ws => exact ih _ _ hnext (by simpa [streamArms,H] using h)

theorem stream_sound {M S} (h : Candidate M S) (cutCodes : ℕ) (assume : AssumeCheck)
    (sound : ∀ P R i, Fits M S P R → assume P R i ≠ true) (k : ℕ) (P R : Mask)
    (xs : Continuation) (f : Fits M S P R) :
    stream M cutCodes assume k P R xs=none := by
  induction k generalizing P R xs with
  | zero => rfl
  | succ k ih =>
    have h0 : ¬ (witnessK M R).contains 0 = true := fun hb=>
      private_nonzero h f 0 (List.contains_iff_mem.1 hb) rfl
    have h1 : ¬ ((unionBad M R == M.assignAll) && decide ((scanMask M.cols R 0).length<lower M))=true := by
      intro hh
      obtain ⟨hCover,hn⟩ := Bool.and_eq_true_iff.1 hh
      have hh := Nat.not_lt_of_ge (h.large.trans (covered_card h f (beq_iff_eq.1 hCover)))
      apply hh
      simpa only [scanMask_zero] using (of_decide_eq_true hn)
    have h2 : ¬ (scanMask M.cols P 0).length<lower M := by
      simpa only [scanMask_zero] using Nat.not_lt_of_ge (h.large.trans (bound_card h f))
    have h4 (a : ℕ) (ha : a<M.covers.length) : queryAt M P a ≠ 0 := by
      obtain ⟨i,_,hi⟩ := hit_query h f ha
      exact has_nonzero hi
    have h5 (a c : ℕ) (ha : a<M.covers.length) (he : queryAt M P a=2^c) : c∈S := by
      obtain ⟨i,hi,hq⟩ := hit_query h f ha
      rw [he] at hq
      exact ((has_pow _ _).1 hq).symm ▸ hi
    have h3 (cs : List ℕ)
        (hv : cs.all (fun c=>!(canKeep M R (unionBad M R) (witnessK M R) c))=true) :
        Fits M S (minus P (masksOf cs)) R := by
      apply safe_trim f
      intro c hc hs
      have hh := List.all_eq_true.1 hv c hc
      rw [canKeep_ok h f c hs] at hh
      cases hh
    have h7 (qs : List ℕ) (cs : List CutGroup)
        (hv : cs.all (groupOK M (preMasks M (focusStart M R (optQuery M P qs)) R) (focusOpts M R))=true) :
        Fits M S (minus P (masksOf (cs.flatMap Prod.snd))) R := by
      apply safe_trim f
      intro c hc hs
      obtain ⟨u,hu,hcu⟩ := List.mem_flatMap.1 hc
      have hg := List.all_eq_true.1 hv u hu
      by_cases ht : u.1.2.2=true
      · exact groupRefutes h f qs u c hcu hs (by simpa only [groupOK,if_pos ht] using hg)
      · have hi := groupOK_single ht hg hcu
        rw [checkOptional_eq] at hi
        exact noOptional_false h f qs c u.1.1 u.1.2.1 hs hi
    have h8 (a n : ℕ) (ys : Continuation) (ha : a<M.covers.length)
        {T zs} (hs : streamArms (stream M cutCodes assume k) R n P ys=some (T,zs)) :
        queryAt M T a≠0 := by
      have ok := arms_fits (stream M cutCodes assume k) R ih n P ys f hs
      obtain ⟨i,hi,hit⟩ := hit_query h ok ha
      exact has_nonzero hit
    have h9 (i : ℕ) : assume P R i ≠ true := sound P R i f
    unfold stream
    dsimp only
    split <;> try rfl
    · exact if_neg h0
    · simp [h1]
    · simp [h2]
    · split
      · exact ih _ _ _ (h3 _ ‹_›)
      · rfl
    · exact if_neg (fun hd=>h4 _ hd.1 hd.2)
    · split
      · exact ih _ _ _ (safe_add f (h5 _ _ ‹_ ∧ _›.1 ‹_ ∧ _›.2))
      · rfl
    · split
      · exact if_neg (noEndpoint_false h f _ _ _)
      · rfl
    · split
      · cases hh : decodeGroups _ _ _ _ with
        | mk cs tail =>
          split
          · exact ih _ _ _ (h7 _ _ ‹_›)
          · rfl
      · rfl
    · split
      · split
        · exact if_neg (h8 _ _ _ ‹_› ‹_›)
        · rfl
      · rfl
    · simp [h9]

def streamOK (M : Engine) (cutCodes : ℕ) (deps : List (Mask×Mask)) (P R : Mask) (xs : Continuation) : Bool :=
  (stream M cutCodes (fun Q Z i=>deps[i]?==some (Q,Z)) 120 P R xs).isSome

def sealStream (M : Engine) (cutCodes : ℕ) (P R : Mask) (deps : List (VerifiedBlock M))
    (xs : Continuation) (check : streamOK M cutCodes (deps.map VerifiedBlock.interval) P R xs = true) :
    VerifiedBlock M := by
  refine ⟨P,R,?_⟩
  intro S h f
  have sound : ∀ Q Z (i : ℕ), Fits M S Q Z → ((deps.map VerifiedBlock.interval)[i]?==some (Q,Z))≠true := by
    intro Q Z i hf hh
    have hp := List.mem_of_getElem? (beq_iff_eq.1 hh)
    obtain ⟨b,_,he⟩ := List.mem_map.1 hp
    have hQ : b.upper=Q := congrArg Prod.fst he
    have hR : b.lower=Z := congrArg Prod.snd he
    exact b.impossible S h (hQ.symm ▸ hR.symm ▸ hf)
  unfold streamOK at check
  rw [stream_sound h _ _ sound _ _ _ _ f] at check
  cases check

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def digit8 (p i : ℕ) := p / 8^i % 8
def codeImg (p l : ℕ) := 2 * digit8 p (l/2) + l %2
def clauseImg (p : ℕ) (c : Triple) : Triple :=
  let a := codeImg p c.1
  let b := codeImg p c.2.1
  (min a b,max a b,codeImg p c.2.2)

def permCheck (n p q : ℕ) : Bool :=
  (List.range n).all fun i=> decide (digit8 p i < n) && (digit8 q (digit8 p i) == i)

theorem permCheck_ok {n p q : ℕ} (h : permCheck n p q=true) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (e i).val=digit8 p i.val := by
  have H (i : Fin n) : digit8 p i.val < n ∧ digit8 q (digit8 p i.val)=i.val := by
    have ht := List.all_eq_true.1 h i.val (List.mem_range.2 i.isLt)
    simpa using ht
  let f (i : Fin n) : Fin n := ⟨digit8 p i.val,(H i).1⟩
  have hf : Function.Injective f := by
    intro a b he
    have ha : digit8 p a.val = digit8 p b.val := congrArg Fin.val he
    exact Fin.ext ((H a).2.symm.trans ((congrArg (digit8 q) ha).trans (H b).2))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf),fun _=>rfl⟩

def observed (n : ℕ) (r : Bool) (A : ℕ) := (allClauses n r).filter (clauseBad A)
def probePairs (n : ℕ) (r : Bool) := (observed n r 1).flatMap (fun c=>(observed n r 2).map (fun d=>(c,d)))
def rootMask (n : ℕ) (r : Bool) (c d : Triple) :=
  sht (sht 1 ((allClauses n r).idxOf c)) ((allClauses n r).idxOf d)

def orbitCheck (n : ℕ) (r : Bool) (roots data : List ℕ) : Bool :=
  let rows := probePairs n r
  (rows.length == data.length) &&
    (rows.zip data).all (fun ((c,d),pq)=>
      let p := pq % 8^7
      let q := pq / 8^7
      permCheck n p q && (clauseImg p (core r) == core r) &&
        roots.contains (rootMask n r (clauseImg p c) (clauseImg p d)))

theorem orbitCheck_ok {n : ℕ} {r : Bool} {roots data : List ℕ} (h : orbitCheck n r roots data=true)
    {c d : Triple} (hc : c ∈ observed n r 1) (hd : d ∈ observed n r 2) :
    ∃ (p : ℕ) (e : Equiv.Perm (Fin n)),
      (∀ i, (e i).val=digit8 p i.val) ∧ clauseImg p (core r)=core r ∧
        rootMask n r (clauseImg p c) (clauseImg p d) ∈ roots := by
  have hh := Bool.and_eq_true_iff.1 h
  have hlen : (probePairs n r).length = data.length := beq_iff_eq.1 hh.1
  have hpair : (c,d) ∈ probePairs n r :=
    List.mem_flatMap.2 ⟨c,hc,List.mem_map.2 ⟨d,hd,rfl⟩⟩
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.1 hpair
  have hj : i<data.length := hlen ▸ hi
  let pq := data[i]
  have hz : ((c,d),pq) ∈ (probePairs n r).zip data := by
    have hh : i<((probePairs n r).zip data).length := by simp [hi,hj]
    have hEq' : ((probePairs n r).zip data)[i] = ((c,d),pq) := by
      simp [List.getElem_zip,hEq,pq]
    exact List.mem_iff_getElem.2 ⟨i,hh,hEq'⟩
  have hv := List.all_eq_true.1 hh.2 _ hz
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.1 hv
  obtain ⟨hP,hC⟩ := Bool.and_eq_true_iff.1 h1
  obtain ⟨e,he⟩ := permCheck_ok hP
  exact ⟨_,e,he,beq_iff_eq.1 hC,List.contains_iff_mem.1 h2⟩

theorem imageLit_eq {n p : ℕ} {e : Equiv.Perm (Fin n)} (he : ∀ i, (e i).val=digit8 p i.val)
    (l : Lit n) : codeImg p (litCode l) = litCode (e l.1,l.2) := by
  unfold codeImg
  rw [lit_code_div,lit_code_mod]
  simp [litCode,he]

def relabel {n m : ℕ} (C : Formula n m) (e : Equiv.Perm (Fin n)) : Formula n m :=
  transform C e (fun c=>
    if litCode (e (C c 1).1,(C c 1).2) < litCode (e (C c 0).1,(C c 0).2)
    then Equiv.swap 0 1 else Equiv.refl _) (fun _=>false) (fun _=>false)

theorem relabel_code {n m p : ℕ} (C : Formula n m) (e : Equiv.Perm (Fin n))
    (he : ∀ i, (e i).val=digit8 p i.val) (c : Fin m) :
    cCode (relabel C e c) = clauseImg p (cCode (C c)) := by
  let a := litCode (e (C c 0).1,(C c 0).2)
  let b := litCode (e (C c 1).1,(C c 1).2)
  simp only [cCode,clauseImg,imageLit_eq he]
  by_cases ht : b<a
  · simp [relabel,transform,mappedClause,ht,a,b,Nat.min_eq_right ht.le,Nat.max_eq_left ht.le,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]
  · have ht' : a≤b := Nat.le_of_not_gt ht
    simp [relabel,transform,mappedClause,ht,a,b,Nat.min_eq_left ht',Nat.max_eq_right ht']

theorem mixed_split {n : ℕ} {r : Bool} {x : Triple} (h : x ∈ canonicalMixed n r) :
    ∃ a b c : Fin n, x=(2*a.val,2*b.val,2*c.val+1) ∧
      a.val≤b.val ∧ (a≠b ∨ r=true) ∧ c≠a ∧ c≠b := by
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.1 h
  obtain ⟨b,hb,hh⟩ := List.mem_flatMap.1 hh
  obtain ⟨c,hc,hx⟩ := List.mem_filterMap.1 hh
  simp only [List.mem_range] at ha hb hc
  split at hx
  · rename_i ho
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,(Option.some.inj hx).symm,ho.1,
      ho.2.1.imp_left (fun h' e=>h' (congrArg Fin.val e)),
      fun he=>ho.2.2.1 (congrArg Fin.val he),fun he=>ho.2.2.2 (congrArg Fin.val he)⟩
  · cases hx

theorem imageMixed {r : Bool} {c : Triple} {n p : ℕ} {e : Equiv.Perm (Fin n)}
    (he : ∀ i, (e i).val = digit8 p i.val) (hc : c ∈ canonicalMixed n r) :
    clauseImg p c ∈ canonicalMixed n r := by
  obtain ⟨a,b,z,rfl,_,hr,hza,hzb⟩ := mixed_split hc
  have eq₁ : codeImg p (2*a.val) = 2*(e a).val := by
    have h := imageLit_eq he (a,false)
    simpa [litCode] using h
  have eq₂ : codeImg p (2*b.val) = 2*(e b).val := by
    have h := imageLit_eq he (b,false)
    simpa [litCode] using h
  have eq₃ : codeImg p (2*z.val+1) = 2*(e z).val+1 := by
    have h := imageLit_eq he (z,true)
    simpa [litCode] using h
  have hn (i j : Fin n) (hij : i≠j) : (e i).val ≠ (e j).val :=
    fun h=>hij (e.injective (Fin.ext h))
  unfold clauseImg
  simp only [eq₁,eq₂,eq₃]
  by_cases h : (e a).val ≤ (e b).val
  · rw [Nat.min_eq_left (Nat.mul_le_mul_left 2 h),Nat.max_eq_right (Nat.mul_le_mul_left 2 h)]
    exact mixed_mem (e a).isLt (e b).isLt (e z).isLt h (hr.imp_left (hn _ _)) (hn _ _ hza) (hn _ _ hzb)
  · have h' : (e b).val ≤ (e a).val := by omega
    rw [Nat.min_eq_right (Nat.mul_le_mul_left 2 h'),Nat.max_eq_left (Nat.mul_le_mul_left 2 h')]
    exact mixed_mem (e b).isLt (e a).isLt (e z).isLt h'
      (hr.imp_left (fun e' h'=>hn _ _ e' h'.symm)) (hn _ _ hzb) (hn _ _ hza)

theorem core_only {n m} {C : Formula n m} {r : Bool} {c₀ : Fin m}
    (h0 : cCode (C c₀)=core r) (hm : ∀ c, c≠c₀ → cCode (C c) ∈ canonicalMixed n r)
    (c : Fin m) : cCode (C c) ∈ allClauses n r := by
  by_cases he : c=c₀
  · simp [allClauses,core,he,h0]
  · exact List.mem_cons_of_mem _ (hm c he)

theorem orbit_seeds {n m : ℕ} {C : Formula n m} (hn : 0<n) (h : CounterSystem C)
    (r : Bool) (c₀ : Fin m) (h0 : cCode (C c₀)=core r)
    (hm : ∀ c, c≠c₀ → cCode (C c) ∈ canonicalMixed n r)
    (hm8 : n = 7 → 8 ≤ m) {roots data : List ℕ} (ho : orbitCheck n r roots data=true) :
    ∃ (R : ℕ) (S : Finset ℕ),
      R∈roots ∧ Candidate (buildEngine n r) S ∧ Realized n r S ∧
        Fits (buildEngine n r) S (2^(buildEngine n r).cols-1) R := by
  obtain ⟨c,hc⟩ := h.unsat (bits 1 n)
  obtain ⟨d,hd⟩ := h.unsat (bits 2 n)
  have hc' : cCode (C c) ∈ observed n r 1 :=
    List.mem_filter.2 ⟨core_only h0 hm c,(clauseBad_code _ _).2 hc⟩
  have hd' : cCode (C d) ∈ observed n r 2 :=
    List.mem_filter.2 ⟨core_only h0 hm d,(clauseBad_code _ _).2 hd⟩
  obtain ⟨p,e,he,h_core,h_root⟩ := orbitCheck_ok ho hc' hd'
  let D := relabel C e
  have hD : CounterSystem D := transform_preserves h _ _ _ _
  have h0' : cCode (D c₀)=core r := by rw [show D=relabel C e from rfl,relabel_code C e he,h0,h_core]
  have hm' (j : Fin m) (hj : j≠c₀) : cCode (D j) ∈ canonicalMixed n r := by
    rw [show D=relabel C e from rfl,relabel_code C e he]
    exact imageMixed he (hm j hj)
  obtain ⟨S,hS,hS0,hSI,hEq⟩ := normal_candidate hD hn r c₀ h0' hm' hm8
  let P := 2^(buildEngine n r).cols-1
  refine ⟨_,S,h_root,hS,⟨m,D,c₀,hD,hn,h0',hm',hm8,hEq⟩,?_⟩
  have Root : Fits (buildEngine n r) S P 1 := by
    refine ⟨fun i hi=>(has_full _ _).2 (hS.bound i hi), fun i hi=>?_⟩
    have hb := (mem_members _ _ _).1 hi
    have hp : i=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 hb.2
    simpa [hp] using hS0
  have EqC := relabel_code C e he c
  have EqD := relabel_code C e he d
  change Fits (buildEngine n r) S P (rootMask n r (clauseImg p (cCode (C c))) (clauseImg p (cCode (C d))))
  unfold rootMask
  rw [← EqC,← EqD]
  exact safe_add (safe_add Root (hSI c)) (hSI d)

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

theorem width_if_distinct {n m : ℕ} {C : Formula n m} (c : Fin m)
    (h : cCode (C c)=core false) : 3 ≤ n := by
  have hval : litCode (C c 2)=4 := congrArg (fun t : Triple=>t.2.2) h
  have hh := lit_code_div (C c 2)
  rw [hval] at hh
  have hl := (C c 2).1.isLt
  omega

theorem full_seed {M S} (h : Candidate M S) (h0 : 0∈S) :
    Fits M S (2^M.cols-1) 1 := by
  refine ⟨fun i hi=>(has_full _ _).2 (h.bound i hi),fun i hi=>?_⟩
  have hb := (mem_members _ _ _).1 hi
  have hp : i=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 hb.2
  simpa [hp] using h0

theorem linkedSmall {M : Engine} {n : ℕ} {r : Bool}
    (hM : M=buildEngine n r) (b : VerifiedBlock M)
    (hP : b.upper=2^M.cols-1) (hR : b.lower=1) {S : Finset ℕ}
    (hS : Candidate (buildEngine n r) S) (h0 : 0∈S) : False := by
  have hs : Candidate M S := hM.symm ▸ hS
  apply b.impossible S hs
  rw [hP,hR]
  exact full_seed hs h0

theorem linkedOrbit {M : Engine} {n : ℕ} {r : Bool}
    (hM : M=buildEngine n r) (bs : List (VerifiedBlock M)) (data : List ℕ)
    (hP : (bs.all fun b=>b.upper==2^M.cols-1)=true)
    (hOrbit : orbitCheck n r (bs.map VerifiedBlock.lower) data=true)
    {m : ℕ} {C : Formula n m} (hn : 0<n) (h : CounterSystem C)
    (c₀ : Fin m) (hc : cCode (C c₀)=core r)
    (hm : ∀ c, c≠c₀ → cCode (C c) ∈ canonicalMixed n r) (h8 : n = 7 → 8 ≤ m) : False := by
  obtain ⟨R,S,hR,hS,_,hF⟩ := orbit_seeds hn h r c₀ hc hm h8 hOrbit
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hR
  have hU : b.upper=2^M.cols-1 := beq_iff_eq.1 (List.all_eq_true.1 hP b hb)
  have hs : Candidate M S := hM.symm ▸ hS
  apply b.impossible S hs
  rw [hU]
  simpa only [hM] using hF

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def byteAt (s i : ℕ) := s / 256^i % 256
def tripleAt (n : ℕ) (r : Bool) :=
  indexBuild (allClauses n r).length (fun i=>(allClauses n r).getD i (0,0,0))

def tabCheck (n : ℕ) (r : Bool) (p code : ℕ) : Bool :=
  let C := tripleAt n r
  let l := (allClauses n r).length
  (List.range l).all fun i=>
    let j := byteAt code i
    decide (j < l) &&
      (clauseImg p ((indexGet? C i).getD (0,0,0)) == (indexGet? C j).getD (0,0,0))

structure Rename (n : ℕ) (r : Bool) where
  perm : ℕ
  inv : ℕ
  tab : ℕ
  permutation : permCheck n perm inv=true
  coreFixed : clauseImg perm (core r)=core r
  table : tabCheck n r perm tab=true

theorem idx_image {n : ℕ} {r : Bool} (nd : (allClauses n r).Nodup) (t : Rename n r)
    {c : Triple} (hc : c ∈ allClauses n r) :
    byteAt t.tab ((allClauses n r).idxOf c) =
      (allClauses n r).idxOf (clauseImg t.perm c) := by
  let C := allClauses n r
  let i := C.idxOf c
  let j := byteAt t.tab i
  have hi : i<C.length := List.idxOf_lt_length_of_mem hc
  have ht := Bool.and_eq_true_iff.1 (List.all_eq_true.1 t.table i (List.mem_range.2 hi))
  have hj : j<C.length := of_decide_eq_true ht.1
  have H : clauseImg t.perm c = C[j] := by
    have H' := beq_iff_eq.1 ht.2
    let f (k : ℕ) := C.getD k (0,0,0)
    change clauseImg t.perm ((indexGet? (indexBuild C.length f) i).getD (0,0,0)) =
      (indexGet? (indexBuild C.length f) j).getD (0,0,0) at H'
    have hi' : C.getD i (0,0,0) = c := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_idxOf hc,Option.getD_some]
    have hj' : C.getD j (0,0,0) = C[j] := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    rw [indexBuild_get f hi,indexBuild_get f hj,Option.getD_some,Option.getD_some] at H'
    change clauseImg t.perm (C.getD i (0,0,0)) = C.getD j (0,0,0) at H'
    simpa only [hi',hj'] using H'
  have hm : clauseImg t.perm c ∈ C := H.symm ▸ List.getElem_mem hj
  have hJ : C.idxOf (clauseImg t.perm c)<C.length := List.idxOf_lt_length_of_mem hm
  have he : C[j] = C[C.idxOf (clauseImg t.perm c)] := by rw [List.getElem_idxOf hJ, H]
  exact nd.getElem_inj.1 he

def imMask (l p R : ℕ) : Mask :=
  (scanMask l R 0).foldl (fun v i=>v ||| 2^(byteAt p i)) 0

def movesInto (l p P R Q Z : ℕ) : Bool :=
  ((scanMask l P 0).all (fun i=>testB Q (byteAt p i))) && ((Z &&& imMask l p R)==Z)

theorem moved_fit {n : ℕ} {r : Bool} {M : Engine} (hM : M=buildEngine n r)
    (nd : (allClauses n r).Nodup) (t : Rename n r) {S : Finset ℕ}
    (hs : Candidate M S) (hreal : Realized n r S) {P R Q Z}
    (hf : Fits M S P R) (hm : movesInto M.cols t.tab P R Q Z=true) :
    ∃ T, Candidate M T ∧ Realized n r T ∧ Fits M T Q Z := by
  obtain ⟨m,C,c₀,hC,hn,h0,hcl,hb,hEq⟩ := hreal
  obtain ⟨e,he⟩ := permCheck_ok t.permutation
  let D := relabel C e
  have hD : CounterSystem D := transform_preserves hC _ _ _ _
  have T0 : cCode (D c₀)=core r := by
    rw [show D=relabel C e from rfl,relabel_code C e he,h0,t.coreFixed]
  have T1 (c : Fin m) (hc : c≠c₀) : cCode (D c) ∈ canonicalMixed n r := by
    rw [show D=relabel C e from rfl,relabel_code C e he]
    exact imageMixed he (hcl c hc)
  obtain ⟨T,hT,_,_,hTE⟩ := normal_candidate hD hn r c₀ T0 T1 hb
  have Drow (c : Fin m) :
      byteAt t.tab ((allClauses n r).idxOf (cCode (C c))) =
        (allClauses n r).idxOf (cCode (D c)) := by
    rw [idx_image nd t (core_only h0 hcl c)]
    rw [show D=relabel C e from rfl,relabel_code C e he]
  have fromS (j : ℕ) (hj : j∈T) : ∃ i∈S, byteAt t.tab i=j := by
    rw [hTE,rowSet,Finset.mem_image] at hj
    obtain ⟨c,hc,heq⟩ := hj
    refine ⟨(allClauses n r).idxOf (cCode (C c)),?_,(Drow c).trans heq⟩
    rw [hEq,rowSet,Finset.mem_image]
    exact ⟨c,Finset.mem_univ _,rfl⟩
  have intoT (i : ℕ) (hi : i∈S) : byteAt t.tab i∈T := by
    rw [hEq,rowSet,Finset.mem_image] at hi
    obtain ⟨c,_,rfl⟩ := hi
    rw [Drow c,hTE,rowSet,Finset.mem_image]
    exact ⟨c,Finset.mem_univ _,rfl⟩
  have q := Bool.and_eq_true_iff.1 hm
  refine ⟨T,hM.symm ▸ hT,⟨m,D,c₀,hD,hn,T0,T1,hb,hTE⟩,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := fromS j hj
    have hri : i∈scanMask M.cols P 0 := by
      rw [scanMask_zero,mem_members]
      exact ⟨hs.bound i hi,hf.1 i hi⟩
    simpa only [testB_eq,Has] using List.all_eq_true.1 q.1 i hri
  · intro j hj
    have hJ := (mem_members _ _ _).1 hj
    have heq : (Z &&& imMask M.cols t.tab R) = Z := beq_iff_eq.1 q.2
    have hh : Has (imMask M.cols t.tab R) j := by
      rw [← heq] at hJ
      exact ((has_and _ _ _).1 hJ.2).2
    simp only [imMask,has_fold_or,not_has_zero,false_or,has_pow,scanMask_zero] at hh
    obtain ⟨i,hi,rfl⟩ := hh
    exact intoT i (hf.2 i hi)

structure RealBlock (n : ℕ) (r : Bool) (M : Engine) where
  upper : Mask
  lower : Mask
  impossible : ∀ S, Candidate M S → Realized n r S → ¬ Fits M S upper lower

def liftSimple {n r M} (b : VerifiedBlock M) : RealBlock n r M :=
  ⟨b.upper,b.lower,fun S h _=>b.impossible S h⟩

abbrev Dep (n : ℕ) (r : Bool) (M : Engine) := RealBlock n r M × Option (Rename n r)

def jumpOK {n r M} (ds : List (Dep n r M)) : AssumeCheck :=
  fun P R i=>
    match ds[i]? with
    | none => false
    | some (b,none) => ((P &&& b.upper)==P) && ((b.lower &&& R)==b.lower)
    | some (b,some t) => movesInto M.cols t.tab P R b.upper b.lower

def sealJump {n r} (M : Engine) (hM : M=buildEngine n r) (nd : (allClauses n r).Nodup)
    (cuts P R : ℕ) (ds : List (Dep n r M)) (xs : Continuation)
    (checked : (stream M cuts (jumpOK ds) 120 P R xs).isSome=true) : RealBlock n r M := by
  refine ⟨P,R,?_⟩
  intro S h hreal hf
  have hc (Q Z i : ℕ) (f : Fits M S Q Z) : jumpOK ds Q Z i≠true := by
    unfold jumpOK
    split
    · simp
    · rename_i b he
      intro hh
      obtain ⟨hQ,hR⟩ := Bool.and_eq_true_iff.1 hh
      apply b.impossible S h hreal
      refine ⟨?_,?_⟩
      · intro c hc
        have hb := f.1 c hc
        rw [← beq_iff_eq.1 hQ] at hb
        exact ((has_and _ _ _).1 hb).2
      · intro c hc
        obtain ⟨hb,hs⟩ := (mem_members _ _ _).1 hc
        rw [← beq_iff_eq.1 hR] at hs
        exact f.2 c ((mem_members _ _ _).2 ⟨hb,((has_and _ _ _).1 hs).2⟩)
    · rename_i b t he
      intro hh
      obtain ⟨T,hT,hTR,hF⟩ := moved_fit hM nd t h hreal f hh
      exact b.impossible T hT hTR hF
  rw [stream_sound h cuts _ hc 120 P R xs hf] at checked
  cases checked

theorem finishSmall {n r M} (hM : M=buildEngine n r) (b : RealBlock n r M)
    (hP : b.upper=2^M.cols-1) (hR : b.lower=1) {S : Finset ℕ}
    (hS : Candidate (buildEngine n r) S) (hr : Realized n r S) (h0 : 0∈S) : False := by
  have hs : Candidate M S := hM.symm ▸ hS
  apply b.impossible S hs hr
  rw [hP,hR]
  refine ⟨fun i hi=>(has_full _ _).2 (hs.bound i hi),fun i hi=>?_⟩
  have hh := (mem_members _ _ _).1 hi
  have hi0 : i=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 hh.2
  exact hi0 ▸ h0

theorem finishOrbit {n r M} (hM : M=buildEngine n r) (bs : List (RealBlock n r M)) (data : List ℕ)
    (hP : (bs.all fun b=>b.upper==2^M.cols-1)=true)
    (hOrbit : orbitCheck n r (bs.map RealBlock.lower) data=true)
    {m : ℕ} {C : Formula n m} (hn : 0<n) (h : CounterSystem C)
    (c₀ : Fin m) (hc : cCode (C c₀)=core r)
    (hm : ∀ c, c≠c₀ → cCode (C c) ∈ canonicalMixed n r) (h8 : n = 7 → 8 ≤ m) : False := by
  obtain ⟨R,S,hR,hS,hr,hF⟩ := orbit_seeds hn h r c₀ hc hm h8 hOrbit
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hR
  have hU : b.upper=2^M.cols-1 := beq_iff_eq.1 (List.all_eq_true.1 hP b hb)
  apply b.impossible S (hM.symm ▸ hS) hr
  rw [hU]
  simpa only [hM] using hF

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def b3w:ℕ:=0x8000000
def t3w (a b c:ℕ):=a+b3w*(b+b3w*c)
def u3w (a:ℕ):=a*(1+b3w+b3w*b3w)
def b4w:ℕ:=0x200000000000000000000
def t4w (a b c:ℕ):=a+b4w*(b+b4w*c)
def u4w (a:ℕ):=a*(1+b4w+b4w*b4w)
def b5w:ℕ:=0x8000000000000000000000000000000000000000000000000000000000000
def t5w (a b c:ℕ):=a+b5w*(b+b5w*c)
def u5w (a:ℕ):=a*(1+b5w+b5w*b5w)
def b6w:ℕ:=0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def t6w (a b c:ℕ):=a+b6w*(b+b6w*c)
def u6w (a:ℕ):=a*(1+b6w+b6w*b6w)
def w0:=u3w 0x7ffffff
def w1:=u3w 0x17dfdf4
def w2:=u3w 0x1516100
def w3:=u3w 0x43454
def w4:=u3w 0x7d1fc5f
def w5:=u3w 0x4016054
def w6:=u3w 0x1503401
def w7:=t3w 0x17cbe5f 0x3f9fcfe 0x7d3e9f4
def w8:=t3w 0x150a854 0x2c160b0 0x4020100
def w9:=t3w 0x40201 0x68341a 0x150a854
def wa:=u3w 0x7677737
def wb:=u3w 0x4446404
def wc:=u3w 0x1013111
def wd:=t3w 0x125b7ff 0x36fffb6 0x7ff6d24
def we:=t3w 0x1252524 0x24b6c00 0x4900000
def wf:=t3w 0x49 0x1b692 0x1252524
def wg:=t3w 0x4de6f37 0x6ef77bb 0x767b3d9
def wh:=t3w 0x100804 0xc86432 0x4462311
def wi:=t3w 0x4462311 0x2613098 0x1008040
def wj:=t3w 0x4936dff 0x6dbfedb 0x7fdb649
def wk:=t3w 0x124 0x36c92 0x4912449
def wl:=t3w 0x4912449 0x249b600 0x1240000
def wm:=u3w 0x4df77d9
def wn:=u3w 0x4453040
def wo:=u3w 0x106511
def wp:=t3w 0x1c7fff 0xfffff8 0x7fff1c0
def wq:=t3w 0x1c71c0 0xe3f000 0x7000000
def wr:=t3w 0x7 0x7e38 0x1c71c0
def ws:=t3w 0x767b3d9 0x6ef77bb 0x4de6f37
def wt:=t3w 0x1008040 0x2613098 0x4462311
def wu:=t3w 0x4462311 0xc86432 0x100804
def wv:=t3w 0x703f1ff 0x7e3fe3f 0x7fc7e07
def ww:=t3w 0x1c0 0x3f038 0x7007007
def wx:=t3w 0x7007007 0xe07e00 0x1c0000
def wy:=t3w 0x7fdb649 0x6dbfedb 0x4936dff
def wz:=t3w 0x1240000 0x249b600 0x4912449
def w10:=t3w 0x4912449 0x36c92 0x124
def w11:=t3w 0x7fc7e07 0x7e3fe3f 0x703f1ff
def w12:=t3w 0x1c0000 0xe07e00 0x7007007
def w13:=t3w 0x7007007 0x3f038 0x1c0
def w14:=u3w 0x4924924
def w15:=u3w 0x1249249
def w16:=u3w 0x70381c0
def w17:=u3w 0x1c0e07
def w18:=u3w 0x7fc0000
def w19:=u3w 0x1ff
def w1a:=t3w 0 0 0x7ffffff
def w1b:=t3w 0x7ffffff 0 0
def w1c:=u3w 0x359acd6
def w1d:=u3w 0x2512894
def w1e:=u3w 0x148a452
def w1f:=u3w 0x64f2793
def w1g:=u3w 0x44a2512
def w1h:=u3w 0x2452291
def w1i:=u3w 0x6d924db
def w1j:=u3w 0x4912492
def w1k:=u3w 0x2492449
def w1l:=t3w 0x36db6db 0x2492492 0x6db6db6
def w1m:=t3w 0x2492492 0x2492492 0x4924924
def w1n:=t3w 0x1249249 0x2492492 0x2492492
def w1o:=u3w 0x4e67339
def w1p:=u3w 0x4623118
def w1q:=u3w 0xc46231
def w1r:=u3w 0x7e0703f
def w1s:=u3w 0x7007038
def w1t:=u3w 0xe07007
def w1u:=t3w 0xfc7e3f 0xe07038 0x7e3f1f8
def w1v:=t3w 0xe07038 0xe07038 0x70381c0
def w1w:=t3w 0x1c0e07 0xe07038 0xe07038
def w1x:=u3w 0x493fe49
def w1y:=u3w 0x491b600
def w1z:=u3w 0x36c49
def w20:=u3w 0x703fe07
def w21:=u3w 0x7007e00
def w22:=u3w 0x3f007
def w23:=t3w 0x3ffff 0x3fe00 0x7fffe00
def w24:=t3w 0x3fe00 0x3fe00 0x7fc0000
def w25:=t3w 0x1ff 0x3fe00 0x3fe00
def w26:=t3w 0x1249249 0x7ffffff 0x4924924
def w27:=t3w 0 0x36db6db 0x4924924
def w28:=t3w 0x1249249 0x6db6db6 0
def w29:=t3w 0x1c0e07 0x7ffffff 0x70381c0
def w2a:=t3w 0 0xfc7e3f 0x70381c0
def w2b:=t3w 0x1c0e07 0x7e3f1f8 0
def w2c:=t3w 0x1ff 0x7ffffff 0x7fc0000
def w2d:=t3w 0 0x3ffff 0x7fc0000
def w2e:=t3w 0x1ff 0x7fffe00 0
def w2f:=u4w w0
def w2g:=u4w w1
def w2h:=u4w w2
def w2i:=u4w w3
def w2j:=u4w w4
def w2k:=u4w w5
def w2l:=u4w w6
def w2m:=u4w w7
def w2n:=u4w w8
def w2o:=u4w w9
def w2p:=u3w 0x17cbe5f
def w2q:=u3w 0x3f9fcfe
def w2r:=u3w 0x7d3e9f4
def w2s:=t4w w2p w2q w2r
def w2t:=u3w 0x150a854
def w2u:=u3w 0x2c160b0
def w2v:=u3w 0x4020100
def w2w:=t4w w2t w2u w2v
def w2x:=u3w 0x40201
def w2y:=u3w 0x68341a
def w2z:=t4w w2x w2y w2t
def w30:=u4w wa
def w31:=u4w wb
def w32:=u4w wc
def w33:=u4w wd
def w34:=u4w we
def w35:=u4w wf
def w36:=u3w 0x125b7ff
def w37:=u3w 0x36fffb6
def w38:=u3w 0x7ff6d24
def w39:=t4w w36 w37 w38
def w3a:=u3w 0x1252524
def w3b:=u3w 0x24b6c00
def w3c:=u3w 0x4900000
def w3d:=t4w w3a w3b w3c
def w3e:=u3w 0x49
def w3f:=u3w 0x1b692
def w3g:=t4w w3e w3f w3a
def w3h:=u4w wg
def w3i:=u4w wh
def w3j:=u4w wi
def w3k:=u4w wj
def w3l:=u4w wk
def w3m:=u4w wl
def w3n:=t3w 0x7ffffff 0x36db6db 0x1249249
def w3o:=t3w 0x6db6db6 0x7ffffff 0x36db6db
def w3p:=t3w 0x4924924 0x6db6db6 0x7ffffff
def w3q:=t4w w3n w3o w3p
def w3r:=t3w 0x4924924 0x2492492 0x1249249
def w3s:=t3w 0 0x6db6db6 0x2492492
def w3t:=t3w 0 0 0x4924924
def w3u:=t4w w3r w3s w3t
def w3v:=t3w 0x1249249 0 0
def w3w:=t3w 0x2492492 0x36db6db 0
def w3x:=t4w w3v w3w w3r
def w3y:=u3w 0x4de6f37
def w3z:=u3w 0x6ef77bb
def w40:=u3w 0x767b3d9
def w41:=t4w w3y w3z w40
def w42:=u3w 0x100804
def w43:=u3w 0xc86432
def w44:=u3w 0x4462311
def w45:=t4w w42 w43 w44
def w46:=u3w 0x2613098
def w47:=u3w 0x1008040
def w48:=t4w w44 w46 w47
def w49:=u3w 0x4936dff
def w4a:=u3w 0x6dbfedb
def w4b:=u3w 0x7fdb649
def w4c:=t4w w49 w4a w4b
def w4d:=u3w 0x124
def w4e:=u3w 0x36c92
def w4f:=u3w 0x4912449
def w4g:=t4w w4d w4e w4f
def w4h:=u3w 0x249b600
def w4i:=u3w 0x1240000
def w4j:=t4w w4f w4h w4i
def w4k:=t3w 0x7ffffff 0x6db6db6 0x4924924
def w4l:=t3w 0x36db6db 0x7ffffff 0x6db6db6
def w4m:=t3w 0x1249249 0x36db6db 0x7ffffff
def w4n:=t4w w4k w4l w4m
def w4o:=t3w 0x4924924 0 0
def w4p:=t3w 0x2492492 0x6db6db6 0
def w4q:=t3w 0x1249249 0x2492492 0x4924924
def w4r:=t4w w4o w4p w4q
def w4s:=t3w 0 0x36db6db 0x2492492
def w4t:=t3w 0 0 0x1249249
def w4u:=t4w w4q w4s w4t
def w4v:=u4w wm
def w4w:=u4w wn
def w4x:=u4w wo
def w4y:=u4w wp
def w4z:=u4w wq
def w50:=u4w wr
def w51:=u3w 0x1c7fff
def w52:=u3w 0xfffff8
def w53:=u3w 0x7fff1c0
def w54:=t4w w51 w52 w53
def w55:=u3w 0x1c71c0
def w56:=u3w 0xe3f000
def w57:=u3w 0x7000000
def w58:=t4w w55 w56 w57
def w59:=u3w 0x7
def w5a:=u3w 0x7e38
def w5b:=t4w w59 w5a w55
def w5c:=u4w ws
def w5d:=u4w wt
def w5e:=u4w wu
def w5f:=u4w wv
def w5g:=u4w ww
def w5h:=u4w wx
def w5i:=t3w 0x7ffffff 0xfc7e3f 0x1c0e07
def w5j:=t3w 0x7e3f1f8 0x7ffffff 0xfc7e3f
def w5k:=t3w 0x70381c0 0x7e3f1f8 0x7ffffff
def w5l:=t4w w5i w5j w5k
def w5m:=t3w 0x70381c0 0xe07038 0x1c0e07
def w5n:=t3w 0 0x7e3f1f8 0xe07038
def w5o:=t3w 0 0 0x70381c0
def w5p:=t4w w5m w5n w5o
def w5q:=t3w 0x1c0e07 0 0
def w5r:=t3w 0xe07038 0xfc7e3f 0
def w5s:=t4w w5q w5r w5m
def w5t:=t4w w40 w3z w3y
def w5u:=t4w w47 w46 w44
def w5v:=t4w w44 w43 w42
def w5w:=u3w 0x703f1ff
def w5x:=u3w 0x7e3fe3f
def w5y:=u3w 0x7fc7e07
def w5z:=t4w w5w w5x w5y
def w60:=u3w 0x1c0
def w61:=u3w 0x3f038
def w62:=u3w 0x7007007
def w63:=t4w w60 w61 w62
def w64:=u3w 0xe07e00
def w65:=u3w 0x1c0000
def w66:=t4w w62 w64 w65
def w67:=t3w 0x7ffffff 0x7e3f1f8 0x70381c0
def w68:=t3w 0xfc7e3f 0x7ffffff 0x7e3f1f8
def w69:=t3w 0x1c0e07 0xfc7e3f 0x7ffffff
def w6a:=t4w w67 w68 w69
def w6b:=t3w 0x70381c0 0 0
def w6c:=t3w 0xe07038 0x7e3f1f8 0
def w6d:=t3w 0x1c0e07 0xe07038 0x70381c0
def w6e:=t4w w6b w6c w6d
def w6f:=t3w 0 0xfc7e3f 0xe07038
def w6g:=t3w 0 0 0x1c0e07
def w6h:=t4w w6d w6f w6g
def w6i:=u4w wy
def w6j:=u4w wz
def w6k:=u4w w10
def w6l:=u4w w11
def w6m:=u4w w12
def w6n:=u4w w13
def w6o:=t3w 0x7ffffff 0x3ffff 0x1ff
def w6p:=t3w 0x7fffe00 0x7ffffff 0x3ffff
def w6q:=t3w 0x7fc0000 0x7fffe00 0x7ffffff
def w6r:=t4w w6o w6p w6q
def w6s:=t3w 0x7fc0000 0x3fe00 0x1ff
def w6t:=t3w 0 0x7fffe00 0x3fe00
def w6u:=t3w 0 0 0x7fc0000
def w6v:=t4w w6s w6t w6u
def w6w:=t3w 0x1ff 0 0
def w6x:=t3w 0x3fe00 0x3ffff 0
def w6y:=t4w w6w w6x w6s
def w6z:=t4w w4b w4a w49
def w70:=t4w w4i w4h w4f
def w71:=t4w w4f w4e w4d
def w72:=t4w w5y w5x w5w
def w73:=t4w w65 w64 w62
def w74:=t4w w62 w61 w60
def w75:=t3w 0x7ffffff 0x7fffe00 0x7fc0000
def w76:=t3w 0x3ffff 0x7ffffff 0x7fffe00
def w77:=t3w 0x1ff 0x3ffff 0x7ffffff
def w78:=t4w w75 w76 w77
def w79:=t3w 0x7fc0000 0 0
def w7a:=t3w 0x3fe00 0x7fffe00 0
def w7b:=t3w 0x1ff 0x3fe00 0x7fc0000
def w7c:=t4w w79 w7a w7b
def w7d:=t3w 0 0x3ffff 0x3fe00
def w7e:=t3w 0 0 0x1ff
def w7f:=t4w w7b w7d w7e
def w7g:=t4w w4m w4l w4k
def w7h:=t4w w4t w4s w4q
def w7i:=t4w w4q w4p w4o
def w7j:=t4w w69 w68 w67
def w7k:=t4w w6g w6f w6d
def w7l:=t4w w6d w6c w6b
def w7m:=t4w w77 w76 w75
def w7n:=t4w w7e w7d w7b
def w7o:=t4w w7b w7a w79
def w7p:=u4w w14
def w7q:=u4w w15
def w7r:=u4w w16
def w7s:=u4w w17
def w7t:=u4w w18
def w7u:=u4w w19
def w7v:=u4w w1a
def w7w:=u4w w1b
def w7x:=t4w 0 0 w0
def w7y:=t4w w0 0 0
def w7z:=u4w w1c
def w80:=u4w w1d
def w81:=u4w w1e
def w82:=u4w w1f
def w83:=u4w w1g
def w84:=u4w w1h
def w85:=u4w w1i
def w86:=u4w w1j
def w87:=u4w w1k
def w88:=u4w w1l
def w89:=u4w w1m
def w8a:=u4w w1n
def w8b:=u3w 0x36db6db
def w8c:=u3w 0x2492492
def w8d:=u3w 0x6db6db6
def w8e:=t4w w8b w8c w8d
def w8f:=t4w w8c w8c w14
def w8g:=t4w w15 w8c w8c
def w8h:=u4w w1o
def w8i:=u4w w1p
def w8j:=u4w w1q
def w8k:=u4w w1r
def w8l:=u4w w1s
def w8m:=u4w w1t
def w8n:=u4w w1u
def w8o:=u4w w1v
def w8p:=u4w w1w
def w8q:=u3w 0xfc7e3f
def w8r:=u3w 0xe07038
def w8s:=u3w 0x7e3f1f8
def w8t:=t4w w8q w8r w8s
def w8u:=t4w w8r w8r w16
def w8v:=t4w w17 w8r w8r
def w8w:=u4w w1x
def w8x:=u4w w1y
def w8y:=u4w w1z
def w8z:=u4w w20
def w90:=u4w w21
def w91:=u4w w22
def w92:=u4w w23
def w93:=u4w w24
def w94:=u4w w25
def w95:=u3w 0x3ffff
def w96:=u3w 0x3fe00
def w97:=u3w 0x7fffe00
def w98:=t4w w95 w96 w97
def w99:=t4w w96 w96 w18
def w9a:=t4w w19 w96 w96
def w9b:=u4w w26
def w9c:=u4w w27
def w9d:=u4w w28
def w9e:=u4w w29
def w9f:=u4w w2a
def w9g:=u4w w2b
def w9h:=u4w w2c
def w9i:=u4w w2d
def w9j:=u4w w2e
def w9k:=t3w 0x7ffffff 0x7ffffff 0
def w9l:=t3w 0 0x7ffffff 0
def w9m:=t3w 0 0x7ffffff 0x7ffffff
def w9n:=t4w w9k w9l w9m
def w9o:=t4w w9l w9l w1a
def w9p:=t4w w1b w9l w9l
def w9q:=t4w w15 w0 w14
def w9r:=t4w 0 w8b w14
def w9s:=t4w w15 w8d 0
def w9t:=t4w w17 w0 w16
def w9u:=t4w 0 w8q w16
def w9v:=t4w w17 w8s 0
def w9w:=t4w w19 w0 w18
def w9x:=t4w 0 w95 w18
def w9y:=t4w w19 w97 0
def w9z:=t4w w1b w0 w1a
def wa0:=t4w 0 w9k w1a
def wa1:=t4w w1b w9m 0
def wa2:=u5w w2f
def wa3:=u5w w2g
def wa4:=u5w w2h
def wa5:=u5w w2i
def wa6:=u5w w2j
def wa7:=u5w w2k
def wa8:=u5w w2l
def wa9:=u5w w2m
def waa:=u5w w2n
def wab:=u5w w2o
def wac:=u5w w2s
def wad:=u5w w2w
def wae:=u5w w2z
def waf:=u4w w2p
def wag:=u4w w2q
def wah:=u4w w2r
def wai:=t5w waf wag wah
def waj:=u4w w2t
def wak:=u4w w2u
def wal:=u4w w2v
def wam:=t5w waj wak wal
def wan:=u4w w2x
def wao:=u4w w2y
def wap:=t5w wan wao waj
def waq:=u5w w30
def war:=u5w w31
def was:=u5w w32
def wat:=u5w w33
def wau:=u5w w34
def wav:=u5w w35
def waw:=u5w w39
def wax:=u5w w3d
def way:=u5w w3g
def waz:=u4w w36
def wb0:=u4w w37
def wb1:=u4w w38
def wb2:=t5w waz wb0 wb1
def wb3:=u4w w3a
def wb4:=u4w w3b
def wb5:=u4w w3c
def wb6:=t5w wb3 wb4 wb5
def wb7:=u4w w3e
def wb8:=u4w w3f
def wb9:=t5w wb7 wb8 wb3
def wba:=u5w w3h
def wbb:=u5w w3i
def wbc:=u5w w3j
def wbd:=u5w w3k
def wbe:=u5w w3l
def wbf:=u5w w3m
def wbg:=u5w w3q
def wbh:=u5w w3u
def wbi:=u5w w3x
def wbj:=u4w w3n
def wbk:=u4w w3o
def wbl:=u4w w3p
def wbm:=t5w wbj wbk wbl
def wbn:=u4w w3r
def wbo:=u4w w3s
def wbp:=u4w w3t
def wbq:=t5w wbn wbo wbp
def wbr:=u4w w3v
def wbs:=u4w w3w
def wbt:=t5w wbr wbs wbn
def wbu:=u5w w41
def wbv:=u5w w45
def wbw:=u5w w48
def wbx:=u5w w4c
def wby:=u5w w4g
def wbz:=u5w w4j
def wc0:=u5w w4n
def wc1:=u5w w4r
def wc2:=u5w w4u
def wc3:=t4w w0 w8b w15
def wc4:=t4w w8d w0 w8b
def wc5:=t4w w14 w8d w0
def wc6:=t5w wc3 wc4 wc5
def wc7:=t4w w14 w8c w15
def wc8:=t4w 0 w8d w8c
def wc9:=t4w 0 0 w14
def wca:=t5w wc7 wc8 wc9
def wcb:=t4w w15 0 0
def wcc:=t4w w8c w8b 0
def wcd:=t5w wcb wcc wc7
def wce:=u4w w3y
def wcf:=u4w w3z
def wcg:=u4w w40
def wch:=t5w wce wcf wcg
def wci:=u4w w42
def wcj:=u4w w43
def wck:=u4w w44
def wcl:=t5w wci wcj wck
def wcm:=u4w w46
def wcn:=u4w w47
def wco:=t5w wck wcm wcn
def wcp:=u4w w49
def wcq:=u4w w4a
def wcr:=u4w w4b
def wcs:=t5w wcp wcq wcr
def wct:=u4w w4d
def wcu:=u4w w4e
def wcv:=u4w w4f
def wcw:=t5w wct wcu wcv
def wcx:=u4w w4h
def wcy:=u4w w4i
def wcz:=t5w wcv wcx wcy
def wd0:=u4w w4k
def wd1:=u4w w4l
def wd2:=u4w w4m
def wd3:=t5w wd0 wd1 wd2
def wd4:=u4w w4o
def wd5:=u4w w4p
def wd6:=u4w w4q
def wd7:=t5w wd4 wd5 wd6
def wd8:=u4w w4s
def wd9:=u4w w4t
def wda:=t5w wd6 wd8 wd9
def wdb:=t4w w0 w8d w14
def wdc:=t4w w8b w0 w8d
def wdd:=t4w w15 w8b w0
def wde:=t5w wdb wdc wdd
def wdf:=t4w w14 0 0
def wdg:=t4w w8c w8d 0
def wdh:=t4w w15 w8c w14
def wdi:=t5w wdf wdg wdh
def wdj:=t4w 0 w8b w8c
def wdk:=t4w 0 0 w15
def wdl:=t5w wdh wdj wdk
def wdm:=u5w w4v
def wdn:=u5w w4w
def wdo:=u5w w4x
def wdp:=u5w w4y
def wdq:=u5w w4z
def wdr:=u5w w50
def wds:=u5w w54
def wdt:=u5w w58
def wdu:=u5w w5b
def wdv:=u4w w51
def wdw:=u4w w52
def wdx:=u4w w53
def wdy:=t5w wdv wdw wdx
def wdz:=u4w w55
def we0:=u4w w56
def we1:=u4w w57
def we2:=t5w wdz we0 we1
def we3:=u4w w59
def we4:=u4w w5a
def we5:=t5w we3 we4 wdz
def we6:=u5w w5c
def we7:=u5w w5d
def we8:=u5w w5e
def we9:=u5w w5f
def wea:=u5w w5g
def web:=u5w w5h
def wec:=u5w w5l
def wed:=u5w w5p
def wee:=u5w w5s
def wef:=u4w w5i
def weg:=u4w w5j
def weh:=u4w w5k
def wei:=t5w wef weg weh
def wej:=u4w w5m
def wek:=u4w w5n
def wel:=u4w w5o
def wem:=t5w wej wek wel
def wen:=u4w w5q
def weo:=u4w w5r
def wep:=t5w wen weo wej
def weq:=u5w w5t
def wer:=u5w w5u
def wes:=u5w w5v
def wet:=u5w w5z
def weu:=u5w w63
def wev:=u5w w66
def wew:=u5w w6a
def wex:=u5w w6e
def wey:=u5w w6h
def wez:=t4w w0 w8q w17
def wf0:=t4w w8s w0 w8q
def wf1:=t4w w16 w8s w0
def wf2:=t5w wez wf0 wf1
def wf3:=t4w w16 w8r w17
def wf4:=t4w 0 w8s w8r
def wf5:=t4w 0 0 w16
def wf6:=t5w wf3 wf4 wf5
def wf7:=t4w w17 0 0
def wf8:=t4w w8r w8q 0
def wf9:=t5w wf7 wf8 wf3
def wfa:=t5w wcg wcf wce
def wfb:=t5w wcn wcm wck
def wfc:=t5w wck wcj wci
def wfd:=u4w w5w
def wfe:=u4w w5x
def wff:=u4w w5y
def wfg:=t5w wfd wfe wff
def wfh:=u4w w60
def wfi:=u4w w61
def wfj:=u4w w62
def wfk:=t5w wfh wfi wfj
def wfl:=u4w w64
def wfm:=u4w w65
def wfn:=t5w wfj wfl wfm
def wfo:=u4w w67
def wfp:=u4w w68
def wfq:=u4w w69
def wfr:=t5w wfo wfp wfq
def wfs:=u4w w6b
def wft:=u4w w6c
def wfu:=u4w w6d
def wfv:=t5w wfs wft wfu
def wfw:=u4w w6f
def wfx:=u4w w6g
def wfy:=t5w wfu wfw wfx
def wfz:=t4w w0 w8s w16
def wg0:=t4w w8q w0 w8s
def wg1:=t4w w17 w8q w0
def wg2:=t5w wfz wg0 wg1
def wg3:=t4w w16 0 0
def wg4:=t4w w8r w8s 0
def wg5:=t4w w17 w8r w16
def wg6:=t5w wg3 wg4 wg5
def wg7:=t4w 0 w8q w8r
def wg8:=t4w 0 0 w17
def wg9:=t5w wg5 wg7 wg8
def wga:=u5w w6i
def wgb:=u5w w6j
def wgc:=u5w w6k
def wgd:=u5w w6l
def wge:=u5w w6m
def wgf:=u5w w6n
def wgg:=u5w w6r
def wgh:=u5w w6v
def wgi:=u5w w6y
def wgj:=u4w w6o
def wgk:=u4w w6p
def wgl:=u4w w6q
def wgm:=t5w wgj wgk wgl
def wgn:=u4w w6s
def wgo:=u4w w6t
def wgp:=u4w w6u
def wgq:=t5w wgn wgo wgp
def wgr:=u4w w6w
def wgs:=u4w w6x
def wgt:=t5w wgr wgs wgn
def wgu:=u5w w6z
def wgv:=u5w w70
def wgw:=u5w w71
def wgx:=u5w w72
def wgy:=u5w w73
def wgz:=u5w w74
def wh0:=u5w w78
def wh1:=u5w w7c
def wh2:=u5w w7f
def wh3:=t4w w0 w95 w19
def wh4:=t4w w97 w0 w95
def wh5:=t4w w18 w97 w0
def wh6:=t5w wh3 wh4 wh5
def wh7:=t4w w18 w96 w19
def wh8:=t4w 0 w97 w96
def wh9:=t4w 0 0 w18
def wha:=t5w wh7 wh8 wh9
def whb:=t4w w19 0 0
def whc:=t4w w96 w95 0
def whd:=t5w whb whc wh7
def whe:=t5w wcr wcq wcp
def whf:=t5w wcy wcx wcv
def whg:=t5w wcv wcu wct
def whh:=t5w wff wfe wfd
def whi:=t5w wfm wfl wfj
def whj:=t5w wfj wfi wfh
def whk:=u4w w75
def whl:=u4w w76
def whm:=u4w w77
def whn:=t5w whk whl whm
def who:=u4w w79
def whp:=u4w w7a
def whq:=u4w w7b
def whr:=t5w who whp whq
def whs:=u4w w7d
def wht:=u4w w7e
def whu:=t5w whq whs wht
def whv:=t4w w0 w97 w18
def whw:=t4w w95 w0 w97
def whx:=t4w w19 w95 w0
def why:=t5w whv whw whx
def whz:=t4w w18 0 0
def wi0:=t4w w96 w97 0
def wi1:=t4w w19 w96 w18
def wi2:=t5w whz wi0 wi1
def wi3:=t4w 0 w95 w96
def wi4:=t4w 0 0 w19
def wi5:=t5w wi1 wi3 wi4
def wi6:=u5w w7g
def wi7:=u5w w7h
def wi8:=u5w w7i
def wi9:=u5w w7j
def wia:=u5w w7k
def wib:=u5w w7l
def wic:=u5w w7m
def wid:=u5w w7n
def wie:=u5w w7o
def wif:=t4w w0 w9k w1b
def wig:=t4w w9m w0 w9k
def wih:=t4w w1a w9m w0
def wii:=t5w wif wig wih
def wij:=t4w w1a w9l w1b
def wik:=t4w 0 w9m w9l
def wil:=t4w 0 0 w1a
def wim:=t5w wij wik wil
def win:=t4w w1b 0 0
def wio:=t4w w9l w9k 0
def wip:=t5w win wio wij
def wiq:=t5w wd2 wd1 wd0
def wir:=t5w wd9 wd8 wd6
def wis:=t5w wd6 wd5 wd4
def wit:=t5w wfq wfp wfo
def wiu:=t5w wfx wfw wfu
def wiv:=t5w wfu wft wfs
def wiw:=t5w whm whl whk
def wix:=t5w wht whs whq
def wiy:=t5w whq whp who
def wiz:=t4w w0 w9m w1a
def wj0:=t4w w9k w0 w9m
def wj1:=t4w w1b w9k w0
def wj2:=t5w wiz wj0 wj1
def wj3:=t4w w1a 0 0
def wj4:=t4w w9l w9m 0
def wj5:=t4w w1b w9l w1a
def wj6:=t5w wj3 wj4 wj5
def wj7:=t4w 0 w9k w9l
def wj8:=t4w 0 0 w1b
def wj9:=t5w wj5 wj7 wj8
def wja:=t5w wdd wdc wdb
def wjb:=t5w wdk wdj wdh
def wjc:=t5w wdh wdg wdf
def wjd:=t5w wg1 wg0 wfz
def wje:=t5w wg8 wg7 wg5
def wjf:=t5w wg5 wg4 wg3
def wjg:=t5w whx whw whv
def wjh:=t5w wi4 wi3 wi1
def wji:=t5w wi1 wi0 whz
def wjj:=t5w wj1 wj0 wiz
def wjk:=t5w wj8 wj7 wj5
def wjl:=t5w wj5 wj4 wj3
def wjm:=u5w w7p
def wjn:=u5w w7q
def wjo:=u5w w7r
def wjp:=u5w w7s
def wjq:=u5w w7t
def wjr:=u5w w7u
def wjs:=u5w w7v
def wjt:=u5w w7w
def wju:=u5w w7x
def wjv:=u5w w7y
def wjw:=t5w 0 0 w2f
def wjx:=t5w w2f 0 0
def wjy:=u5w w7z
def wjz:=u5w w80
def wk0:=u5w w81
def wk1:=u5w w82
def wk2:=u5w w83
def wk3:=u5w w84
def wk4:=u5w w85
def wk5:=u5w w86
def wk6:=u5w w87
def wk7:=u5w w88
def wk8:=u5w w89
def wk9:=u5w w8a
def wka:=u5w w8e
def wkb:=u5w w8f
def wkc:=u5w w8g
def wkd:=u4w w8b
def wke:=u4w w8c
def wkf:=u4w w8d
def wkg:=t5w wkd wke wkf
def wkh:=t5w wke wke w7p
def wki:=t5w w7q wke wke
def wkj:=u5w w8h
def wkk:=u5w w8i
def wkl:=u5w w8j
def wkm:=u5w w8k
def wkn:=u5w w8l
def wko:=u5w w8m
def wkp:=u5w w8n
def wkq:=u5w w8o
def wkr:=u5w w8p
def wks:=u5w w8t
def wkt:=u5w w8u
def wku:=u5w w8v
def wkv:=u4w w8q
def wkw:=u4w w8r
def wkx:=u4w w8s
def wky:=t5w wkv wkw wkx
def wkz:=t5w wkw wkw w7r
def wl0:=t5w w7s wkw wkw
def wl1:=u5w w8w
def wl2:=u5w w8x
def wl3:=u5w w8y
def wl4:=u5w w8z
def wl5:=u5w w90
def wl6:=u5w w91
def wl7:=u5w w92
def wl8:=u5w w93
def wl9:=u5w w94
def wla:=u5w w98
def wlb:=u5w w99
def wlc:=u5w w9a
def wld:=u4w w95
def wle:=u4w w96
def wlf:=u4w w97
def wlg:=t5w wld wle wlf
def wlh:=t5w wle wle w7t
def wli:=t5w w7u wle wle
def wlj:=u5w w9b
def wlk:=u5w w9c
def wll:=u5w w9d
def wlm:=u5w w9e
def wln:=u5w w9f
def wlo:=u5w w9g
def wlp:=u5w w9h
def wlq:=u5w w9i
def wlr:=u5w w9j
def wls:=u5w w9n
def wlt:=u5w w9o
def wlu:=u5w w9p
def wlv:=u4w w9k
def wlw:=u4w w9l
def wlx:=u4w w9m
def wly:=t5w wlv wlw wlx
def wlz:=t5w wlw wlw w7v
def wm0:=t5w w7w wlw wlw
def wm1:=u5w w9q
def wm2:=u5w w9r
def wm3:=u5w w9s
def wm4:=u5w w9t
def wm5:=u5w w9u
def wm6:=u5w w9v
def wm7:=u5w w9w
def wm8:=u5w w9x
def wm9:=u5w w9y
def wma:=u5w w9z
def wmb:=u5w wa0
def wmc:=u5w wa1
def wmd:=t4w w0 w0 0
def wme:=t4w 0 w0 0
def wmf:=t4w 0 w0 w0
def wmg:=t5w wmd wme wmf
def wmh:=t5w wme wme w7x
def wmi:=t5w w7y wme wme
def wmj:=t5w w7q w2f w7p
def wmk:=t5w 0 wkd w7p
def wml:=t5w w7q wkf 0
def wmm:=t5w w7s w2f w7r
def wmn:=t5w 0 wkv w7r
def wmo:=t5w w7s wkx 0
def wmp:=t5w w7u w2f w7t
def wmq:=t5w 0 wld w7t
def wmr:=t5w w7u wlf 0
def wms:=t5w w7w w2f w7v
def wmt:=t5w 0 wlv w7v
def wmu:=t5w w7w wlx 0
def wmv:=t5w w7y w2f w7x
def wmw:=t5w 0 wmd w7x
def wmx:=t5w w7y wmf 0
def wmy:=u6w wa2
def wmz:=u6w wa3
def wn0:=u6w wa4
def wn1:=u6w wa5
def wn2:=u6w wa6
def wn3:=u6w wa7
def wn4:=u6w wa8
def wn5:=u6w wa9
def wn6:=u6w waa
def wn7:=u6w wab
def wn8:=u6w wac
def wn9:=u6w wad
def wna:=u6w wae
def wnb:=u6w wai
def wnc:=u6w wam
def wnd:=u6w wap
def wne:=u5w waf
def wnf:=u5w wag
def wng:=u5w wah
def wnh:=t6w wne wnf wng
def wni:=u5w waj
def wnj:=u5w wak
def wnk:=u5w wal
def wnl:=t6w wni wnj wnk
def wnm:=u5w wan
def wnn:=u5w wao
def wno:=t6w wnm wnn wni
def wnp:=u6w waq
def wnq:=u6w war
def wnr:=u6w was
def wns:=u6w wat
def wnt:=u6w wau
def wnu:=u6w wav
def wnv:=u6w waw
def wnw:=u6w wax
def wnx:=u6w way
def wny:=u6w wb2
def wnz:=u6w wb6
def wo0:=u6w wb9
def wo1:=u5w waz
def wo2:=u5w wb0
def wo3:=u5w wb1
def wo4:=t6w wo1 wo2 wo3
def wo5:=u5w wb3
def wo6:=u5w wb4
def wo7:=u5w wb5
def wo8:=t6w wo5 wo6 wo7
def wo9:=u5w wb7
def woa:=u5w wb8
def wob:=t6w wo9 woa wo5
def woc:=u6w wba
def wod:=u6w wbb
def woe:=u6w wbc
def wof:=u6w wbd
def wog:=u6w wbe
def woh:=u6w wbf
def woi:=u6w wbg
def woj:=u6w wbh
def wok:=u6w wbi
def wol:=u6w wbm
def wom:=u6w wbq
def won:=u6w wbt
def woo:=u5w wbj
def wop:=u5w wbk
def woq:=u5w wbl
def wor:=t6w woo wop woq
def wos:=u5w wbn
def wot:=u5w wbo
def wou:=u5w wbp
def wov:=t6w wos wot wou
def wow:=u5w wbr
def wox:=u5w wbs
def woy:=t6w wow wox wos
def woz:=u6w wbu
def wp0:=u6w wbv
def wp1:=u6w wbw
def wp2:=u6w wbx
def wp3:=u6w wby
def wp4:=u6w wbz
def wp5:=u6w wc0
def wp6:=u6w wc1
def wp7:=u6w wc2
def wp8:=u6w wc6
def wp9:=u6w wca
def wpa:=u6w wcd
def wpb:=u5w wc3
def wpc:=u5w wc4
def wpd:=u5w wc5
def wpe:=t6w wpb wpc wpd
def wpf:=u5w wc7
def wpg:=u5w wc8
def wph:=u5w wc9
def wpi:=t6w wpf wpg wph
def wpj:=u5w wcb
def wpk:=u5w wcc
def wpl:=t6w wpj wpk wpf
def wpm:=u6w wch
def wpn:=u6w wcl
def wpo:=u6w wco
def wpp:=u6w wcs
def wpq:=u6w wcw
def wpr:=u6w wcz
def wps:=u6w wd3
def wpt:=u6w wd7
def wpu:=u6w wda
def wpv:=u6w wde
def wpw:=u6w wdi
def wpx:=u6w wdl
def wpy:=t5w w2f wkd w7q
def wpz:=t5w wkf w2f wkd
def wq0:=t5w w7p wkf w2f
def wq1:=t6w wpy wpz wq0
def wq2:=t5w w7p wke w7q
def wq3:=t5w 0 wkf wke
def wq4:=t5w 0 0 w7p
def wq5:=t6w wq2 wq3 wq4
def wq6:=t5w w7q 0 0
def wq7:=t5w wke wkd 0
def wq8:=t6w wq6 wq7 wq2
def wq9:=u5w wce
def wqa:=u5w wcf
def wqb:=u5w wcg
def wqc:=t6w wq9 wqa wqb
def wqd:=u5w wci
def wqe:=u5w wcj
def wqf:=u5w wck
def wqg:=t6w wqd wqe wqf
def wqh:=u5w wcm
def wqi:=u5w wcn
def wqj:=t6w wqf wqh wqi
def wqk:=u5w wcp
def wql:=u5w wcq
def wqm:=u5w wcr
def wqn:=t6w wqk wql wqm
def wqo:=u5w wct
def wqp:=u5w wcu
def wqq:=u5w wcv
def wqr:=t6w wqo wqp wqq
def wqs:=u5w wcx
def wqt:=u5w wcy
def wqu:=t6w wqq wqs wqt
def wqv:=u5w wd0
def wqw:=u5w wd1
def wqx:=u5w wd2
def wqy:=t6w wqv wqw wqx
def wqz:=u5w wd4
def wr0:=u5w wd5
def wr1:=u5w wd6
def wr2:=t6w wqz wr0 wr1
def wr3:=u5w wd8
def wr4:=u5w wd9
def wr5:=t6w wr1 wr3 wr4
def wr6:=u5w wdb
def wr7:=u5w wdc
def wr8:=u5w wdd
def wr9:=t6w wr6 wr7 wr8
def wra:=u5w wdf
def wrb:=u5w wdg
def wrc:=u5w wdh
def wrd:=t6w wra wrb wrc
def wre:=u5w wdj
def wrf:=u5w wdk
def wrg:=t6w wrc wre wrf
def wrh:=t5w w2f wkf w7p
def wri:=t5w wkd w2f wkf
def wrj:=t5w w7q wkd w2f
def wrk:=t6w wrh wri wrj
def wrl:=t5w w7p 0 0
def wrm:=t5w wke wkf 0
def wrn:=t5w w7q wke w7p
def wro:=t6w wrl wrm wrn
def wrp:=t5w 0 wkd wke
def wrq:=t5w 0 0 w7q
def wrr:=t6w wrn wrp wrq
def wrs:=u6w wdm
def wrt:=u6w wdn
def wru:=u6w wdo
def wrv:=u6w wdp
def wrw:=u6w wdq
def wrx:=u6w wdr
def wry:=u6w wds
def wrz:=u6w wdt
def ws0:=u6w wdu
def ws1:=u6w wdy
def ws2:=u6w we2
def ws3:=u6w we5
def ws4:=u5w wdv
def ws5:=u5w wdw
def ws6:=u5w wdx
def ws7:=t6w ws4 ws5 ws6
def ws8:=u5w wdz
def ws9:=u5w we0
def wsa:=u5w we1
def wsb:=t6w ws8 ws9 wsa
def wsc:=u5w we3
def wsd:=u5w we4
def wse:=t6w wsc wsd ws8
def wsf:=u6w we6
def wsg:=u6w we7
def wsh:=u6w we8
def wsi:=u6w we9
def wsj:=u6w wea
def wsk:=u6w web
def wsl:=u6w wec
def wsm:=u6w wed
def wsn:=u6w wee
def wso:=u6w wei
def wsp:=u6w wem
def wsq:=u6w wep
def wsr:=u5w wef
def wss:=u5w weg
def wst:=u5w weh
def wsu:=t6w wsr wss wst
def wsv:=u5w wej
def wsw:=u5w wek
def wsx:=u5w wel
def wsy:=t6w wsv wsw wsx
def wsz:=u5w wen
def wt0:=u5w weo
def wt1:=t6w wsz wt0 wsv
def wt2:=u6w weq
def wt3:=u6w wer
def wt4:=u6w wes
def wt5:=u6w wet
def wt6:=u6w weu
def wt7:=u6w wev
def wt8:=u6w wew
def wt9:=u6w wex
def wta:=u6w wey
def wtb:=u6w wf2
def wtc:=u6w wf6
def wtd:=u6w wf9
def wte:=u5w wez
def wtf:=u5w wf0
def wtg:=u5w wf1
def wth:=t6w wte wtf wtg
def wti:=u5w wf3
def wtj:=u5w wf4
def wtk:=u5w wf5
def wtl:=t6w wti wtj wtk
def wtm:=u5w wf7
def wtn:=u5w wf8
def wto:=t6w wtm wtn wti
def wtp:=u6w wfa
def wtq:=u6w wfb
def wtr:=u6w wfc
def wts:=u6w wfg
def wtt:=u6w wfk
def wtu:=u6w wfn
def wtv:=u6w wfr
def wtw:=u6w wfv
def wtx:=u6w wfy
def wty:=u6w wg2
def wtz:=u6w wg6
def wu0:=u6w wg9
def wu1:=t5w w2f wkv w7s
def wu2:=t5w wkx w2f wkv
def wu3:=t5w w7r wkx w2f
def wu4:=t6w wu1 wu2 wu3
def wu5:=t5w w7r wkw w7s
def wu6:=t5w 0 wkx wkw
def wu7:=t5w 0 0 w7r
def wu8:=t6w wu5 wu6 wu7
def wu9:=t5w w7s 0 0
def wua:=t5w wkw wkv 0
def wub:=t6w wu9 wua wu5
def wuc:=t6w wqb wqa wq9
def wud:=t6w wqi wqh wqf
def wue:=t6w wqf wqe wqd
def wuf:=u5w wfd
def wug:=u5w wfe
def wuh:=u5w wff
def wui:=t6w wuf wug wuh
def wuj:=u5w wfh
def wuk:=u5w wfi
def wul:=u5w wfj
def wum:=t6w wuj wuk wul
def wun:=u5w wfl
def wuo:=u5w wfm
def wup:=t6w wul wun wuo
def wuq:=u5w wfo
def wur:=u5w wfp
def wus:=u5w wfq
def wut:=t6w wuq wur wus
def wuu:=u5w wfs
def wuv:=u5w wft
def wuw:=u5w wfu
def wux:=t6w wuu wuv wuw
def wuy:=u5w wfw
def wuz:=u5w wfx
def wv0:=t6w wuw wuy wuz
def wv1:=u5w wfz
def wv2:=u5w wg0
def wv3:=u5w wg1
def wv4:=t6w wv1 wv2 wv3
def wv5:=u5w wg3
def wv6:=u5w wg4
def wv7:=u5w wg5
def wv8:=t6w wv5 wv6 wv7
def wv9:=u5w wg7
def wva:=u5w wg8
def wvb:=t6w wv7 wv9 wva
def wvc:=t5w w2f wkx w7r
def wvd:=t5w wkv w2f wkx
def wve:=t5w w7s wkv w2f
def wvf:=t6w wvc wvd wve
def wvg:=t5w w7r 0 0
def wvh:=t5w wkw wkx 0
def wvi:=t5w w7s wkw w7r
def wvj:=t6w wvg wvh wvi
def wvk:=t5w 0 wkv wkw
def wvl:=t5w 0 0 w7s
def wvm:=t6w wvi wvk wvl
def wvn:=u6w wga
def wvo:=u6w wgb
def wvp:=u6w wgc
def wvq:=u6w wgd
def wvr:=u6w wge
def wvs:=u6w wgf
def wvt:=u6w wgg
def wvu:=u6w wgh
def wvv:=u6w wgi
def wvw:=u6w wgm
def wvx:=u6w wgq
def wvy:=u6w wgt
def wvz:=u5w wgj
def ww0:=u5w wgk
def ww1:=u5w wgl
def ww2:=t6w wvz ww0 ww1
def ww3:=u5w wgn
def ww4:=u5w wgo
def ww5:=u5w wgp
def ww6:=t6w ww3 ww4 ww5
def ww7:=u5w wgr
def ww8:=u5w wgs
def ww9:=t6w ww7 ww8 ww3
def wwa:=u6w wgu
def wwb:=u6w wgv
def wwc:=u6w wgw
def wwd:=u6w wgx
def wwe:=u6w wgy
def wwf:=u6w wgz
def wwg:=u6w wh0
def wwh:=u6w wh1
def wwi:=u6w wh2
def wwj:=u6w wh6
def wwk:=u6w wha
def wwl:=u6w whd
def wwm:=u5w wh3
def wwn:=u5w wh4
def wwo:=u5w wh5
def wwp:=t6w wwm wwn wwo
def wwq:=u5w wh7
def wwr:=u5w wh8
def wws:=u5w wh9
def wwt:=t6w wwq wwr wws
def wwu:=u5w whb
def wwv:=u5w whc
def www:=t6w wwu wwv wwq
def wwx:=u6w whe
def wwy:=u6w whf
def wwz:=u6w whg
def wx0:=u6w whh
def wx1:=u6w whi
def wx2:=u6w whj
def wx3:=u6w whn
def wx4:=u6w whr
def wx5:=u6w whu
def wx6:=u6w why
def wx7:=u6w wi2
def wx8:=u6w wi5
def wx9:=t5w w2f wld w7u
def wxa:=t5w wlf w2f wld
def wxb:=t5w w7t wlf w2f
def wxc:=t6w wx9 wxa wxb
def wxd:=t5w w7t wle w7u
def wxe:=t5w 0 wlf wle
def wxf:=t5w 0 0 w7t
def wxg:=t6w wxd wxe wxf
def wxh:=t5w w7u 0 0
def wxi:=t5w wle wld 0
def wxj:=t6w wxh wxi wxd
def wxk:=t6w wqm wql wqk
def wxl:=t6w wqt wqs wqq
def wxm:=t6w wqq wqp wqo
def wxn:=t6w wuh wug wuf
def wxo:=t6w wuo wun wul
def wxp:=t6w wul wuk wuj
def wxq:=u5w whk
def wxr:=u5w whl
def wxs:=u5w whm
def wxt:=t6w wxq wxr wxs
def wxu:=u5w who
def wxv:=u5w whp
def wxw:=u5w whq
def wxx:=t6w wxu wxv wxw
def wxy:=u5w whs
def wxz:=u5w wht
def wy0:=t6w wxw wxy wxz
def wy1:=u5w whv
def wy2:=u5w whw
def wy3:=u5w whx
def wy4:=t6w wy1 wy2 wy3
def wy5:=u5w whz
def wy6:=u5w wi0
def wy7:=u5w wi1
def wy8:=t6w wy5 wy6 wy7
def wy9:=u5w wi3
def wya:=u5w wi4
def wyb:=t6w wy7 wy9 wya
def wyc:=t5w w2f wlf w7t
def wyd:=t5w wld w2f wlf
def wye:=t5w w7u wld w2f
def wyf:=t6w wyc wyd wye
def wyg:=t5w w7t 0 0
def wyh:=t5w wle wlf 0
def wyi:=t5w w7u wle w7t
def wyj:=t6w wyg wyh wyi
def wyk:=t5w 0 wld wle
def wyl:=t5w 0 0 w7u
def wym:=t6w wyi wyk wyl
def wyn:=u6w wi6
def wyo:=u6w wi7
def wyp:=u6w wi8
def wyq:=u6w wi9
def wyr:=u6w wia
def wys:=u6w wib
def wyt:=u6w wic
def wyu:=u6w wid
def wyv:=u6w wie
def wyw:=u6w wii
def wyx:=u6w wim
def wyy:=u6w wip
def wyz:=u5w wif
def wz0:=u5w wig
def wz1:=u5w wih
def wz2:=t6w wyz wz0 wz1
def wz3:=u5w wij
def wz4:=u5w wik
def wz5:=u5w wil
def wz6:=t6w wz3 wz4 wz5
def wz7:=u5w win
def wz8:=u5w wio
def wz9:=t6w wz7 wz8 wz3
def wza:=u6w wiq
def wzb:=u6w wir
def wzc:=u6w wis
def wzd:=u6w wit
def wze:=u6w wiu
def wzf:=u6w wiv
def wzg:=u6w wiw
def wzh:=u6w wix
def wzi:=u6w wiy
def wzj:=u6w wj2
def wzk:=u6w wj6
def wzl:=u6w wj9
def wzm:=t5w w2f wlv w7w
def wzn:=t5w wlx w2f wlv
def wzo:=t5w w7v wlx w2f
def wzp:=t6w wzm wzn wzo
def wzq:=t5w w7v wlw w7w
def wzr:=t5w 0 wlx wlw
def wzs:=t5w 0 0 w7v
def wzt:=t6w wzq wzr wzs
def wzu:=t5w w7w 0 0
def wzv:=t5w wlw wlv 0
def wzw:=t6w wzu wzv wzq
def wzx:=t6w wqx wqw wqv
def wzy:=t6w wr4 wr3 wr1
def wzz:=t6w wr1 wr0 wqz
def w100:=t6w wus wur wuq
def w101:=t6w wuz wuy wuw
def w102:=t6w wuw wuv wuu
def w103:=t6w wxs wxr wxq
def w104:=t6w wxz wxy wxw
def w105:=t6w wxw wxv wxu
def w106:=u5w wiz
def w107:=u5w wj0
def w108:=u5w wj1
def w109:=t6w w106 w107 w108
def w10a:=u5w wj3
def w10b:=u5w wj4
def w10c:=u5w wj5
def w10d:=t6w w10a w10b w10c
def w10e:=u5w wj7
def w10f:=u5w wj8
def w10g:=t6w w10c w10e w10f
def w10h:=t5w w2f wlx w7v
def w10i:=t5w wlv w2f wlx
def w10j:=t5w w7w wlv w2f
def w10k:=t6w w10h w10i w10j
def w10l:=t5w w7v 0 0
def w10m:=t5w wlw wlx 0
def w10n:=t5w w7w wlw w7v
def w10o:=t6w w10l w10m w10n
def w10p:=t5w 0 wlv wlw
def w10q:=t5w 0 0 w7w
def w10r:=t6w w10n w10p w10q
def w10s:=u6w wja
def w10t:=u6w wjb
def w10u:=u6w wjc
def w10v:=u6w wjd
def w10w:=u6w wje
def w10x:=u6w wjf
def w10y:=u6w wjg
def w10z:=u6w wjh
def w110:=u6w wji
def w111:=u6w wjj
def w112:=u6w wjk
def w113:=u6w wjl
def w114:=t5w w2f wmd w7y
def w115:=t5w wmf w2f wmd
def w116:=t5w w7x wmf w2f
def w117:=t6w w114 w115 w116
def w118:=t5w w7x wme w7y
def w119:=t5w 0 wmf wme
def w11a:=t5w 0 0 w7x
def w11b:=t6w w118 w119 w11a
def w11c:=t5w w7y 0 0
def w11d:=t5w wme wmd 0
def w11e:=t6w w11c w11d w118
def w11f:=t6w wr8 wr7 wr6
def w11g:=t6w wrf wre wrc
def w11h:=t6w wrc wrb wra
def w11i:=t6w wv3 wv2 wv1
def w11j:=t6w wva wv9 wv7
def w11k:=t6w wv7 wv6 wv5
def w11l:=t6w wy3 wy2 wy1
def w11m:=t6w wya wy9 wy7
def w11n:=t6w wy7 wy6 wy5
def w11o:=t6w w108 w107 w106
def w11p:=t6w w10f w10e w10c
def w11q:=t6w w10c w10b w10a
def w11r:=t5w w2f wmf w7x
def w11s:=t5w wmd w2f wmf
def w11t:=t5w w7y wmd w2f
def w11u:=t6w w11r w11s w11t
def w11v:=t5w w7x 0 0
def w11w:=t5w wme wmf 0
def w11x:=t5w w7y wme w7x
def w11y:=t6w w11v w11w w11x
def w11z:=t5w 0 wmd wme
def w120:=t5w 0 0 w7y
def w121:=t6w w11x w11z w120
def w122:=t6w wrj wri wrh
def w123:=t6w wrq wrp wrn
def w124:=t6w wrn wrm wrl
def w125:=t6w wve wvd wvc
def w126:=t6w wvl wvk wvi
def w127:=t6w wvi wvh wvg
def w128:=t6w wye wyd wyc
def w129:=t6w wyl wyk wyi
def w12a:=t6w wyi wyh wyg
def w12b:=t6w w10j w10i w10h
def w12c:=t6w w10q w10p w10n
def w12d:=t6w w10n w10m w10l
def w12e:=t6w w11t w11s w11r
def w12f:=t6w w120 w11z w11x
def w12g:=t6w w11x w11w w11v
def w12h:=u6w wjm
def w12i:=u6w wjn
def w12j:=u6w wjo
def w12k:=u6w wjp
def w12l:=u6w wjq
def w12m:=u6w wjr
def w12n:=u6w wjs
def w12o:=u6w wjt
def w12p:=u6w wju
def w12q:=u6w wjv
def w12r:=u6w wjw
def w12s:=u6w wjx
def w12t:=t6w 0 0 wa2
def w12u:=t6w wa2 0 0
def w12v:=u6w wjy
def w12w:=u6w wjz
def w12x:=u6w wk0
def w12y:=u6w wk1
def w12z:=u6w wk2
def w130:=u6w wk3
def w131:=u6w wk4
def w132:=u6w wk5
def w133:=u6w wk6
def w134:=u6w wk7
def w135:=u6w wk8
def w136:=u6w wk9
def w137:=u6w wka
def w138:=u6w wkb
def w139:=u6w wkc
def w13a:=u6w wkg
def w13b:=u6w wkh
def w13c:=u6w wki
def w13d:=u5w wkd
def w13e:=u5w wke
def w13f:=u5w wkf
def w13g:=t6w w13d w13e w13f
def w13h:=t6w w13e w13e wjm
def w13i:=t6w wjn w13e w13e
def w13j:=u6w wkj
def w13k:=u6w wkk
def w13l:=u6w wkl
def w13m:=u6w wkm
def w13n:=u6w wkn
def w13o:=u6w wko
def w13p:=u6w wkp
def w13q:=u6w wkq
def w13r:=u6w wkr
def w13s:=u6w wks
def w13t:=u6w wkt
def w13u:=u6w wku
def w13v:=u6w wky
def w13w:=u6w wkz
def w13x:=u6w wl0
def w13y:=u5w wkv
def w13z:=u5w wkw
def w140:=u5w wkx
def w141:=t6w w13y w13z w140
def w142:=t6w w13z w13z wjo
def w143:=t6w wjp w13z w13z
def w144:=u6w wl1
def w145:=u6w wl2
def w146:=u6w wl3
def w147:=u6w wl4
def w148:=u6w wl5
def w149:=u6w wl6
def w14a:=u6w wl7
def w14b:=u6w wl8
def w14c:=u6w wl9
def w14d:=u6w wla
def w14e:=u6w wlb
def w14f:=u6w wlc
def w14g:=u6w wlg
def w14h:=u6w wlh
def w14i:=u6w wli
def w14j:=u5w wld
def w14k:=u5w wle
def w14l:=u5w wlf
def w14m:=t6w w14j w14k w14l
def w14n:=t6w w14k w14k wjq
def w14o:=t6w wjr w14k w14k
def w14p:=u6w wlj
def w14q:=u6w wlk
def w14r:=u6w wll
def w14s:=u6w wlm
def w14t:=u6w wln
def w14u:=u6w wlo
def w14v:=u6w wlp
def w14w:=u6w wlq
def w14x:=u6w wlr
def w14y:=u6w wls
def w14z:=u6w wlt
def w150:=u6w wlu
def w151:=u6w wly
def w152:=u6w wlz
def w153:=u6w wm0
def w154:=u5w wlv
def w155:=u5w wlw
def w156:=u5w wlx
def w157:=t6w w154 w155 w156
def w158:=t6w w155 w155 wjs
def w159:=t6w wjt w155 w155
def w15a:=u6w wm1
def w15b:=u6w wm2
def w15c:=u6w wm3
def w15d:=u6w wm4
def w15e:=u6w wm5
def w15f:=u6w wm6
def w15g:=u6w wm7
def w15h:=u6w wm8
def w15i:=u6w wm9
def w15j:=u6w wma
def w15k:=u6w wmb
def w15l:=u6w wmc
def w15m:=u6w wmg
def w15n:=u6w wmh
def w15o:=u6w wmi
def w15p:=u5w wmd
def w15q:=u5w wme
def w15r:=u5w wmf
def w15s:=t6w w15p w15q w15r
def w15t:=t6w w15q w15q wju
def w15u:=t6w wjv w15q w15q
def w15v:=u6w wmj
def w15w:=u6w wmk
def w15x:=u6w wml
def w15y:=u6w wmm
def w15z:=u6w wmn
def w160:=u6w wmo
def w161:=u6w wmp
def w162:=u6w wmq
def w163:=u6w wmr
def w164:=u6w wms
def w165:=u6w wmt
def w166:=u6w wmu
def w167:=u6w wmv
def w168:=u6w wmw
def w169:=u6w wmx
def w16a:=t5w w2f w2f 0
def w16b:=t5w 0 w2f 0
def w16c:=t5w 0 w2f w2f
def w16d:=t6w w16a w16b w16c
def w16e:=t6w w16b w16b wjw
def w16f:=t6w wjx w16b w16b
def w16g:=t6w wjn wa2 wjm
def w16h:=t6w 0 w13d wjm
def w16i:=t6w wjn w13f 0
def w16j:=t6w wjp wa2 wjo
def w16k:=t6w 0 w13y wjo
def w16l:=t6w wjp w140 0
def w16m:=t6w wjr wa2 wjq
def w16n:=t6w 0 w14j wjq
def w16o:=t6w wjr w14l 0
def w16p:=t6w wjt wa2 wjs
def w16q:=t6w 0 w154 wjs
def w16r:=t6w wjt w156 0
def w16s:=t6w wjv wa2 wju
def w16t:=t6w 0 w15p wju
def w16u:=t6w wjv w15r 0
def w16v:=t6w wjx wa2 wjw
def w16w:=t6w 0 w16a wjw
def w16x:=t6w wjx w16c 0
def static21 : Engine := ⟨2, true, 3, 0x1ff, 0x3,
[[0x1,0x2,0x2]],
[[(0xd6,0x94,0x52),(0x193,0x112,0x91),(0x139,0x118,0x31)]],
[(0x124, 0x49), (0x1c0, 0x7)],
[0x1, 0x6]⟩

def static30 : Engine := ⟨3, false, 4, 0x7ffffff, 0xf,
[[0x1,0x8,0x4,0x2]],
[[(0x17dfdf4,0x1516100,0x43454),(0x7d1fc5f,0x4016054,0x1503401),(0x7677737,0x4446404,0x1013111),(0x4df77d9,0x4453040,0x106511)]],
[(0x4924924, 0x1249249), (0x70381c0, 0x1c0e07), (0x7fc0000, 0x1ff)],
[0x1, 0x8, 0x4, 0x2]⟩

def static31 : Engine := ⟨3, true, 10, 0x7ffffff, 0xf,
[[0x9,0x6,0xa,0x8,0x4,0x6,0xc,0x2,0xa,0xc]],
[[(0x359acd6,0x2512894,0x148a452),(0x64f2793,0x44a2512,0x2452291),(0x6d924db,0x4912492,0x2492449),(0x7d1fc5f,0x4016054,0x1503401),(0x7677737,0x4446404,0x1013111),(0x4e67339,0x4623118,0xc46231),(0x7e0703f,0x7007038,0xe07007),(0x4df77d9,0x4453040,0x106511),(0x493fe49,0x491b600,0x36c49),(0x703fe07,0x7007e00,0x3f007)]],
[(0x4924924, 0x1249249), (0x70381c0, 0x1c0e07), (0x7fc0000, 0x1ff)],
[0x1, 0x1a6, 0x272, 0x34d]⟩

def static40 : Engine := ⟨4, false, 13, w0, 0xff,
[[0x81,0x18,0x88,0x24,0xa0,0x44,0x50,0x42,0xc0,0x22,0x30,0xa],
[0xc]],
[[(w1,w2,w3),(w4,w5,w6),(w7,w8,w9),(wa,wb,wc),(wd,we,wf),(wg,wh,wi),(wj,wk,wl),(wm,wn,wo),(wp,wq,wr),(ws,wt,wu),(wv,ww,wx),(wy,wz,w10)],
[(w11,w12,w13)]],
[(w14, w15), (w16, w17), (w18, w19), (w1a, w1b)],
[0x1, 0xa80, 0x1028, 0x1806, 0x442, 0x618, 0x1e0, 0x115]⟩

def static41 : Engine := ⟨4, true, 25, w0, 0xff,
[[0x99,0x66,0x5a,0xaa,0x18,0x88,0x24,0xa0,0x44,0x50,0x66,0x3c],
[0xcc,0x42,0xc0,0x22,0x30,0x5a,0x3c,0xf0,0xa,0xc,0xaa,0xcc],
[0xf0]],
[[(w1c,w1d,w1e),(w1f,w1g,w1h),(w1i,w1j,w1k),(w1l,w1m,w1n),(w4,w5,w6),(w7,w8,w9),(wa,wb,wc),(wd,we,wf),(wg,wh,wi),(wj,wk,wl),(w1o,w1p,w1q),(w1r,w1s,w1t)],
[(w1u,w1v,w1w),(wm,wn,wo),(wp,wq,wr),(ws,wt,wu),(wv,ww,wx),(w1x,w1y,w1z),(w20,w21,w22),(w23,w24,w25),(wy,wz,w10),(w11,w12,w13),(w26,w27,w28),(w29,w2a,w2b)],
[(w2c,w2d,w2e)]],
[(w14, w15), (w16, w17), (w18, w19), (w1a, w1b)],
[0x1, 0x52a40e, 0xa41d42, 0xf6183d, 0x10f0a15, 0x14d8cca, 0x18a7706, 0x1c850a9]⟩

def static50 : Engine := ⟨5, false, 31, w2f, 0xffff,
[[0x8181,0x1818,0x1188,0x8888,0x2424,0x5a0,0xa0a0,0x2244,0xa50,0xaa00,0x4444,0x5050],
[0x5500,0x4242,0x3c0,0xc0c0,0x4422,0xc30,0xcc00,0x2222,0x3030,0x3300,0x500a,0x300c],
[0xf000,0xa0a,0xc0c,0xf00,0xaa,0xcc,0xf0]],
[[(w2g,w2h,w2i),(w2j,w2k,w2l),(w2m,w2n,w2o),(w2s,w2w,w2z),(w30,w31,w32),(w33,w34,w35),(w39,w3d,w3g),(w3h,w3i,w3j),(w3k,w3l,w3m),(w3q,w3u,w3x),(w41,w45,w48),(w4c,w4g,w4j)],
[(w4n,w4r,w4u),(w4v,w4w,w4x),(w4y,w4z,w50),(w54,w58,w5b),(w5c,w5d,w5e),(w5f,w5g,w5h),(w5l,w5p,w5s),(w5t,w5u,w5v),(w5z,w63,w66),(w6a,w6e,w6h),(w6i,w6j,w6k),(w6l,w6m,w6n)],
[(w6r,w6v,w6y),(w6z,w70,w71),(w72,w73,w74),(w78,w7c,w7f),(w7g,w7h,w7i),(w7j,w7k,w7l),(w7m,w7n,w7o)]],
[(w7p, w7q), (w7r, w7s), (w7t, w7u), (w7v, w7w), (w7x, w7y)],
[0x1, 0x12492000, 0x24800490, 0x36c0000e, 0x40120902, 0x501b0070, 0x6000ed80, 0x7000c06d, 0x8205025, 0xa286380, 0xc071430, 0xe06030a, 0x1f01806, 0x1b802d0, 0x145bc00, 0x1048249]⟩

def static51 : Engine := ⟨5, true, 51, w2f, 0xffff,
[[0x9999,0x6666,0x5a5a,0x55aa,0xaaaa,0x1818,0x1188,0x8888,0x2424,0x5a0,0xa0a0,0x2244],
[0xa50,0xaa00,0x4444,0x5050,0x5500,0x6666,0x3c3c,0x33cc,0xcccc,0x4242,0x3c0,0xc0c0],
[0x4422,0xc30,0xcc00,0x2222,0x3030,0x3300,0x5a5a,0x3c3c,0xff0,0xf0f0,0x500a,0x300c],
[0xf000,0xa0a,0xc0c,0xf00,0x55aa,0x33cc,0xff0,0xff00,0xaa,0xcc,0xf0,0xaaaa],
[0xcccc,0xf0f0,0xff00]],
[[(w7z,w80,w81),(w82,w83,w84),(w85,w86,w87),(w88,w89,w8a),(w8e,w8f,w8g),(w2j,w2k,w2l),(w2m,w2n,w2o),(w2s,w2w,w2z),(w30,w31,w32),(w33,w34,w35),(w39,w3d,w3g),(w3h,w3i,w3j)],
[(w3k,w3l,w3m),(w3q,w3u,w3x),(w41,w45,w48),(w4c,w4g,w4j),(w4n,w4r,w4u),(w8h,w8i,w8j),(w8k,w8l,w8m),(w8n,w8o,w8p),(w8t,w8u,w8v),(w4v,w4w,w4x),(w4y,w4z,w50),(w54,w58,w5b)],
[(w5c,w5d,w5e),(w5f,w5g,w5h),(w5l,w5p,w5s),(w5t,w5u,w5v),(w5z,w63,w66),(w6a,w6e,w6h),(w8w,w8x,w8y),(w8z,w90,w91),(w92,w93,w94),(w98,w99,w9a),(w6i,w6j,w6k),(w6l,w6m,w6n)],
[(w6r,w6v,w6y),(w6z,w70,w71),(w72,w73,w74),(w78,w7c,w7f),(w9b,w9c,w9d),(w9e,w9f,w9g),(w9h,w9i,w9j),(w9n,w9o,w9p),(w7g,w7h,w7i),(w7j,w7k,w7l),(w7m,w7n,w7o),(w9q,w9r,w9s)],
[(w9t,w9u,w9v),(w9w,w9x,w9y),(w9z,wa0,wa1)]],
[(w7p, w7q), (w7r, w7s), (w7t, w7u), (w7v, w7w), (w7x, w7y)],
[0x1, 0x91244922001e, 0x12248801e4902, 0x1b36cc01c00fd, 0x24403d2049025, 0x2d5039b06071a, 0x3660340fad806, 0x3f70300d806d9, 0x40f8120490249, 0x48ea1686a3816, 0x50dc18717430a, 0x58ce1c61430b5, 0x60b1ef00d806d, 0x68a1ab80e2d12, 0x7091645b3c00e, 0x7881204902491]⟩

def static60 : Engine := ⟨6, false, 61, wa2, 0xffffffff,
[[0x81818181,0x18181818,0x11881188,0x11118888,0x88888888,0x24242424,0x5a005a0,0x505a0a0,0xa0a0a0a0,0x22442244,0xa500a50,0x55aa00],
[0xaa00aa00,0x22224444,0xa0a5050,0xaa5500,0xaaaa0000,0x44444444,0x50505050,0x55005500,0x55550000,0x42424242,0x3c003c0,0x303c0c0],
[0xc0c0c0c0,0x44224422,0xc300c30,0x33cc00,0xcc00cc00,0x44442222,0xc0c3030,0xcc3300,0xcccc0000,0x22222222,0x30303030,0x33003300],
[0x33330000,0x500a500a,0x300c300c,0xff000,0xf000f000,0x50500a0a,0x30300c0c,0xf00f00,0xf0f00000,0xa0a0a0a,0xc0c0c0c,0xf000f00],
[0xf0f0000,0x550000aa,0x330000cc,0xf0000f0,0xff000000,0xaa00aa,0xcc00cc,0xf000f0,0xff0000,0xaaaa,0xcccc,0xf0f0],
[0xff00]],
[[(wa3,wa4,wa5),(wa6,wa7,wa8),(wa9,waa,wab),(wac,wad,wae),(wai,wam,wap),(waq,war,was),(wat,wau,wav),(waw,wax,way),(wb2,wb6,wb9),(wba,wbb,wbc),(wbd,wbe,wbf),(wbg,wbh,wbi)],
[(wbm,wbq,wbt),(wbu,wbv,wbw),(wbx,wby,wbz),(wc0,wc1,wc2),(wc6,wca,wcd),(wch,wcl,wco),(wcs,wcw,wcz),(wd3,wd7,wda),(wde,wdi,wdl),(wdm,wdn,wdo),(wdp,wdq,wdr),(wds,wdt,wdu)],
[(wdy,we2,we5),(we6,we7,we8),(we9,wea,web),(wec,wed,wee),(wei,wem,wep),(weq,wer,wes),(wet,weu,wev),(wew,wex,wey),(wf2,wf6,wf9),(wfa,wfb,wfc),(wfg,wfk,wfn),(wfr,wfv,wfy)],
[(wg2,wg6,wg9),(wga,wgb,wgc),(wgd,wge,wgf),(wgg,wgh,wgi),(wgm,wgq,wgt),(wgu,wgv,wgw),(wgx,wgy,wgz),(wh0,wh1,wh2),(wh6,wha,whd),(whe,whf,whg),(whh,whi,whj),(whn,whr,whu)],
[(why,wi2,wi5),(wi6,wi7,wi8),(wi9,wia,wib),(wic,wid,wie),(wii,wim,wip),(wiq,wir,wis),(wit,wiu,wiv),(wiw,wix,wiy),(wj2,wj6,wj9),(wja,wjb,wjc),(wjd,wje,wjf),(wjg,wjh,wji)],
[(wjj,wjk,wjl)]],
[(wjm, wjn), (wjo, wjp), (wjq, wjr), (wjs, wjt), (wju, wjv), (wjw, wjx)],
[0x1, 0x222222222200000, 0x444444000022220, 0x66666600000001e, 0x888000444044402, 0xaaa0006660001e0, 0xccc000001e66600, 0xeee000001c001dd, 0x1000880880488045, 0x1200aa0aa0601e00, 0x1400cc001e0aa060, 0x1600ee001c001c1a, 0x180001ecc00cc006, 0x1a0001cee0001ba0, 0x1c0001a01baee000, 0x1e00018019801999, 0x101009008900889, 0x12120b20aa1e000, 0x14140c1e0120aa0, 0x16160e1c001c016, 0x1801e140c140c0a, 0x1a01c160e01a160, 0x1c01a01a1760e00, 0x1e0180181418155, 0x1f801800d800cd, 0x1da01a00e17600, 0x1bc001761a00e0, 0x19e00154015412, 0x16177c001c000e, 0x14155e00013320, 0x121321333e0000, 0x10110111011111]⟩

def static61 : Engine := ⟨6, true, 91, wa2, 0xffffffff,
[[0x99999999,0x66666666,0x5a5a5a5a,0x55aa55aa,0x5555aaaa,0xaaaaaaaa,0x18181818,0x11881188,0x11118888,0x88888888,0x24242424,0x5a005a0],
[0x505a0a0,0xa0a0a0a0,0x22442244,0xa500a50,0x55aa00,0xaa00aa00,0x22224444,0xa0a5050,0xaa5500,0xaaaa0000,0x44444444,0x50505050],
[0x55005500,0x55550000,0x66666666,0x3c3c3c3c,0x33cc33cc,0x3333cccc,0xcccccccc,0x42424242,0x3c003c0,0x303c0c0,0xc0c0c0c0,0x44224422],
[0xc300c30,0x33cc00,0xcc00cc00,0x44442222,0xc0c3030,0xcc3300,0xcccc0000,0x22222222,0x30303030,0x33003300,0x33330000,0x5a5a5a5a],
[0x3c3c3c3c,0xff00ff0,0xf0ff0f0,0xf0f0f0f0,0x500a500a,0x300c300c,0xff000,0xf000f000,0x50500a0a,0x30300c0c,0xf00f00,0xf0f00000],
[0xa0a0a0a,0xc0c0c0c,0xf000f00,0xf0f0000,0x55aa55aa,0x33cc33cc,0xff00ff0,0xffff00,0xff00ff00,0x550000aa,0x330000cc,0xf0000f0],
[0xff000000,0xaa00aa,0xcc00cc,0xf000f0,0xff0000,0x5555aaaa,0x3333cccc,0xf0ff0f0,0xffff00,0xffff0000,0xaaaa,0xcccc],
[0xf0f0,0xff00,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]],
[[(wjy,wjz,wk0),(wk1,wk2,wk3),(wk4,wk5,wk6),(wk7,wk8,wk9),(wka,wkb,wkc),(wkg,wkh,wki),(wa6,wa7,wa8),(wa9,waa,wab),(wac,wad,wae),(wai,wam,wap),(waq,war,was),(wat,wau,wav)],
[(waw,wax,way),(wb2,wb6,wb9),(wba,wbb,wbc),(wbd,wbe,wbf),(wbg,wbh,wbi),(wbm,wbq,wbt),(wbu,wbv,wbw),(wbx,wby,wbz),(wc0,wc1,wc2),(wc6,wca,wcd),(wch,wcl,wco),(wcs,wcw,wcz)],
[(wd3,wd7,wda),(wde,wdi,wdl),(wkj,wkk,wkl),(wkm,wkn,wko),(wkp,wkq,wkr),(wks,wkt,wku),(wky,wkz,wl0),(wdm,wdn,wdo),(wdp,wdq,wdr),(wds,wdt,wdu),(wdy,we2,we5),(we6,we7,we8)],
[(we9,wea,web),(wec,wed,wee),(wei,wem,wep),(weq,wer,wes),(wet,weu,wev),(wew,wex,wey),(wf2,wf6,wf9),(wfa,wfb,wfc),(wfg,wfk,wfn),(wfr,wfv,wfy),(wg2,wg6,wg9),(wl1,wl2,wl3)],
[(wl4,wl5,wl6),(wl7,wl8,wl9),(wla,wlb,wlc),(wlg,wlh,wli),(wga,wgb,wgc),(wgd,wge,wgf),(wgg,wgh,wgi),(wgm,wgq,wgt),(wgu,wgv,wgw),(wgx,wgy,wgz),(wh0,wh1,wh2),(wh6,wha,whd)],
[(whe,whf,whg),(whh,whi,whj),(whn,whr,whu),(why,wi2,wi5),(wlj,wlk,wll),(wlm,wln,wlo),(wlp,wlq,wlr),(wls,wlt,wlu),(wly,wlz,wm0),(wi6,wi7,wi8),(wi9,wia,wib),(wic,wid,wie)],
[(wii,wim,wip),(wiq,wir,wis),(wit,wiu,wiv),(wiw,wix,wiy),(wj2,wj6,wj9),(wm1,wm2,wm3),(wm4,wm5,wm6),(wm7,wm8,wm9),(wma,wmb,wmc),(wmg,wmh,wmi),(wja,wjb,wjc),(wjd,wje,wjf)],
[(wjg,wjh,wji),(wjj,wjk,wjl),(wmj,wmk,wml),(wmm,wmn,wmo),(wmp,wmq,wmr),(wms,wmt,wmu),(wmv,wmw,wmx)]],
[(wjm, wjn), (wjo, wjp), (wjq, wjr), (wjs, wjt), (wju, wjv), (wjw, wjx)],
[0x1, 0x442221111088888400003e, 0x884442222100007c444402, 0xcc666333318000780003fd, 0x1108884000f911008888045, 0x154aaa5000f19980c003c3a, 0x198ccc6000e8007f4ccc006, 0x1dceee7000e000770003bb9, 0x221001f4402220111100889, 0x265201e5502aa819403c036, 0x2a9401d660300786d540c0a, 0x2ed601c7703807068038375, 0x331801b00fdb300199800cd, 0x375a01a00ed3b801c037432, 0x3b9c01900dc806ee5dc000e, 0x3fde01800cc006660033331, 0x403f0088044402222011111, 0x443d2099054c82aa43c002e, 0x483b40aa06507805e415412, 0x4c3960bb0758700583802ed, 0x503780c0f0bd0302a818155, 0x5435a0d0e0b58382c342c2a, 0x5833c0e0d0a8685d6c1c016, 0x5c31e0f0c0a060550302aa9, 0x602e1f7c006600333001999, 0x642c1d6d006e803b42ec026, 0x682a1b5e00705d84f401c1a, 0x6c28194f0078550482a8265, 0x70261730bb9f0003b8001dd, 0x74241520aa978003c266422, 0x7822131099884ccc7c0001e, 0x7c201100888044440222221]⟩

def static70 : Engine := ⟨7, false, 106, wmy, 0xffffffffffffffff,
[[0x8181818181818181,0x1818181818181818,0x1188118811881188,0x1111888811118888,0x1111111188888888,0x8888888888888888,0x2424242424242424,0x5a005a005a005a0,0x505a0a00505a0a0,0x5050505a0a0a0a0,0xa0a0a0a0a0a0a0a0,0x2244224422442244],
[0xa500a500a500a50,0x55aa000055aa00,0x550055aa00aa00,0xaa00aa00aa00aa00,0x2222444422224444,0xa0a50500a0a5050,0xaa550000aa5500,0x5555aaaa0000,0xaaaa0000aaaa0000,0x2222222244444444,0xa0a0a0a50505050,0xaa00aa55005500],
[0xaaaa55550000,0xaaaaaaaa00000000,0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000,0x4242424242424242,0x3c003c003c003c0,0x303c0c00303c0c0,0x3030303c0c0c0c0,0xc0c0c0c0c0c0c0c0],
[0x4422442244224422,0xc300c300c300c30,0x33cc000033cc00,0x330033cc00cc00,0xcc00cc00cc00cc00,0x4444222244442222,0xc0c30300c0c3030,0xcc330000cc3300,0x3333cccc0000,0xcccc0000cccc0000,0x4444444422222222,0xc0c0c0c30303030],
[0xcc00cc33003300,0xcccc33330000,0xcccccccc00000000,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000,0x500a500a500a500a,0x300c300c300c300c,0xff000000ff000,0xf000ff000f000],
[0xf000f000f000f000,0x50500a0a50500a0a,0x30300c0c30300c0c,0xf00f0000f00f00,0xf0ff0f00000,0xf0f00000f0f00000,0x505050500a0a0a0a,0x303030300c0c0c0c,0xf000f00f000f00,0xf0f00f0f0000,0xf0f0f0f000000000,0xa0a0a0a0a0a0a0a],
[0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0f0f00000000,0x550000aa550000aa,0x330000cc330000cc,0xf0000f00f0000f0,0xffff000000,0xff000000ff000000,0x5500550000aa00aa,0x3300330000cc00cc,0xf000f0000f000f0],
[0xff0000ff0000,0xff00ff0000000000,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000,0x555500000000aaaa,0x333300000000cccc,0xf0f00000000f0f0,0xff00000000ff00,0xffff000000000000],
[0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000]],
[[(wmz,wn0,wn1),(wn2,wn3,wn4),(wn5,wn6,wn7),(wn8,wn9,wna),(wnb,wnc,wnd),(wnh,wnl,wno),(wnp,wnq,wnr),(wns,wnt,wnu),(wnv,wnw,wnx),(wny,wnz,wo0),(wo4,wo8,wob),(woc,wod,woe)],
[(wof,wog,woh),(woi,woj,wok),(wol,wom,won),(wor,wov,woy),(woz,wp0,wp1),(wp2,wp3,wp4),(wp5,wp6,wp7),(wp8,wp9,wpa),(wpe,wpi,wpl),(wpm,wpn,wpo),(wpp,wpq,wpr),(wps,wpt,wpu)],
[(wpv,wpw,wpx),(wq1,wq5,wq8),(wqc,wqg,wqj),(wqn,wqr,wqu),(wqy,wr2,wr5),(wr9,wrd,wrg),(wrk,wro,wrr),(wrs,wrt,wru),(wrv,wrw,wrx),(wry,wrz,ws0),(ws1,ws2,ws3),(ws7,wsb,wse)],
[(wsf,wsg,wsh),(wsi,wsj,wsk),(wsl,wsm,wsn),(wso,wsp,wsq),(wsu,wsy,wt1),(wt2,wt3,wt4),(wt5,wt6,wt7),(wt8,wt9,wta),(wtb,wtc,wtd),(wth,wtl,wto),(wtp,wtq,wtr),(wts,wtt,wtu)],
[(wtv,wtw,wtx),(wty,wtz,wu0),(wu4,wu8,wub),(wuc,wud,wue),(wui,wum,wup),(wut,wux,wv0),(wv4,wv8,wvb),(wvf,wvj,wvm),(wvn,wvo,wvp),(wvq,wvr,wvs),(wvt,wvu,wvv),(wvw,wvx,wvy)],
[(ww2,ww6,ww9),(wwa,wwb,wwc),(wwd,wwe,wwf),(wwg,wwh,wwi),(wwj,wwk,wwl),(wwp,wwt,www),(wwx,wwy,wwz),(wx0,wx1,wx2),(wx3,wx4,wx5),(wx6,wx7,wx8),(wxc,wxg,wxj),(wxk,wxl,wxm)],
[(wxn,wxo,wxp),(wxt,wxx,wy0),(wy4,wy8,wyb),(wyf,wyj,wym),(wyn,wyo,wyp),(wyq,wyr,wys),(wyt,wyu,wyv),(wyw,wyx,wyy),(wz2,wz6,wz9),(wza,wzb,wzc),(wzd,wze,wzf),(wzg,wzh,wzi)],
[(wzj,wzk,wzl),(wzp,wzt,wzw),(wzx,wzy,wzz),(w100,w101,w102),(w103,w104,w105),(w109,w10d,w10g),(w10k,w10o,w10r),(w10s,w10t,w10u),(w10v,w10w,w10x),(w10y,w10z,w110),(w111,w112,w113),(w117,w11b,w11e)],
[(w11f,w11g,w11h),(w11i,w11j,w11k),(w11l,w11m,w11n),(w11o,w11p,w11q),(w11u,w11y,w121),(w122,w123,w124),(w125,w126,w127),(w128,w129,w12a),(w12b,w12c,w12d),(w12e,w12f,w12g)]],
[(w12h, w12i), (w12j, w12k), (w12l, w12m), (w12n, w12o), (w12p, w12q), (w12r, w12s), (w12t, w12u)],
[0x1, 0x21084210842108421080000000, 0x42108421084200000004210840, 0x6318c6318c630000000000003e, 0x84210840000010842008421002, 0xa5294a50000018c630000007c0, 0xc6318c60000000000f8c631800, 0xe739ce70000000000f000007bd, 0x108400002108021080110840085, 0x12948000294a0294a018000f800, 0x14a50000318c00001f014a500c0, 0x16b5800039ce00001e00000f03a, 0x18c600000001f318c0018c60006, 0x1ad680000001e39ce000000ef40, 0x1ce700000001d0001de9ce70000, 0x1ef780000001c0001ce0000e739, 0x200021004200442004221002109, 0x220025204a4054a4052801f0000, 0x2400294052806003e0025202940, 0x26002d605ac07003c00001e0036, 0x28003180003e05280602940300a, 0x2a0035a0003c05ac070001d06c0, 0x2c0039c0003a0003a0dad603800, 0x2e003de00038000380d001c06b5, 0x3000001f630006300033180018d, 0x3200001e6b4006b4003801bd800, 0x3400001d738000037b035a001c0, 0x3600001c7bc000035a0001ad032, 0x3800001b0037b73800039c0000e, 0x3a00001a0035a7bc0000019ce40, 0x3c0000190033900339cbde00000, 0x3e0000180031800318c0018c631, 0x10040088010880108440084211, 0x11044098812988129483e00000, 0x120480a9014a07c00044094a40, 0x1304c0b9816b07800003c0002e, 0x140500c07c009014a0480a5012, 0x150540d078009816b003a005c0, 0x160580e0740007400bcc0b5800, 0x1705c0f0700007000b038005ad, 0x18003e0a0180a01805500c0295, 0x19003c0a81a0a81a058360b800, 0x1a003a0b01c006c170540d02c0, 0x1b00380b81e00681600340b02a, 0x1c0036006c17b01c00580e0016, 0x1d0034006816b81e000320ad40, 0x1e003200641506415adc0f0000, 0x1f003000601406014a0300a529, 0xfe000c000cc000c660006319, 0xf6400c800dc800d682f70000, 0xee800d000e05ee0064006b40, 0xe6c00d800f05ac0002d60026, 0xdf00005ee0d000e06800701a, 0xd740005ac0d800f002b504c0, 0xcf800056a0056a09ec007800, 0xc7c0005280052809029404a5, 0xb82f7e0000e000077000039d, 0xb02d6e8000e8000782739800, 0xa82b5f000004e730740003c0, 0xa0294f800004a52002529022, 0x9827304e73f000007800001e, 0x9025204a52f8000002318c40, 0x8823104631046318fc000000, 0x802100421004210802108421]⟩

def static71 : Engine := ⟨7, true, 148, wmy, 0xffffffffffffffff,
[[0x9999999999999999,0x6666666666666666,0x5a5a5a5a5a5a5a5a,0x55aa55aa55aa55aa,0x5555aaaa5555aaaa,0x55555555aaaaaaaa,0xaaaaaaaaaaaaaaaa,0x1818181818181818,0x1188118811881188,0x1111888811118888,0x1111111188888888,0x8888888888888888],
[0x2424242424242424,0x5a005a005a005a0,0x505a0a00505a0a0,0x5050505a0a0a0a0,0xa0a0a0a0a0a0a0a0,0x2244224422442244,0xa500a500a500a50,0x55aa000055aa00,0x550055aa00aa00,0xaa00aa00aa00aa00,0x2222444422224444,0xa0a50500a0a5050],
[0xaa550000aa5500,0x5555aaaa0000,0xaaaa0000aaaa0000,0x2222222244444444,0xa0a0a0a50505050,0xaa00aa55005500,0xaaaa55550000,0xaaaaaaaa00000000,0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000],
[0x5555555500000000,0x6666666666666666,0x3c3c3c3c3c3c3c3c,0x33cc33cc33cc33cc,0x3333cccc3333cccc,0x33333333cccccccc,0xcccccccccccccccc,0x4242424242424242,0x3c003c003c003c0,0x303c0c00303c0c0,0x3030303c0c0c0c0,0xc0c0c0c0c0c0c0c0],
[0x4422442244224422,0xc300c300c300c30,0x33cc000033cc00,0x330033cc00cc00,0xcc00cc00cc00cc00,0x4444222244442222,0xc0c30300c0c3030,0xcc330000cc3300,0x3333cccc0000,0xcccc0000cccc0000,0x4444444422222222,0xc0c0c0c30303030],
[0xcc00cc33003300,0xcccc33330000,0xcccccccc00000000,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000,0x5a5a5a5a5a5a5a5a,0x3c3c3c3c3c3c3c3c,0xff00ff00ff00ff0,0xf0ff0f00f0ff0f0],
[0xf0f0f0ff0f0f0f0,0xf0f0f0f0f0f0f0f0,0x500a500a500a500a,0x300c300c300c300c,0xff000000ff000,0xf000ff000f000,0xf000f000f000f000,0x50500a0a50500a0a,0x30300c0c30300c0c,0xf00f0000f00f00,0xf0ff0f00000,0xf0f00000f0f00000],
[0x505050500a0a0a0a,0x303030300c0c0c0c,0xf000f00f000f00,0xf0f00f0f0000,0xf0f0f0f000000000,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xf000f000f000f00,0xf0f00000f0f0000,0xf0f0f0f00000000,0x55aa55aa55aa55aa,0x33cc33cc33cc33cc],
[0xff00ff00ff00ff0,0xffff0000ffff00,0xff00ffff00ff00,0xff00ff00ff00ff00,0x550000aa550000aa,0x330000cc330000cc,0xf0000f00f0000f0,0xffff000000,0xff000000ff000000,0x5500550000aa00aa,0x3300330000cc00cc,0xf000f0000f000f0],
[0xff0000ff0000,0xff00ff0000000000,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000,0x5555aaaa5555aaaa,0x3333cccc3333cccc,0xf0ff0f00f0ff0f0,0xffff0000ffff00,0xffffffff0000],
[0xffff0000ffff0000,0x555500000000aaaa,0x333300000000cccc,0xf0f00000000f0f0,0xff00000000ff00,0xffff000000000000,0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000,0x55555555aaaaaaaa],
[0x33333333cccccccc,0xf0f0f0ff0f0f0f0,0xff00ffff00ff00,0xffffffff0000,0xffffffff00000000,0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc],
[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]],
[[(w12v,w12w,w12x),(w12y,w12z,w130),(w131,w132,w133),(w134,w135,w136),(w137,w138,w139),(w13a,w13b,w13c),(w13g,w13h,w13i),(wn2,wn3,wn4),(wn5,wn6,wn7),(wn8,wn9,wna),(wnb,wnc,wnd),(wnh,wnl,wno)],
[(wnp,wnq,wnr),(wns,wnt,wnu),(wnv,wnw,wnx),(wny,wnz,wo0),(wo4,wo8,wob),(woc,wod,woe),(wof,wog,woh),(woi,woj,wok),(wol,wom,won),(wor,wov,woy),(woz,wp0,wp1),(wp2,wp3,wp4)],
[(wp5,wp6,wp7),(wp8,wp9,wpa),(wpe,wpi,wpl),(wpm,wpn,wpo),(wpp,wpq,wpr),(wps,wpt,wpu),(wpv,wpw,wpx),(wq1,wq5,wq8),(wqc,wqg,wqj),(wqn,wqr,wqu),(wqy,wr2,wr5),(wr9,wrd,wrg)],
[(wrk,wro,wrr),(w13j,w13k,w13l),(w13m,w13n,w13o),(w13p,w13q,w13r),(w13s,w13t,w13u),(w13v,w13w,w13x),(w141,w142,w143),(wrs,wrt,wru),(wrv,wrw,wrx),(wry,wrz,ws0),(ws1,ws2,ws3),(ws7,wsb,wse)],
[(wsf,wsg,wsh),(wsi,wsj,wsk),(wsl,wsm,wsn),(wso,wsp,wsq),(wsu,wsy,wt1),(wt2,wt3,wt4),(wt5,wt6,wt7),(wt8,wt9,wta),(wtb,wtc,wtd),(wth,wtl,wto),(wtp,wtq,wtr),(wts,wtt,wtu)],
[(wtv,wtw,wtx),(wty,wtz,wu0),(wu4,wu8,wub),(wuc,wud,wue),(wui,wum,wup),(wut,wux,wv0),(wv4,wv8,wvb),(wvf,wvj,wvm),(w144,w145,w146),(w147,w148,w149),(w14a,w14b,w14c),(w14d,w14e,w14f)],
[(w14g,w14h,w14i),(w14m,w14n,w14o),(wvn,wvo,wvp),(wvq,wvr,wvs),(wvt,wvu,wvv),(wvw,wvx,wvy),(ww2,ww6,ww9),(wwa,wwb,wwc),(wwd,wwe,wwf),(wwg,wwh,wwi),(wwj,wwk,wwl),(wwp,wwt,www)],
[(wwx,wwy,wwz),(wx0,wx1,wx2),(wx3,wx4,wx5),(wx6,wx7,wx8),(wxc,wxg,wxj),(wxk,wxl,wxm),(wxn,wxo,wxp),(wxt,wxx,wy0),(wy4,wy8,wyb),(wyf,wyj,wym),(w14p,w14q,w14r),(w14s,w14t,w14u)],
[(w14v,w14w,w14x),(w14y,w14z,w150),(w151,w152,w153),(w157,w158,w159),(wyn,wyo,wyp),(wyq,wyr,wys),(wyt,wyu,wyv),(wyw,wyx,wyy),(wz2,wz6,wz9),(wza,wzb,wzc),(wzd,wze,wzf),(wzg,wzh,wzi)],
[(wzj,wzk,wzl),(wzp,wzt,wzw),(wzx,wzy,wzz),(w100,w101,w102),(w103,w104,w105),(w109,w10d,w10g),(w10k,w10o,w10r),(w15a,w15b,w15c),(w15d,w15e,w15f),(w15g,w15h,w15i),(w15j,w15k,w15l),(w15m,w15n,w15o)],
[(w15s,w15t,w15u),(w10s,w10t,w10u),(w10v,w10w,w10x),(w10y,w10z,w110),(w111,w112,w113),(w117,w11b,w11e),(w11f,w11g,w11h),(w11i,w11j,w11k),(w11l,w11m,w11n),(w11o,w11p,w11q),(w11u,w11y,w121),(w15v,w15w,w15x)],
[(w15y,w15z,w160),(w161,w162,w163),(w164,w165,w166),(w167,w168,w169),(w16d,w16e,w16f),(w122,w123,w124),(w125,w126,w127),(w128,w129,w12a),(w12b,w12c,w12d),(w12e,w12f,w12g),(w16g,w16h,w16i),(w16j,w16k,w16l)],
[(w16m,w16n,w16o),(w16p,w16q,w16r),(w16s,w16t,w16u),(w16v,w16w,w16x)]],
[(w12h, w12i), (w12j, w12k), (w12l, w12m), (w12n, w12o), (w12p, w12q), (w12r, w12s), (w12t, w12u)],
[0x1, 0x42084208421042108410842108200000007e, 0x84108410842084210820000007e108421002, 0xc618c618c630c6318c30000007c000000ffd, 0x1082108210841000003f10842004210840085, 0x14a294a294a51400003e18c6300600001f07a, 0x18c318c318c61800003d00000ffa318c60006, 0x1ce39ce39ce71c00003c00000f7800001ef79, 0x210421040000fc84200421080108421002109, 0x2524a5248000f8a52805294a018a0003e0076, 0x294529450000f4c630060001f07652940300a, 0x2d65ad658000f0e738070001e0740003c0ef5, 0x318631860000ec0007fb318c000c63180018d, 0x35a6b5a68000e80007ba39ce000e0003bd072, 0x39c739c70000e40007790001def2739c0000e, 0x3de7bde78000e00007380001ce7000039ce71, 0x4208001fa1002108010842004210840084211, 0x4628801f2520252901494a405292007c0006e, 0x4a49001ea940294a018a003e006e9480a5012, 0x4e69801e2d602d6b01cb003c006c007800ded, 0x528a001db1803000f83752806014a500c0295, 0x56aa801d35a03400f0365ac0701600741b06a, 0x5acb001cb9c03800e835003a0deab580e0016, 0x5eeb801c3de03c00e03400380d6800701ad69, 0x630c001b801fdd8c000c63000318c60006319, 0x672c801b001ed9ad000d6b40039a006f60066, 0x6b4d001a801dd5ce000e0037b066d6800701a, 0x6f6d801a001cd1ef000f0035a064006b40ce5, 0x738e0019801bcc00def37380001ce7000039d, 0x77ae8019001ac800d6b27bc0001e006739062, 0x7bcf00188019c400ce7100339ce2f7800001e, 0x7fef80180018c000c63000318c60006318c61, 0x801fc00840084200421080108421002108421, 0x841f4408c40946204a51881294a20f800005e, 0x881ec809480a4a40529207c0005f102529022, 0x8c1e4c09cc0b4e605ad30780005c0f0000bdd, 0x901dd00a500c501f002f9014a0252029404a5, 0x941d540ad40d541e002e9816b0260e801705a, 0x981cd80b580e581d002d07400bdb302d60026, 0x9c1c5c0bdc0f5c1c002c07000b580e0016b59, 0xa01be00c03e0be806014a018052940300a529, 0xa41b640c83c0baa06815a81a05aa0d82e0056, 0xa81ae80d03a0b6c0701606c1705750340b02a, 0xac1a6c0d8380b2e07817068160540d02c0ad5, 0xb019f00e0360ac1b05ebb01c002d6038005ad, 0xb419740e8340a81a05aab81e002e0c82b5052, 0xb818f80f0320a419056906415ad3703c0002e, 0xbc187c0f8300a018052806014a500c0294a51, 0xc01783f7e00063000318c000c63180018c631, 0xc41703d7640067200359c800d6b20bdc0004e, 0xc81683b6e8006b40039a05ee004f9001ad032, 0xcc1603966c006f6003db05ac004c0b58009cd, 0xd0158375f0007017b827d000e035a001c06b5, 0xd415035574007416b026d800f0360ad41304a, 0xd8148334f8007815a825056a09cbb001e0036, 0xdc1403147c007c14a024052809480a5012949, 0xe01382f382f79f80001ce0000739c0000e739, 0xe41302d302d69ba0001de80007ba09ce60046, 0xe81282b282b597c0001e04e73047d0000f03a, 0xec120292029493e0001f04a52044094a408c5, 0xf011827182738c139ce3f000003de000007bd, 0xf41102510252881294a2f800003e08c631042, 0xf8108230823184118c61046318c3f0000003e, 0xfc10021002108010842004210840084210841]⟩

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def codeTable71 : Index Triple := [[(0,0,2),(0,0,3),(0,0,5),(0,0,7),(0,0,9),(0,0,11),(0,0,13),(0,2,5),(0,2,7),(0,2,9),(0,2,11),(0,2,13)],[(0,4,3),(0,4,7),(0,4,9),(0,4,11),(0,4,13),(0,6,3),(0,6,5),(0,6,9),(0,6,11),(0,6,13),(0,8,3),(0,8,5)],[(0,8,7),(0,8,11),(0,8,13),(0,10,3),(0,10,5),(0,10,7),(0,10,9),(0,10,13),(0,12,3),(0,12,5),(0,12,7),(0,12,9)],[(0,12,11),(2,2,1),(2,2,5),(2,2,7),(2,2,9),(2,2,11),(2,2,13),(2,4,1),(2,4,7),(2,4,9),(2,4,11),(2,4,13)],[(2,6,1),(2,6,5),(2,6,9),(2,6,11),(2,6,13),(2,8,1),(2,8,5),(2,8,7),(2,8,11),(2,8,13),(2,10,1),(2,10,5)],[(2,10,7),(2,10,9),(2,10,13),(2,12,1),(2,12,5),(2,12,7),(2,12,9),(2,12,11),(4,4,1),(4,4,3),(4,4,7),(4,4,9)],[(4,4,11),(4,4,13),(4,6,1),(4,6,3),(4,6,9),(4,6,11),(4,6,13),(4,8,1),(4,8,3),(4,8,7),(4,8,11),(4,8,13)],[(4,10,1),(4,10,3),(4,10,7),(4,10,9),(4,10,13),(4,12,1),(4,12,3),(4,12,7),(4,12,9),(4,12,11),(6,6,1),(6,6,3)],[(6,6,5),(6,6,9),(6,6,11),(6,6,13),(6,8,1),(6,8,3),(6,8,5),(6,8,11),(6,8,13),(6,10,1),(6,10,3),(6,10,5)],[(6,10,9),(6,10,13),(6,12,1),(6,12,3),(6,12,5),(6,12,9),(6,12,11),(8,8,1),(8,8,3),(8,8,5),(8,8,7),(8,8,11)],[(8,8,13),(8,10,1),(8,10,3),(8,10,5),(8,10,7),(8,10,13),(8,12,1),(8,12,3),(8,12,5),(8,12,7),(8,12,11),(10,10,1)],[(10,10,3),(10,10,5),(10,10,7),(10,10,9),(10,10,13),(10,12,1),(10,12,3),(10,12,5),(10,12,7),(10,12,9),(12,12,1),(12,12,3)],[(12,12,5),(12,12,7),(12,12,9),(12,12,11)]]
set_option maxRecDepth 16000 in
theorem codeTableEq71 : tripleAt 7 true=codeTable71 := by decide +kernel
theorem codeLen71 : (allClauses 7 true).length=148 := by decide +kernel

def codeTable70 : Index Triple := [[(0,2,4),(0,2,5),(0,2,7),(0,2,9),(0,2,11),(0,2,13),(0,4,3),(0,4,7),(0,4,9),(0,4,11),(0,4,13),(0,6,3)],[(0,6,5),(0,6,9),(0,6,11),(0,6,13),(0,8,3),(0,8,5),(0,8,7),(0,8,11),(0,8,13),(0,10,3),(0,10,5),(0,10,7)],[(0,10,9),(0,10,13),(0,12,3),(0,12,5),(0,12,7),(0,12,9),(0,12,11),(2,4,1),(2,4,7),(2,4,9),(2,4,11),(2,4,13)],[(2,6,1),(2,6,5),(2,6,9),(2,6,11),(2,6,13),(2,8,1),(2,8,5),(2,8,7),(2,8,11),(2,8,13),(2,10,1),(2,10,5)],[(2,10,7),(2,10,9),(2,10,13),(2,12,1),(2,12,5),(2,12,7),(2,12,9),(2,12,11),(4,6,1),(4,6,3),(4,6,9),(4,6,11)],[(4,6,13),(4,8,1),(4,8,3),(4,8,7),(4,8,11),(4,8,13),(4,10,1),(4,10,3),(4,10,7),(4,10,9),(4,10,13),(4,12,1)],[(4,12,3),(4,12,7),(4,12,9),(4,12,11),(6,8,1),(6,8,3),(6,8,5),(6,8,11),(6,8,13),(6,10,1),(6,10,3),(6,10,5)],[(6,10,9),(6,10,13),(6,12,1),(6,12,3),(6,12,5),(6,12,9),(6,12,11),(8,10,1),(8,10,3),(8,10,5),(8,10,7),(8,10,13)],[(8,12,1),(8,12,3),(8,12,5),(8,12,7),(8,12,11),(10,12,1),(10,12,3),(10,12,5),(10,12,7),(10,12,9)]]
set_option maxRecDepth 16000 in
theorem codeTableEq70 : tripleAt 7 false=codeTable70 := by decide +kernel
theorem codeLen70 : (allClauses 7 false).length=106 := by decide +kernel

def codeTable60 : Index Triple := [[(0,2,4),(0,2,5),(0,2,7),(0,2,9),(0,2,11),(0,4,3),(0,4,7),(0,4,9),(0,4,11),(0,6,3),(0,6,5),(0,6,9)],[(0,6,11),(0,8,3),(0,8,5),(0,8,7),(0,8,11),(0,10,3),(0,10,5),(0,10,7),(0,10,9),(2,4,1),(2,4,7),(2,4,9)],[(2,4,11),(2,6,1),(2,6,5),(2,6,9),(2,6,11),(2,8,1),(2,8,5),(2,8,7),(2,8,11),(2,10,1),(2,10,5),(2,10,7)],[(2,10,9),(4,6,1),(4,6,3),(4,6,9),(4,6,11),(4,8,1),(4,8,3),(4,8,7),(4,8,11),(4,10,1),(4,10,3),(4,10,7)],[(4,10,9),(6,8,1),(6,8,3),(6,8,5),(6,8,11),(6,10,1),(6,10,3),(6,10,5),(6,10,9),(8,10,1),(8,10,3),(8,10,5)],[(8,10,7)]]
set_option maxRecDepth 16000 in
theorem codeTableEq60 : tripleAt 6 false=codeTable60 := by decide +kernel
theorem codeLen60 : (allClauses 6 false).length=61 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem posEq2 : posMasks 2 = static21.varOpts.map Prod.fst := by
  rw [posFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem negEq2 : negMasks 2 = static21.varOpts.map Prod.snd := by
  rw [negFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem posEq3 : posMasks 3 = static31.varOpts.map Prod.fst := by
  rw [posFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem negEq3 : negMasks 3 = static31.varOpts.map Prod.snd := by
  rw [negFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem posEq4 : posMasks 4 = static41.varOpts.map Prod.fst := by
  rw [posFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem negEq4 : negMasks 4 = static41.varOpts.map Prod.snd := by
  rw [negFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem posEq5 : posMasks 5 = static51.varOpts.map Prod.fst := by
  rw [posFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem negEq5 : negMasks 5 = static51.varOpts.map Prod.snd := by
  rw [negFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem posEq6 : posMasks 6 = static61.varOpts.map Prod.fst := by
  rw [posFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem negEq6 : negMasks 6 = static61.varOpts.map Prod.snd := by
  rw [negFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem posEq7 : posMasks 7 = static71.varOpts.map Prod.fst := by
  rw [posFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem negEq7 : negMasks 7 = static71.varOpts.map Prod.snd := by
  rw [negFast_eq] <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq21 : static21=buildEngine 2 true := by
  unfold buildEngine
  rw [posEq2,negEq2]
  decide +kernel

theorem nd21 : (allClauses 2 true).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq30 : static30=buildEngine 3 false := by
  unfold buildEngine
  rw [posEq3,negEq3]
  decide +kernel

theorem nd30 : (allClauses 3 false).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq31 : static31=buildEngine 3 true := by
  unfold buildEngine
  rw [posEq3,negEq3]
  decide +kernel

theorem nd31 : (allClauses 3 true).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq40 : static40=buildEngine 4 false := by
  unfold buildEngine
  rw [posEq4,negEq4]
  decide +kernel

theorem nd40 : (allClauses 4 false).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq41 : static41=buildEngine 4 true := by
  unfold buildEngine
  rw [posEq4,negEq4]
  decide +kernel

theorem nd41 : (allClauses 4 true).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq50 : static50=buildEngine 5 false := by
  unfold buildEngine
  rw [posEq5,negEq5]
  decide +kernel

theorem nd50 : (allClauses 5 false).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq51 : static51=buildEngine 5 true := by
  unfold buildEngine
  rw [posEq5,negEq5]
  decide +kernel

theorem nd51 : (allClauses 5 true).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq60 : static60=buildEngine 6 false := by
  unfold buildEngine
  rw [posEq6,negEq6]
  decide +kernel

theorem nd60 : (allClauses 6 false).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq61 : static61=buildEngine 6 true := by
  unfold buildEngine
  rw [posEq6,negEq6]
  decide +kernel

theorem nd61 : (allClauses 6 true).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq70 : static70=buildEngine 7 false := by
  unfold buildEngine
  rw [posEq7,negEq7]
  decide +kernel

theorem nd70 : (allClauses 7 false).Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tableEq71 : static71=buildEngine 7 true := by
  unfold buildEngine
  rw [posEq7,negEq7]
  decide +kernel

theorem nd71 : (allClauses 7 true).Nodup := by decide +kernel

end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

def dictWord:ℕ:=0x1040a040f04140419041f12040601060600010506010b06010b04070000050e06020a0409069601160001010a01070a06010b06010b04070000050e06020a0409069601160001010a01070a01070b06010b04070000050e06020a0409069601160001010a01070a0107040b010b04070000050e06020a0409069601160001010a01070a0107040b000004070000050e06020a0409069601160001010a01070a0107040b0000010e0000050e06020a0409069601160001010a01070a0107040b0000010e0a02050e06020a0409069601160001010a01070a0107040b0000010e0a02060406020a0409069601160001010a01070a0107040b0000010e0a02060409050a0409069601160001010a01070a0107040b0000010e0a0206040905960009069601160001010a01070a0107040b0000010e0a02060409059600052d9601160001010a01070a0107040b0000010e0a02060409059600052d320d160001010a01070a0107040b0000010e0a02060409059600052d320d12840058d102c6880058d102d102c6880058d102c6880101040a040f04140419041f12040601060602c7910f588803475119d8880357111ab8880358d11ac6880358d11ac68800000000010000000000040a040f04140419041f14040600010506010b060696011602010a0000070b0101090b010109040a0100060e059600051629011602010a0000070b0101090b010109040a0100060e059600051629360902010a0000070b0101090b010109040a0100060e05960005162936098407018f030e140f1e1918850a0000000001000101040a040f04140419041f12030e140f1e1918850a0000000001000101040a040f04140419041f120406140f1e1918850a0000000001000101040a040f04140419041f1204060106040602050600000b0701050907010509040601000a0e0696011602010a0002050600000b0701050907010509040601000a0e0696011602010a0000070600000b0701050907010509040601000a0e0696011602010a0000070b01000b0701050907010509040601000a0e0696011602010a0000070b0101090701050907010509040601000a0e0696011602010a0000070b0101090b01050907010509040601000a0e0696011602010a0000070b0101090b01010907010509040601000a0e0696011602010a0000070b0101090b010109040a0509040601000a0e0696011602010a0000070b0101090b010109040a0100040601000a0e0696011602010a0000070b0101090b010109040a0100060e01000a0e0696011602010a0000070b0101090b010109040a0100060e05960a0e0696011602010a0000070b0101090b010109040a0100060e05960005000101040a040f04140419041f12040601061a25150a050006930137018f0234017f0213018a020b0700250907012087150a050006930137018f0234017f0213018a020b07002509070120870505050006930137018f0234017f0213018a020b07002509070120870505351a06930137018f0234017f0213018a020b07002509070120870505351a0a2a0137018f0234017f0213018a020b07002509070120870505351a0a2a1525018f0234017f0213018a020b07002509070120870505351a0a2a152586070a0001060b0002090a010006090b0101090905960005352a150a840701020000000001000101040a040f04140419041f000001000101040a040f04140419041f12040a00000000010000000000040a040f041404000000010000000000040a040f041404190400010000000000040a040f04140419041f14040601060600010a070006090601000a0907010509090696011601020a0001060600010a070006090601000a0907010509090696011601020a0001060600010a070006090601000a0907010509090696011601020a0001060b00010a070006090601000a0907010509090696011601020a0001060b000209070006090601000a0907010509090696011601020a0001060b0002090a0106090601000a0907010509090696011601020a0001060b0002090a0100060601000a0907010509090696011601020a0001060b0002090a010006090b000a0907010509090696011601020a0001060b0002090a010006090b01010907010509090696011601020a0001060b0002090a010006090b01010909010509090696011601020a0001060b0002090a010006090b01010909059609090696011601020a0001060b0002090a010006090b01010909059600050696011601020a0001060b0002090a010006090b0101090905960005352a011601020a0001060b0002090a010006090b0101090905960005352a150a01020a0001060b0002090a010006090b0101090905960005352a150a84070a0000000001000101040a040f041404190400000001000101040a040f04140419041f120001000101040a040f04140419041f12040601040a040f0414041904040a040f04140419041f
def symRank:List ℕ:=[0x6ed0558430055255019852e0444cd035868e02582c025428e0145d5045a06e035484c05434e04435502985ce00541c01d418e014,0x86d40985900552d5021856e04454d03986ce0251e4825430e01465504d8390035854c05444e0443d502d864e00543c01d420e014,0x75d0558490055295019854e04450d03586ae02513c82542ce01461504582f00357dcc0543ae044395029862e00542c01d41ee014,0x8ad409875005531502185ae04458d039a00e02545c825432e01469504d83f003521540544ce04441502d866e0057cc01d424e014,0x73d0558470055275019852e0444ed035868e02584c025428e0145f5045a06e035494c05434e04437502985ce00542401d418e014,0x88d40987300552f5021856e04456d03986ce02544c825430e01467504d83d00351f5405444e0443f502d864e00544401d420e014,0x7fd05584b00552b5019854e04452d03586ae02517c82542ce0146350458370035834c0543ae0443b5029862e00543401d41ee014,0x8cd409877005533502185ae0445b5039a00e025474825432e0146b504d841003523540544ce0444ad02d866e00582401d424e014,0x72d0558430055265019852e0444dd035868e02582c025428e0145e5045a06e03548cc05434e04436502985ce00541c01d418e014,0x87d40985900552e5021856e04455d03986ce0251ec825430e01466504d83900351bd405444e0443e502d864e00543c01d420e014,0x7ed05584900552a5019854e04451d03586ae02514482542ce01462504582f00357e4c0543ae0443a5029862e00542c01d41ee014,0x8bd409875005532502185ae04459d039a00e025464825432e0146a504d83f003522540544ce04449d02d866e0057cc01d424e014,0x74d0558470055285019852e0444fd035868e02584c025428e014605045a06e0357d4c05434e04438502985ce00542401d418e014,0x89d4098730055305021856e04457d03986ce025454825430e01468504d83d0035205405444e04440502d864e00544401d420e014,0x85d05584b00552c5019854e04453d03586ae02518482542ce0146450458370035844c0543ae0443c5029862e00543401d41ee014,0x8dd409877005534502185ae0445c5039a00e02547c825432e0146cd04d841003524540544ce0444bd02d866e00582401d424e014,0x70d055843005525d019852e0444d5035868e02582c025428e0145dd045a06e035484c05434e04435d02985ce00541c01d418e014,0x87540985900552dd021856e04455503986ce0251e4825430e01465d04d8390035854c05444e0443dd02d864e00543c01d420e014,0x78d055849005529d019854e04451503586ae02513c82542ce01461d04582f00357dcc0543ae04439d029862e00542c01d41ee014,0x8b5409875005531d02185ae044595039a00e02545c825432e01469d04d83f003521d40544ce04446d02d866e0057cc01d424e014,0x745055847005527d019852e0444f5035868e02584c025428e0145fd045a06e035494c05434e04437d02985ce00542401d418e014,0x89540987300552fd021856e04457503986ce02544c825430e01467d04d83d00351fd405444e0443fd02d864e00544401d420e014,0x83d05584b00552bd019854e04453503586ae02517c82542ce01463d0458370035834c0543ae0443bd029862e00543401d41ee014,0x8d5409877005533d02185ae0445bd039a00e025474825432e0146c504d841003523d40544ce0444b502d866e00582401d424e014,0x735055843005526d019852e0444e5035868e02582c025428e0145ed045a06e03548cc05434e04436d02985ce00541c01d418e014,0x88540985900552ed021856e04456503986ce0251ec825430e01466d04d83900351c5405444e0443ed02d864e00543c01d420e014,0x7f505584900552ad019854e04452503586ae02514482542ce01462d04582f00357e4c0543ae0443ad029862e00542c01d41ee014,0x8c5409875005532d02185ae0445ad039a00e025464825432e0146ad04d83f003522d40544ce0444a502d866e0057cc01d424e014,0x755055847005528d019852e044505035868e02584c025428e01460d045a06e0357d4c05434e04438d02985ce00542401d418e014,0x8a5409873005530d021856e04458503986ce025454825430e01468d04d83d003520d405444e04440d02d864e00544401d420e014,0x86505584b00552cd019854e04454503586ae02518482542ce01464d0458370035844c0543ae0443cd029862e00543401d41ee014,0x8ed409877005534d02185ae0445cd039a00e02547c825432e0146e504d841003524d40544ce0444c502d866e00582401d424e014]
def distRank:List ℕ:=[0xb3031016a123013050c2080e3033029022812309a850c1a80e3043031012a123003050c2080e3023029022812307a850c1a80e3,0xbb031016a12301b050c2080e303b029022812309a850c1a80e30ab031012a12300b050c2080e302b029022812307a850c1a80e3]
def expandW:=unHuff dictWord 1798 symRank distRank 10 6
def seal21:=sealJump static21 tableEq21 nd21 0x0
def seal30:=sealJump static30 tableEq30 nd30 0x0
def seal31:=sealJump static31 tableEq31 nd31 0x0
def seal40:=sealJump static40 tableEq40 nd40 0x0
def seal41:=sealJump static41 tableEq41 nd41 0x320000418000018000020000000
def seal50:=sealJump static50 tableEq50 nd50 0x41800041000041900c51800a418008310
def seal51:=sealJump static51 tableEq51 nd51 0x652000851800072000072800672801052000e52000032800042800032000041800052000051800a418000018000020000028000000
def seal60:=sealJump static60 tableEq60 nd60 0x507312927181cc510188a2820e5210c4a2820e51805072a20e52200082100082000861001492800052101252011261800c41820e62800e62810612910613118822824c52020c52124e62000062101062101272118a41820c52001052001272900e6291462201cc51810622800062a00031000e61800062900e62001062000a41818a31000041801262020e6200000001cc41801272800c51018a41901272000062800c41900041000c51800c51900a31000052000c52100002800062000c52014831000a410008310000510000020000010
def r60p0:Rename 6 false:=⟨0x2c681,0x2c681,0x3c3b393a3837353634333132302f2d2e2c2b292a2827252614131211100f0e0d0c0b0a090807060524232221201f1e1d1c1b1a19181716150403020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq60,codeLen60] <;> decide +kernel⟩
def r60p1:Rename 6 false:=⟨0x23a81,0x1d881,0x343331323c3b393a383735362b2c292a27282526302f2d2e0f100e0d0b0c0a0914131211070608051f201e1d1b1c1a1924232221171618150302040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq60,codeLen60] <;> decide +kernel⟩
def seal61:=sealJump static61 tableEq61 nd61 0x29062829282800a41818a4180128200008300128301428320d2830006628006a3000082a0008320d062801062001462800682820c520000b3000033001662801062800683000a61800032801262000093000693001052000893000c52001262800c41801061800052000041800053000c518000618000518000628000018000000000030000028
def seal70:=sealJump static70 tableEq70 nd70 0x1683101873114813101062930e62814823024e51000e62235073124e62201071228e62100ac3900083114820a00030b35073001693001282900c53824e61800a419000029014838010620016720008b3824e62a01693801683801262000820a28e52001483014823810613900000101283225062000061b01a73000e61201683001482800060901672828e62001273320c51001072910623800c31301682925072828e51031673020c51825062900073301673025062a01683928e6102d072801473200000a1ca41825071000082900a40901473300083801283101662000062a01473124e6280147200147302d062000050924c5201ca419000820250719250721012720018730000a2020e41001682000e41801462001482029072025072900620b00071b01283820e41820e52024e62100e5181cc52225073200e5192d07202d48380007320107182d483000c41920e61901682800e41900e41025071800083029062800e52120e51001283000020b00e62a25073000e51000c51920e6210005210000210004191cc31000040901072100020a25072020e51800082820e62900031324e52029072818a4192507311cc41901073129073000c52120e61801272800e61901062824e61024e62020e61000031014831018a41800072900a41801273000e52020e62020e62800a3100006291cc5210083101cc51918a3100000091cc5181cc41000072801072800c31000072100c51800e6291cc41800e6180107201cc52000062118831000073100e6211cc51000a41001073018a41000000000051800c52000052000041800e61000c41800001800061800c41000e62800c51000072000041000062800e620000730000028000030000020000620000010000610000510
def r70p0:Rename 7 false:=⟨0x1ab881,0x1ab881,0x68696765665a59585657555453515264636260615f5e5d5b5c504f4e4c4d4b494a474846444542433c3b3a383941403f3d3e1e1c1d1b1a19171816150f0e0d0c0b14131211100a0907080637353634333230312f2e28272625242d2c2b2a29232220211f050402030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p1:Rename 7 false:=⟨0x174688,0x174688,0x69686766655f5e5d5c5b646362616055545352515a595857564f504e4d4c46454443424b4a49484740413f3e3d3b3c3a39383231302f2e37363534332c2d2b2a292728262524222321201f19181716151e1d1c1b1a13141211100e0f0d0c0b090a080706040503020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p2:Rename 7 false:=⟨0x166688,0x135688,0x5f5e5d5c5b6968676665646362616054555352514f504e4d4c5a59585756454644434240413f3e3d4b4a4948473b3a3c39383132302f2e2c2d2b2a2937363534332726282524222123201f181917161513141211101e1d1c1b1a0e0d0f0c0b09080a0706040305020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p3:Rename 7 false:=⟨0x135688,0x166688,0x64636261605f5e5d5c5b6968676665504f4e4d4c595a585756545553525141403f3e3d4a4b49484745464443423a3c3b39382d2c2b2a2936373534333132302f2e2628272524212322201f14131211101d1e1c1b1a18191716150d0f0e0c0b080a090706030504020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p4:Rename 7 false:=⟨0x1ac681,0x1ac681,0x696867656664636260615f5e5d5b5c5a595856575554535152504f4e4c4d4b4a494748464544424341403f3d3e3c3b3a38391e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070637363534333231302f2e2d2c2b2a292827262524232221201f050403020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p5:Rename 7 false:=⟨0x166681,0x135681,0x5f5e5d5b5c6968676566646362606154555351524f504e4c4d5a59585657454644424340413f3d3e4b4a4947483b3a3c3839181917161513141211101e1d1c1b1a0e0d0f0c0b09080a07063132302f2e2c2d2b2a2937363534332726282524222123201f040305020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p6:Rename 7 false:=⟨0x135681,0x166681,0x64636260615f5e5d5b5c6968676566504f4e4c4d595a585657545553515241403f3d3e4a4b49474845464442433a3c3b383914131211101d1e1c1b1a18191716150d0f0e0c0b080a0907062d2c2b2a2936373534333132302f2e2628272524212322201f030504020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p7:Rename 7 false:=⟨0x163c88,0xf5888,0x5e5f5d5c5b54555352514f504e4d4c696867666564636261605a595857564544464342403f413e3d3b3a3c39384b4a4948473130322f2e2c2b2d2a2927262825243736353433222120231f181719161513121411100e0d0f0c0b1e1d1c1b1a0908070a06040302050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p8:Rename 7 false:=⟨0x11ea88,0x11ea88,0x504f4e4d4c6364626160595a5857565e5f5d5c5b545553525169686766653f41403e3d3a3c3b39384a494b484745444643422b2d2c2a29262827252436353734333130322f2e212023221f12141311100d0f0e0c0b1d1c1e1b1a181719161508070a0906030205040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p9:Rename 7 false:=⟨0xf5888,0x163c88,0x5a5958575655545352516869676665504f4e4d4c63646261605e5f5d5c5b3c3b3a3938494b4a484744464543423f41403e3d282726252435373634333032312f2e2b2d2c2a29202322211f0f0e0d0c0b1c1e1d1b1a17191816151214131110070a090806020504030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p10:Rename 7 false:=⟨0x163c81,0xf5881,0x5e5f5d5b5c54555351524f504e4c4d696867656664636260615a595856574544464243403f413d3e3b3a3c38394b4a494748181719161513121411100e0d0f0c0b1e1d1c1b1a0908070a063130322f2e2c2b2d2a2927262825243736353433222120231f040302050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p11:Rename 7 false:=⟨0x11ea81,0x11ea81,0x504f4e4c4d6364626061595a5856575e5f5d5b5c545553515269686765663f41403d3e3a3c3b38394a494b4748454446424312141311100d0f0e0c0b1d1c1e1b1a181719161508070a09062b2d2c2a29262827252436353734333130322f2e212023221f030205040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p12:Rename 7 false:=⟨0xf5881,0x163c81,0x5a5958565755545351526869676566504f4e4c4d63646260615e5f5d5b5c3c3b3a3839494b4a474844464542433f41403d3e0f0e0d0c0b1c1e1d1b1a17191816151214131110070a090806282726252435373634333032312f2e2b2d2c2a29202322211f020504030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p13:Rename 7 false:=⟨0x15e888,0x133a88,0x555453525168696766655a595857565e5f5d5c5b4f504e4d4c646362616044464543423b3c3a39384b494a4847403f413e3d3032312f2e272826252437353634332c2b2d2a29222023211f17191816150e0f0d0c0b1e1c1d1b1a131214111009070a0806040205030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p14:Rename 7 false:=⟨0xecc88,0xecc88,0x54555352514f504e4d4c5e5f5d5c5b5a59585756686967666563646261603b3a3c393844454643423f40413e3d494b4a484727262825243031322f2e2b2c2d2a293537363433202221231f0e0d0f0c0b171819161512131411101c1e1d1b1a0709080a06020403050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p15:Rename 7 false:=⟨0x173881,0x173881,0x686967656655545351525a595856575f5e5d5b5c64636260614f504e4c4d46444542434b494a47483b3c3a383940413f3d3e19171816151e1c1d1b1a0e0f0d0c0b1314121110090a0708063230312f2e373536343327282625242c2d2b2a29222320211f040502030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p16:Rename 7 false:=⟨0x1ab888,0x1ab888,0x68696766655a59585756555453525164636261605f5e5d5c5b504f4e4d4c4b494a484746444543423c3b3a393841403f3e3d37353634333230312f2e28272625242d2c2b2a29232220211f1e1c1d1b1a19171816150f0e0d0c0b14131211100a09070806050402030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p17:Rename 7 false:=⟨0x1a3a81,0x19d881,0x6364626061595a585657504f4e4c4d69686765665f5e5d5b5c55545351524a494b4748413f403d3e3c3a3b383946454442431d1c1e1b1a14121311100f0d0e0c0b19181716150a0807090636353734332d2b2c2a2928262725243231302f2e232120221f050302040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p18:Rename 7 false:=⟨0x1a5681,0x1a5681,0x646362606169686765665f5e5d5b5c595a585657504f4e4c4d55545351524a4b49474841403f3d3e46454442433c3a3b38391d1e1c1b1a141312111019181716150f0d0e0c0b0a0809070636373534332d2c2b2a293231302f2e2826272524232122201f050304020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p19:Rename 7 false:=⟨0x12e688,0x12e688,0x5f5e5d5c5b646362616069686766654f504e4d4c5455535251595a58575640413f3e3d45464443424a4b4948473a3b3c39382c2d2b2a293132302f2e36373534332627282524212223201f131412111018191716151d1e1c1b1a0d0e0f0c0b08090a0706030405020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p20:Rename 7 false:=⟨0x173888,0x173888,0x686967666555545352515a595857565f5e5d5c5b64636261604f504e4d4c46444543424b494a48473b3c3a393840413f3e3d3230312f2e373536343327282625242c2d2b2a29222320211f19171816151e1c1d1b1a0e0f0d0c0b1314121110090a070806040502030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p21:Rename 7 false:=⟨0xe6a81,0x11dc81,0x504f4e4c4d595a585657636462606154555351525e5f5d5b5c68696765663a3c3b38393f41403d3e494a4b474844454642430d0f0e0c0b12141311101c1d1e1b1a171819161507080a090626282725242b2d2c2a2935363734333031322f2e202123221f020305040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p22:Rename 7 false:=⟨0x11dc81,0xe6a81,0x4f504e4c4d5e5f5d5b5c54555351526364626061595a58565769686765663f40413d3e3a3b3c383945444642434a494b474812131411100d0e0f0c0b18171916151d1c1e1b1a0807090a062b2c2d2a2926272825243130322f2e3635373433212022231f030204050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p23:Rename 7 false:=⟨0xe5c81,0xe5c81,0x4f504e4c4d54555351525e5f5d5b5c595a585657636462606168696765663a3b3c38393f40413d3e4445464243494a4b47480d0e0f0c0b121314111017181916151c1d1e1b1a0708090a0626272825242b2c2d2a293031322f2e3536373433202122231f020304050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def r70p24:Rename 7 false:=⟨0x174681,0x174681,0x69686765665f5e5d5b5c646362606155545351525a595856574f504e4c4d46454442434b4a49474840413f3d3e3b3c3a383919181716151e1d1c1b1a13141211100e0f0d0c0b090a0807063231302f2e37363534332c2d2b2a292728262524222321201f040503020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq70,codeLen70] <;> decide +kernel⟩
def seal71:=sealJump static71 tableEq71 nd71 0x7222d472800a13b2d492000e9301429320d493000cc3800050d358b38018a3a00060c356730006d3800070c15671800cd2800ad3000ed2801a92a1c8330188338018a381daa28006a28008a3801263818a33800673001251800e62b1ca43018a43801692a146d3818a71824c7181ca61801ac3824e51800a3300d693828e618018a22016928008a30016a3001ab3000cd38008c380d272801493001693200000c2ce61800c33801463800c522018b30000c2801262a00ad38000b2800a3382ce620018b2830e628006c3001493a00ed302d273028e620116a380d4938316728018b3801262000c93800c538006a302ce62800672801ab3801272a0007320169381cc418006b30006930312728000c30016930000a2a000c380187282d47301ca4182d4938006a38292728008b30018928008b3801693a006b38000a3200043000043800e62a000a3a0d6a3800692801262801a93800a73000c72800072a24e61800ac3800062a000a3031673000662801493831273001472801273229273001272000092818a418018930018618006c3801473030e618016a380069381cc520000a38016728000e2801662801a73000050a00060a18e51800070a24e62800a41801893801661814e618000b30014618016718000930018718014620000b3801662000093800ab3800092a00000a012728016720000932000620018730012618000e3000093a01273000a71801472000e620000e38000720000d3001471800c71800002000c41800033000a6180003381cc51800032801271800e52000e41800c520000520000d3801673000041800053000053800e61800063800e51800c51800e628000000000618000718000518000728000628000730000018000028000030000038
def r71p0:Rename 7 true:=⟨0x1ac4c8,0x1ac4c8,0x939290918f8e8d8b8c8a898887858684838280817f7e7d7b7c7a797877757674735d5c5b5a595857565554535251504f4948474645447271706f6e6d6c6b6a6968676665644e4d4c4b4a636261605f5e434240413f3e3d3b3c3a39383637352f2e2d2c2b34333231302a292826272524232122201f1e1c1d1b1a19171816100f0e0d0c15141312110b0a09070806050402030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p1:Rename 7 true:=⟨0x174688,0x174688,0x8887868584838d8c8b8a89939291908f8e7d7c7b7a798281807f7e7778767574736d6c6b6a697271706f6e6768666564626361605f5e58575655545d5c5b5a59525351504f4d4e4c4b4a4849474645443e3d3c3b3a434241403f383937363533343231302e2f2d2c2b292a282726251f1e1d1c1b2423222120191a18171614151312110f100e0d0c0a0b09080705060403020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p2:Rename 7 true:=⟨0x1ab888,0x1ab888,0x939192908f8e8c8d8b8a898886878584837271706f6e6d6c6b6a69636261605f5e8281807f7e7d7c7b7a7968676665647877767574735d5b5c5a5958565755544e4d4c4b4a535251504f494846474544434142403f3e3c3d3b3a343332313039383736352f2e2c2d2b2a292728262524222321201f1d1e1c1b15141312111a19181716100f0d0e0c0b0a08090706050304020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p3:Rename 7 true:=⟨0x166688,0x135688,0x8788868584837d7c7b7a797778767574738d8c8b8a898281807f7e939291908f8e6c6d6b6a6967686665647271706f6e626163605f5e5758565554525351504f5d5c5b5a594d4c4e4b4a4847494645443d3e3c3b3a3839373635434241403f33323431302e2d2f2c2b29282a2726251e1f1d1c1b191a181716242322212014131512110f0e100d0c0a090b080705040603020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p4:Rename 7 true:=⟨0x135688,0x166688,0x7877767574738281807f7e929391908f8e7d7c7b7a798d8c8b8a8987888685848368676665647172706f6e6c6d6b6a69616362605f5e535251504f5c5d5b5a5957585655544c4e4d4b4a4749484645443938373635424341403f3d3e3c3b3a32343331302d2f2e2c2b282a292726251a1918171623242221201e1f1d1c1b13151412110e100f0d0c090b0a080704060503020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p5:Rename 7 true:=⟨0x12a788,0xae708,0x7775767874737b7c7d7a79878586888483525153504f575658555447484649454467666865646c6b6d6a694c4d4e4b4a616260635f5e8280817f7e8d8b8c8a895c5d5b5a597172706f6e929390918f8e38363739353d3b3c3e3a2d2e2c2f2b3233313430424340413f282926272a251917181a161e1c1d1f1b0e0f0d100c13141215112324212220090a07080b04050203060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p6:Rename 7 true:=⟨0x115788,0xa6748,0x757776787473525153504f4748464945447b7c7d7a79575658555487858688848366676865644c4d4e4b4a6c6b6d6a69616062635f5e8082817f7e5c5d5b5a598d8b8c8a897170726f6e929093918f8e36383739352d2e2c2f2b3d3b3c3e3a3231333430424043413f282629272a251719181a160e0f0d100c1e1c1d1f1b1312141511232124222009070a080b04020503060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p7:Rename 7 true:=⟨0xa5788,0xa5788,0x474846494544525153504f75777678747357565855547b7c7d7a798587868884834c4d4e4b4a66676865646b6c6d6a69606162635f5e5c5d5b5a598082817f7e8b8d8c8a897071726f6e909293918f8e2d2e2c2f2b36383739353b3d3c3e3a3132333430404243413f262829272a250e0f0d100c1719181a161c1e1d1f1b1213141511212324222007090a080b02040503060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p8:Rename 7 true:=⟨0x172708,0x172708,0x8885868784838b8c8d8a89939091928f8e58565755545d5b5c5a594849464745446d6b6c6a697270716f6e4d4e4c4b4a626360615f5e7d7b7c7a798280817f7e525351504f67686665647778757674733e3b3c3d3a434041423f2e2f2c2d2b33343132303839363735292a262728251f1c1d1e1b24212223200f100d0e0c1415121311191a1718160a0b07080905060203040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p9:Rename 7 true:=⟨0x156708,0x132748,0x85888687848358565755544849464745448b8c8d8a895d5b5c5a59939091928f8e6b6d6c6a694d4e4c4b4a7270716f6e626063615f5e7b7d7c7a79525351504f8280817f7e67666865647775787674733b3e3c3d3a2e2f2c2d2b434041423f3331343230383639373529262a2728251c1f1d1e1b0f100d0e0c2421222320141215131119171a18160a070b080905020603040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p10:Rename 7 true:=⟨0xae708,0x12a788,0x48494647454458565755548588868784835d5b5c5a598b8c8d8a89909391928f8e4d4e4c4b4a6b6d6c6a697072716f6e606263615f5e525351504f7b7d7c7a798082817f7e66676865647577787674732e2f2c2d2b3b3e3c3d3a404341423f3133343230363839373526292a2728250f100d0e0c1c1f1d1e1b2124222320121415131117191a1816070a0b080902050603040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p11:Rename 7 true:=⟨0x1744c8,0x1744c8,0x8887858684838d8b8c8a89939290918f8e7d7b7c7a798280817f7e77787576747358575655545d5c5b5a59525351504f4849474645446d6c6b6a697271706f6e67686665644d4e4c4b4a626361605f5e3e3d3b3c3a434240413f38393637352e2f2d2c2b3334323130292a282627251f1e1c1d1b2423212220191a1718160f100e0d0c14151312110a0b09070805060402030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p12:Rename 7 true:=⟨0x1664c8,0x1354c8,0x8788858684837d7b7c7a797778757674738d8b8c8a898280817f7e939290918f8e5758565554525351504f5d5c5b5a594847494645446c6d6b6a6967686665647271706f6e4d4c4e4b4a626163605f5e3d3e3b3c3a3839363735434240413f2e2d2f2c2b333234313029282a2627251e1f1c1d1b191a17181624232122200f0e100d0c14131512110a090b070805040602030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p13:Rename 7 true:=⟨0x12e4c8,0x12e4c8,0x7778757674737d7b7c7a798788858684838280817f7e8d8b8c8a89929390918f8e525351504f57585655545c5d5b5a5947484946454467686665646c6d6b6a697172706f6e4c4d4e4b4a616263605f5e38393637353d3e3b3c3a424340413f2d2e2f2c2b323334313028292a262725191a1718161e1f1c1d1b23242122200e0f100d0c1314151211090a0b070804050602030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p14:Rename 7 true:=⟨0x12b588,0xae8c8,0x7776757874737c7b7d7a7987868588848367666865646c6b6d6a69616260635f5e525153504f57565855544c4d4e4b4a4748464945448281807f7e8d8c8b8a897172706f6e5c5d5b5a59929391908f8e38373639353d3c3b3e3a32333134302d2e2c2f2b424341403f282927262a251918171a161e1d1c1f1b13141215110e0f0d100c2324222120090a08070b04050302060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p15:Rename 7 true:=⟨0x11d588,0xa6ac8,0x7677757874736766686564616260635f5e7c7b7d7a796c6b6d6a69878685888483515253504f4c4d4e4b4a57565855544746484945448182807f7e7172706f6e8d8c8b8a895c5b5d5a59929193908f8e373836393532333134303d3c3b3e3a2d2c2e2f2b424143403f282729262a251819171a1613141215111e1d1c1f1b0e0d0f100c232224212009080a070b04030502060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p16:Rename 7 true:=⟨0xe5588,0xa5cc8,0x616260635f5e67666865647677757874736c6b6d6a697c7b7d7a798687858884834c4d4e4b4a515253504f56575855544647484945447172706f6e8182807f7e8c8d8b8a895b5c5d5a59919293908f8e323331343037383639353c3d3b3e3a2c2d2e2f2b414243403f272829262a2513141215111819171a161d1e1c1f1b0d0e0f100c222324212008090a070b03040502060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p17:Rename 7 true:=⟨0x12acc8,0xee508,0x7775787674737b7d7c7a79878588868483525351504f57585655544748494645448280817f7e8d8b8c8a895c5d5b5a59929390918f8e67666865646c6b6d6a694c4d4e4b4a7172706f6e616260635f5e38363937353d3b3e3c3a2d2e2f2c2b424340413f32333134302829262a272519171a18161e1c1f1d1b0e0f100d0c23242122201314121511090a070b0804050206030100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p18:Rename 7 true:=⟨0x11ab88,0x9eb08,0x7675777874736667686564616062635f5e515253504f4c4d4e4b4a4746484945447c7b7d7a796c6b6d6a6957565855548786858884838180827f7e7170726f6e5c5b5d5a598d8c8b8a89929190938f8e373638393532313334302d2c2e2f2b3d3c3b3e3a424140433f282726292a251817191a1613121415110e0d0f100c1e1d1c1f1b23222124200908070a0b04030205060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p19:Rename 7 true:=⟨0x113b88,0x9e948,0x757677787473515253504f47464849454466676865644c4d4e4b4a616062635f5e7b7c7d7a7957565855546c6b6d6a698785868884838081827f7e5c5b5d5a597170726f6e8d8b8c8a89929091938f8e36373839352d2c2e2f2b32313334303d3b3c3e3a424041433f282627292a251718191a160e0d0f100c13121415111e1c1d1f1b23212224200907080a0b04020305060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p20:Rename 7 true:=⟨0x9cb88,0x9cb88,0x4647484945444c4d4e4b4a606162635f5e515253504f666768656475767778747356575855546b6c6d6a697b7c7d7a798586878884835b5c5d5a597071726f6e8081827f7e8b8c8d8a89909192938f8e2c2d2e2f2b313233343036373839353b3c3d3e3a404142433f262728292a250d0e0f100c12131415111718191a161c1d1e1f1b21222324200708090a0b02030405060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p21:Rename 7 true:=⟨0x1a5688,0x1a5688,0x929391908f8e8281807f7e7877767574738d8c8b8a897d7c7b7a798887868584837172706f6e68676665646d6c6b6a69636162605f5e5c5d5b5a59535251504f58575655544e4c4d4b4a494748464544424341403f39383736353e3d3c3b3a34323331302f2d2e2c2b2a282927262523242221201a191817161f1e1d1c1b1513141211100e0f0d0c0b090a080706040503020100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p22:Rename 7 true:=⟨0xe2b88,0x9dd08,0x616062635f5e66676865647675777874734c4d4e4b4a515253504f4647484945446c6b6d6a697c7b7d7a7956575855548687858884837170726f6e8180827f7e5b5c5d5a598c8d8b8a89919290938f8e323133343037363839352c2d2e2f2b3c3d3b3e3a414240433f272826292a2513121415111817191a160d0e0f100c1d1e1c1f1b22232124200809070a0b03040205060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p23:Rename 7 true:=⟨0xd4b88,0x9cd48,0x606162635f5e4c4d4e4b4a4647484945446667686564515253504f7675777874736b6c6d6a6956575855547c7b7d7a798685878884837071726f6e5b5c5d5a598180827f7e8c8b8d8a89919092938f8e31323334302c2d2e2f2b37363839353c3b3d3e3a414042433f272628292a2512131415110d0e0f100c1817191a161d1c1e1f1b22212324200807090a0b03020405060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p24:Rename 7 true:=⟨0x162788,0xb5708,0x8785868884837b7c7d7a797775767874735756585554525153504f4847464945446c6b6d6a6967666865644d4c4e4b4a626160635f5e8d8b8c8a898280817f7e5d5c5b5a597271706f6e939290918f8e3d3b3c3e3a38363739352e2d2c2f2b3332313430434240413f292826272a251e1c1d1f1b1917181a160f0e0d100c141312151124232122200a0907080b05040203060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p25:Rename 7 true:=⟨0x154788,0xb4748,0x85878688848357565855544847464945447b7c7d7a79525153504f7775767874736b6c6d6a694d4c4e4b4a6766686564626061635f5e8b8d8c8a895d5c5b5a598280817f7e7270716f6e939092918f8e3b3d3c3e3a2e2d2c2f2b38363739353331323430434042413f292628272a251c1e1d1f1b0f0e0d100c1917181a16141213151124212322200a0709080b05020403060100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p26:Rename 7 true:=⟨0x193948,0x193948,0x909192938f8e5b5c5d5a594946474845447071726f6e4e4c4d4b4a636061625f5e8081827f7e535152504f68666765647875767774738b8c8d8a8958565755546d6b6c6a697d7b7c7a79888586878483404142433f2f2c2d2e2b343132333039363738353e3b3c3d3a2a26272829252122232420100d0e0f0c15121314111a171819161f1c1d1e1b0b0708090a06020304050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p27:Rename 7 true:=⟨0xb3948,0x153988,0x4946474845445b5c5d5a59909192938f8e4e4c4d4b4a7071726f6e606361625f5e535152504f8081827f7e666867656475787677747358565755548b8c8d8a896b6d6c6a697b7d7c7a798588868784832f2c2d2e2b404142433f313432333036393738353b3e3c3d3a262a27282925100d0e0f0c21222324201215131411171a1819161c1f1d1e1b070b08090a02060304050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p28:Rename 7 true:=⟨0x9e948,0x113b88,0x4649474845444e4c4d4b4a606361625f5e5b5c5d5a597071726f6e909192938f8e515352504f66686765648081827f7e75767877747356585755546b6d6c6a698b8c8d8a897b7c7d7a798586888784832c2f2d2e2b3134323330404142433f36373938353b3c3e3d3a26272a2829250d100e0f0c1215131411212223242017181a19161c1d1f1e1b07080b090a02030604050100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p29:Rename 7 true:=⟨0x173508,0x1728c8,0x8886858784838c8b8d8a89939190928f8e6d6b6c6a697270716f6e626360615f5e58565755545d5b5c5a594d4e4c4b4a4849464745447d7c7b7a798281807f7e6768666564525351504f7778767574733e3c3b3d3a434140423f33343132302e2f2c2d2b3839373635292a272628251f1d1c1e1b242221232014151213110f100d0e0c191a1817160a0b08070905060302040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p30:Rename 7 true:=⟨0x15e508,0x132ac8,0x8688858784836d6b6c6a69626360615f5e8c8b8d8a897270716f6e939190928f8e56585755544d4e4c4b4a5d5b5c5a594846494745447c7d7b7a7967686665648281807f7e525153504f7776787574733c3e3b3d3a3334313230434140423f2e2c2f2d2b383739363529272a2628251d1f1c1e1b141512131124222123200f0d100e0c19181a17160a080b070905030602040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
def r71p31:Rename 7 true:=⟨0xee508,0x12acc8,0x626360615f5e6d6b6c6a698688858784837270716f6e8c8b8d8a89919390928f8e4d4e4c4b4a56585755545b5d5c5a5946484947454467686665647c7d7b7a798182807f7e515253504f76777875747333343132303c3e3b3d3a414340423f2c2e2f2d2b373839363527292a26282514151213111d1f1c1e1b22242123200d0f100e0c18191a1716080a0b070903050602040100,by decide +kernel,by decide +kernel,by
  simp only [tabCheck,codeTableEq71,codeLen71] <;> decide +kernel⟩
set_option maxRecDepth 15000 in
def v0:=seal21 0x7 0x1 [] (expandW 5 0xea40e4aa) (by decide +kernel)
set_option maxRecDepth 15000 in
def v1:=seal30 0xf 0x1 [] (expandW 14 0xea13954d03394a7181c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v2:=seal31 0x3ff 0x1 [] (expandW 7 0x1d6b52fd29a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v3:=seal40 0x1fff 0x1 [] (expandW 12 0x75a051ae32280d11a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v4:=seal41 0x1ffffff 0x1 [] (expandW 26 0x3a844318daa8ab15400a3560549ae5182) (by decide +kernel)
set_option maxRecDepth 15000 in
def v5:=seal50 0x7fffffff 0x1 [] (expandW 77 0x1d61944d132355b1c934e168718ce407540806c9811743529d0a80b93ea729d74466cb01986935c64502e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v6:=seal51 0x7ffffffffffff 0x1 [] (expandW 445 0x1d5801d511af33df8ea2ed0098143a0269365d41b5da1ca30481501141229341b3a2eab6917547b405b9b308d69a73a6085c841e4ed266d0156cf95cea5243100ce75074f6fb9b7b2b7680adf06aa769c4a1b74c16d213736a09b4396e5411aa7506025866a5ca61894f3b4fe39da7ece769fd39da7f9bced3f63cea3f586e0189ea4190e98db417186532ecd553361ea57dea1b603134f37e19a6da718e6a9884d940f0a6cd52cd480c553a474c24c33468ee6c074822980c00cba032738b0c062ad021d4160a5034e2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v7:=seal60 0x1fffffffffffffff 0x2000002001 [] (expandW 18 0xea26a190268ad36691c32e39129a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v8:=seal60 0x1fffffffffffffff 0x40002000001 [] (expandW 18 0xebc865238d1b96cdc2064d39129a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v9:=seal60 0x1fffffffffffffff 0x42000000001 [] (expandW 18 0x3af21810278d15b370c9ae39129a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v10:=seal60 0x1fffffffffffffff 0x2000000000201 [] (expandW 18 0xea26a290f5db4d9a44e02339129a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v11:=seal60 0x1fffffffffffffff 0x4000002000001 [] (expandW 18 0xebc865228dcb4d9a47081939129a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v12:=seal60 0x1fffffffffffffff 0x2002001 [] (expandW 24 0xea2e3548ba62dcda245603864c8024689168c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v13:=seal60 0x1fffffffffffffff 0x2000000201 [] (expandW 28 0x1d623f42b58ce820e8c42c609432304bd366911b8462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v14:=seal60 0x1fffffffffffffff 0x4000200001 [] (expandW 28 0x1d623f42b58ce820e8c42c609432304bd366911b8462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v15:=seal60 0x1fffffffffffffff 0x2000000021 [] (expandW 32 0x7580c8aa3fa0858853a656d28ced66d064e71a336691934462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v16:=seal60 0x1fffffffffffffff 0x4002000001 [] (expandW 32 0x7580c8aa3fa0858853a656d28ced66d064e71a336691934462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v17:=seal60 0x1fffffffffffffff 0x4002000000001 [] (expandW 32 0x7588fd0ad633a083a310b18250c8c13351796cd23cc2348e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v18:=seal60 0x1fffffffffffffff 0x2004000000001 [] (expandW 36 0xeb0211547f410b10a74cada519dacda0c9ce33517b6cd22d1c348e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v19:=seal60 0x1fffffffffffffff 0x200021 [] (expandW 38 0xeac804f2af68865d5160c6229a01f44a11748cc30e16dd36691030462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v20:=seal60 0x1fffffffffffffff 0x2000201 [] (expandW 38 0xeac804f2af68865d5160c6229a01f44a11748cc30e16dd36691030462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v21:=seal60 0x1fffffffffffffff 0x2000000020001 [] (expandW 50 0x75674d52336e9a49d2796220680a69c815cd0a9a107a0c1a6e6f1a3d1c5eb969a4e691380ca2e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v22:=seal60 0x1fffffffffffffff 0x400000002000001 [] (expandW 50 0xeb1d3548025b749c32e347348d014d56a7b17b5b1ad61c009a6a1dd16f1a372d27348e10328022) (by decide +kernel)
set_option maxRecDepth 15000 in
def v23:=seal60 0x1fffffffffffffff 0x42000000000001 [] (expandW 77 0x3aca3a6158d39ac6bc387a72009f28929a53717b3488d24ed96802044d30ac7d5b21abf3e58c5955dc467a153337aa2496e2f6cb4d273489c046942c2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v24:=seal60 0x1fffffffffffffff 0x2000000000021 [] (expandW 89 0x7527299ad36fc4efb50a680916eba9b0c8916e320a19d466f8881cde2749a56525619698699f14c5b78aaba64a0e183509ce346eda6cd6889c065173133768c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v25:=seal60 0x1fffffffffffffff 0x2000021 [] (expandW 91 0xebc0cd229aa377d0c9a37e2a881dcce897300d08daa16f1a37016b348cd286fa6930c92ca2cda0f600ea612c634466cc6de47262dcde3448dc064d322e62241798c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v26:=seal60 0x1fffffffffffffff 0x200201 [(v25,some r60p0)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v27:=seal60 0x1fffffffffffffff 0x4000000200001 [(v24,some r60p0)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v28:=seal60 0x1fffffffffffffff 0x2400000000001 [] (expandW 96 0x3a84318d498611acadee0cd6e1142a83cd0e2d51d8e9497962206baa1d06b20ab45a86669a081aee6a102073b35d301a9cde347b62fe06304acf974ed192e345ed969244e0326a2e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v29:=seal60 0x1fffffffffffffff 0x400002000000001 [(v28,some r60p1)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v30:=seal60 0x1fffffffffffffff 0x6000000001 [] (expandW 99 0x3ac0528bd4234fad72f79c08e5263d60eb0773a9ac3599875a2a8e18164b7cd73348cc349dbe13903ed82751b60ad4588d76a132841869a26cd13c68bc446935c8b989933390c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v31:=seal60 0x1fffffffffffffff 0x6000000000001 [] (expandW 306 0xeac0251a3d7b9d33b9535b8d39718908d41f1251a3c7ead3be49da1eb3b58c03ecacae80f0d4cf65910373141e519949ca36b2faa349a1c78b044bb8262961d060c5651db2c34a8c407474c0ab5d072ba868c6406dc7959b71d17b08d222b317eca1a61339d0727a068c4623c0707c8306600d66dd36cb7ba80acc495830da376c0ccb19b180c366a3b030d52ca023feba68efd2235fac7d1005666bcb4c756528585a8e99350e60999b9d5508d63d4374c65d366d1788ecb01c270d287989933250c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v32:=seal61 0x7ffffffffffffffffffffff 0x7 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v33:=seal61 0x7ffffffffffffffffffffff 0x403 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v34:=seal61 0x7ffffffffffffffffffffff 0x4000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v35:=seal61 0x7ffffffffffffffffffffff 0x4000005 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v36:=seal61 0x7ffffffffffffffffffffff 0x4000401 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v37:=seal61 0x7ffffffffffffffffffffff 0x8000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v38:=seal61 0x7ffffffffffffffffffffff 0xc000001 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v39:=seal61 0x7ffffffffffffffffffffff 0x80000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v40:=seal61 0x7ffffffffffffffffffffff 0x84000001 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v41:=seal61 0x7ffffffffffffffffffffff 0x800000000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v42:=seal61 0x7ffffffffffffffffffffff 0x800004000001 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v43:=seal61 0x7ffffffffffffffffffffff 0x1000000000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v44:=seal61 0x7ffffffffffffffffffffff 0x1000004000001 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v45:=seal61 0x7ffffffffffffffffffffff 0x10000000000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v46:=seal61 0x7ffffffffffffffffffffff 0x10000004000001 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v47:=seal61 0x7ffffffffffffffffffffff 0x20000000000003 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v48:=seal61 0x7ffffffffffffffffffffff 0x20000004000001 [] (expandW 1 0xea4) (by decide +kernel)
set_option maxRecDepth 15000 in
def v49:=seal61 0x7ffffffffffffffffffffff 0x3 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v50:=seal61 0x7ffffffffffffffffffffff 0x405 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v51:=seal61 0x7ffffffffffffffffffffff 0x4000001 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v52:=seal61 0x7ffffffffffffffffffffff 0x8000005 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v53:=seal61 0x7ffffffffffffffffffffff 0x80000401 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v54:=seal61 0x7ffffffffffffffffffffff 0x88000001 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v55:=seal61 0x7ffffffffffffffffffffff 0x800000000401 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v56:=seal61 0x7ffffffffffffffffffffff 0x800008000001 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v57:=seal61 0x7ffffffffffffffffffffff 0x1000000000005 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v58:=seal61 0x7ffffffffffffffffffffff 0x1000080000001 [] (expandW 4 0x1d60aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v59:=seal61 0x7ffffffffffffffffffffff 0x1800000000001 [] (expandW 5 0x3ad22aa9a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v60:=seal61 0x7ffffffffffffffffffffff 0x210000000000001 [] (expandW 32 0xebce8511441e27d11ad3baba04b6d8b09e3864d7042) (by decide +kernel)
set_option maxRecDepth 15000 in
def v61:=seal61 0x7ffffffffffffffffffffff 0x10000000040001 [] (expandW 43 0x3af3a6304d19730845282674bbdb0c34b6e870037403a668a5143971613470cb9862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v62:=seal61 0x7ffffffffffffffffffffff 0x10000020000001 [] (expandW 43 0x3af3a6304d19730845282674bbdb0c34b6e870037403a668a5143971613470cb9862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v63:=seal61 0x7ffffffffffffffffffffff 0x400000000000000005 [] (expandW 43 0xebcea18f2d84624af83b0c206dd2080b74d83eba2cd1248b8863704bcb7308d862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v64:=seal61 0x7ffffffffffffffffffffff 0x400000000080000001 [] (expandW 43 0xebcea18f2d84624af83b0c206dd2080b74d83eba2cd1248b8863704bcb7308d862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v65:=seal61 0x7ffffffffffffffffffffff 0x400000800000000001 [] (expandW 44 0xebcea290f2d84624af83b0c206dd2080b74d83eba2cd1248b8863704bcb7308d862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v66:=seal61 0x7ffffffffffffffffffffff 0x40000010000000000001 [] (expandW 44 0x1d79414409a32e6108a57b6053099d2b696dd288037403a668a5143971613470cb9862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v67:=seal61 0x7ffffffffffffffffffffff 0x4005 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v68:=seal61 0x7ffffffffffffffffffffff 0x10000005 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v69:=seal61 0x7ffffffffffffffffffffff 0x80004001 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v70:=seal61 0x7ffffffffffffffffffffff 0x90000001 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v71:=seal61 0x7ffffffffffffffffffffff 0x800000004001 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v72:=seal61 0x7ffffffffffffffffffffff 0x800010000001 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v73:=seal61 0x7ffffffffffffffffffffff 0x10000000000401 [] (expandW 52 0x1d5a825b74e88c2137070482858049b11d097216489848c09450b1a251232738d19018a0c26c3d4c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v74:=seal61 0x7ffffffffffffffffffffff 0x10000008000001 [] (expandW 52 0x1d5a825b74e88c2137070482858049b11d097216489848c09450b1a251232738d19018a0c26c3d4c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v75:=seal61 0x7ffffffffffffffffffffff 0x11000000000001 [] (expandW 52 0x1d5a825b74e88c2137070482858049b11d097216489848c09450b1a251232738d19018a0c26c3d4c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v76:=seal61 0x7ffffffffffffffffffffff 0x20000000000005 [] (expandW 52 0x1d79006dd3a0a06370701b012268984740c322091411803cd1248b8464e3c24603111241e838c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v77:=seal61 0x7ffffffffffffffffffffff 0x20000080000001 [] (expandW 52 0x1d79006dd3a0a06370701b012268984740c322091411803cd1248b8464e3c24603111241e838c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v78:=seal61 0x7ffffffffffffffffffffff 0x20800000000001 [] (expandW 52 0x1d79006dd3a0a06370701b012268984740c322091411803cd1248b8464e3c24603111241e838c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v79:=seal61 0x7ffffffffffffffffffffff 0x20000000000000005 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v80:=seal61 0x7ffffffffffffffffffffff 0x20000000080000001 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v81:=seal61 0x7ffffffffffffffffffffff 0x20000800000000001 [] (expandW 52 0x1d79006dd3a0a0637070840b19a0e8186441228230079a2491708c9c7848c06282044482d0074c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v82:=seal61 0x7ffffffffffffffffffffff 0x800000010000000000001 [] (expandW 94 0x3abd08d81efe8397d0b2c5ea16c3619b06e241ea6c342d6b2b9be5a8c4da9a9ada5a701335310b36519b122c6a820125ecd4c2415a91c39613c68bd270ca9e2ba58b79416da954c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v83:=seal61 0x7ffffffffffffffffffffff 0x30000000000001 [] (expandW 909 0xeb4d46d451a875150ff95146d551a875559633d5579710025ea11a96dae5b613a2eafd8620954ce99849489a51284641dad03710ae74cdd208d32b55d2e91ad61885b9f7d24089197212247ce8b46c307aefa35ca684d32b0c917028899f5dfbe5212dd054261598a1b5c6d15183f77dcf70980d245d0611336bdf1afd6df3afc08d08526f38e1a6f88c4361a348785581f1994f0fe6b82a13ccae35a2a30c3d1a3caa346a2a228730519b6095ca9a151a73a1a941fc2a3c64f34862239a3618654f90ccb2a006a9354689279c008a69890d992b8ef54f49a12b63efba24136061246bb86a18330d430d226bb3246ad3646e1f2a8d841954461206202537c7f34c735278ca7567ec368a8a881b19c59df097761f34c29ca388c8c2638cefbfb9795f0ad9908fa0d18a33bf3ee5a59433603bb3142c1207608306f0b611c2ae8c61dd5055860d71130df6ef18c76e51ed876f5049060c4f6d9a741c74fb4644dcc3bbcb654446a1530c6536d412dba7446109b8384306949471e185078f0c9ce34640629898680744ca970e7c6212656153146c66c08c12a1fa1b943cc1980d2d950d073682caa19b6ef28d9ed80328bd9aabada826c08f50ba402c8247c988911b0a1b29bd39aa88986f80d1422e551e986db516d871951743a141236849a445450d8edba553dc46031105721648987a6637479d218b46034e22410eaa4f4531aa07cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v84:=seal70 0x3fbdef7b9cffff78fbffbdb3ff3 0x4100000000001001 [] (expandW 102 0x75a13b7a034d0239f5d0f55d1c4088e22dc251060967c8c31b41daca96ce235beeebf612711ca1a1370b38956f3bafa270f28c51b7216bea28a5a72fcc8094aa91094012c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v85:=seal70 0x3fbdef7b9cffff78bbffbdb2ff3 0x4100000000020001 [] (expandW 99 0xea46a897cbeaf95844d19726e69f66903b70d4cf12b4903a8822d9f547d6b44cee894be569730dcc57191983b13386307705b743aedd933a520d01f38956f345a99dd7d13865cb98b6ba21b78c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v86:=seal70 0x35ad673a9cfffc6098f739820b3 0x200004100000000000003 [] (expandW 63 0x3ab57df9aa533a56dd95ef1911a61b7461f6d731b0f9ce819803e4760ea7da1c86a674def1f3452e19095b75a798ae81a08b8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v87:=seal70 0x3ffffffffffffffffffffffffff 0x4100000000000001 [(v84,none),(v84,some r70p0),(v85,none),(v85,some r70p0),(v86,none),(v86,some r70p1)] (expandW 632 0xebc60323aa7c29a234fdadc3edae108fa06a61f4740d6a7f5590c6f6aa57314eced2a705dd375482c361580f9051fb4f14be65856cc2aebda305c91b712e6d61f1a878d2897d0df9818d1a4d7a38f4def9e34777d0a680b431b2e5019c6f74a5f25aa9488d0b7776a6b445181af86caa297ce9e2b616a610e8311b6a0470bd4d35c4d88d8cb29576f4d7a1ab8d19085d726df7d444e1c7fcfb8f5340491fca6eade31c361c684df09347f51c2d5cc5bdf5ce90723fadbbfadbbe721905b0d499ba407d456bd78fd28535c4228da4d45c3571346994b46f78bee94df9a5efddd830aaf54c0e35f2668e9dde37a265873575a4d52760c69b5c4de358cbeee89bd4d1bfa9aa36c199bd349bf25f2d56dd7dd39d1bc4dfb9b0651e0c280e437dc065feaeecae545c75c12e12d316f53358c6c747d7ba775f44f1c32cdfd5df98afb64b7692382564920340cd09a0d368da82805b18618dcd09188114cec6b5f0d524304ce7dfd5498ba3881902fb69130b01ad9f3945aa55bc99c32a3147202a7cf06a837aa8a7d557404a07161373475111d118443194a3a384d90b183edeb54be4ce9ddcd13c68adfabb864d7236715db1290c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v88:=seal70 0x3ffffffffffffffffffffffffff 0x4000001000000001 [] (expandW 1239 0x75e328c346a2d1a68cefa852a90a6a640ca89a31a3a216586b2d8804acab1926aacdfa740c2c7e4b5bcb199fcb1ed9956191cc4a40c129b8eb46e6b12e50aaa3d6ab237d7a8df4eb19dd818c61a5d83ed3ca6a99e5aa53dcb72c0955c68e999c50c54b189d8187ec24908fa074e4aaa41dc4d5733f96c2462ed142aee7a8b7ec30e5524a65338eed8dd863c4b2b3535b890a901985330621d305306aaad0639275d2eb5ac1ab3a4ac0850e1aef6849b833444df71506a5a404e623efa6ba62f52971204dbcc1be5b66a88a82aa3345624aa598a96902d02c57118b6c33778146a66f4b54b12efa8fb6b84234c84eb0d4c3e8e81ad4bde297ce96ab19a3864ccadd9da54d6a2a3b83dd87a945482c1d10e590f8daaa2c2552032ac2d5cc5754e21ae301ae268d32968dee5e37694d57ea6fddd830ac9a1329c6be4c9ed1d3c6ebd966e15d6b62349d831a7c13f95e4cf1a7a9aa5bda7a8091add97428a71595723719ee9fd588d14c1ff19935f3c70a5bdd32234cfaa80ce3e61e352e5fdd3342550b9148bbc9ee0553ccfbf662354de18fec2967d862e681968363352a1ae336ee2bd152bdfd59883b6977a037065bd6a970f9332fd90a40a3ae09709698b8a981643cd31c4d7496d6b03ac90540e7660c22646a1ef1e900abf577e62bec0c7744cbb9ec3f475d927ec261d5743faf78e1966fecce276c0c1761fba4e1fcd3c34a4bee927362064ab0f3471aaf72e6a6b185143569e39b864bb338a5ba119a89a14a46e752c4945cde557619175431c9f981f19295213f5ea143db369603804868b51f39d155ee9e326a8c53e54d1191a9531b4818634868f8ec83544be5ab32b0d1b80ca6e79aa9c48a50dabadeda4982b10f80c63e39e6b1ad1bb29e9936501961b98b1ca56e0ff621c71668ca7413439c852099a0712f959ad133981b2b9898b6d184dd2484c069b9d411db08431a9eb9a189118eea611a60a93492430523f0795262e8e20708beda44a20d2cf9c18aa8b5338654620c289df11081087e8df0d1b3bf0961d4f6f95d528da1281928ffa1a702a184b333d3b531888987aa2d9c6c0239f51c1a5a0c4ab79ca7b7610346288e348c8a50353291d103eafd8f5096019a3a8e40a8140314221eaaad90b185eb5ca97c9e99d39bc68dcb7eaee10326a36716ed6b190c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v89:=seal70 0x3ffffffffffffffffffffffffff 0x100000000010001 [(v88,some r70p0)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v90:=seal70 0x3ffff7bdfffe2def7d0fffff7fb 0x40000200000080000001 [] (expandW 102 0xeb40efc4c37684a064fbaa9daa446268d812505bab4bcf486fe8967949f8f5adbe19178c014830abd566736488d4628024a0426c85526f5d2cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v91:=seal70 0x3fffe739fffe2def7d0ffffe7fb 0x200000000200000080000001 [] (expandW 104 0x1d41aa5599ceee6bc35912ba4662354418f0ddb45833be4c4f40e576668979cd9ddab3112aba35cc4c418c049a335e6d65422904a2aed92b12ec052748e511812309449a70e8d5598495b39af39dd188aedcc51668c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v92:=seal70 0x37bde739fffe2def7d0ffffe7fb 0x200040080000001 [] (expandW 95 0xeb4072bb46ed0966926eaa4b52985bf74140b7569d9e90dfd12b7293f1e8565d312f1800e832acd64ab97862346225021a424a26f5d4cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v93:=seal70 0x37bde739fffe2ce73d0ffffe7fb 0x200000080020001 [] (expandW 108 0x1d40cdd35156cbe9573bb7f5f7f6479bdf38d319dea0d763a9320c2855ccc25f775f2944466eaa149d86486c6c608cceae1ea08c24945d0c4081226816f9d0d8135383642f84ccf157236ebe91e5cc5714c18c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v94:=seal70 0x3ffffffffffffffffffffffffff 0x200000080000001 [(v90,none),(v90,some r70p2),(v90,some r70p3),(v91,none),(v91,some r70p3),(v91,some r70p2),(v92,none),(v92,some r70p2),(v92,some r70p3),(v93,none),(v93,some r70p2),(v93,some r70p3)] (expandW 260 0x75a168a89a873fb43f7e8c8363cb9b63c7063a36f82fa2a23e11b47e1e31b75f7c237c908d33298330269668d2a3291dd48a8a4d36a56792bee243db259dd08d51351209876a8ed5282d5430973190c5450546d174710228176ad88c16a50c0613e922da024b88414a174b3e704d55d253e8dca316531ea2003e2891e56cc03493b61296c9226f68ea9ba0414421c82a906df108f5442c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v95:=seal70 0x3ffff7bdfffe1def7d07ffffffb 0x100040000000801 [] (expandW 102 0x3ad03bf130dda128193eeaa76a91189a36049416ead2f3d21bfa259e527e3d6b6f8645e300520c2af5599cd9223518a0091467c9a4a26f5d2cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v96:=seal70 0x3ffff7bdfffe1ce73d07ffffffb 0x40000100000000000801 [] (expandW 99 0x75a737c0c37684a06485029daa446068d1474426939e90dfd12c7293f1ea5b7c31af18029064c56ab9652511a314012502134944deba02c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v97:=seal70 0x3fffe739fffe1ce73d07ffffffb 0x200000000100000000000801 [] (expandW 108 0xea0d52acce77735e1ac895d23311aa20c6713a196245233bc9109a43dc335e24c492bac30319a25e736776acc548ae8d731310630eee9b591b6a607159ca5ee174082c4690c09184a24d38746a6cd1354ab943250c4576e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v98:=seal70 0x37bde739fffe1ce73d07fffeff9 0x100000000020801 [] (expandW 104 0x3ab5ca3ed52ae6ceedf57dfd91e6f7ce76f545d04345a3a9320c1855ccc25f775ea944463eaa24c1c10492a363ab9a823092517431020489a05be5435b6a60648ab644ccf157236ebe91e5cc5b4ce8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v99:=seal70 0x3ffffffffffffffffffffffffff 0x100000000000801 [(v95,none),(v95,some r70p2),(v95,some r70p3),(v96,none),(v96,some r70p2),(v96,some r70p3),(v97,none),(v97,some r70p3),(v97,some r70p2),(v98,none),(v98,some r70p2),(v98,some r70p3)] (expandW 257 0x1d669668d2a3291d42d100747f1d088d68e1f2cc03423544d6d5a715daa3b54bb56d0c25d46404642a368ba38cc210a984831c20c0833e902da02422534a17547ce09822fb75f79467d531ea20067cd632b660752bec521eda9677c93b71296d9226e922a12699256768ea9ba04144214ea6440a2afc5b442c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v100:=seal70 0x3ffffffffffffffffffffffffff 0x100000000000041 [(v94,some r70p4)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v101:=seal70 0x3ffffffffffffffffffffffffff 0x200001000000001 [(v99,some r70p4)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v102:=seal70 0x3fffffffffffff7bdf07bdef83d 0x1000020801 [] (expandW 106 0x3ad097ac034d4efddab68ba38811100f087113492a6cf9dab09184f54bb51c1404248d9e224aadfec6f3b50d3d56cc59c2d2a3399cce916518a36640c0632a9e2130acc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v103:=seal70 0x3ffffffffffffe739f0739cf83d 0x1000001801 [] (expandW 100 0x3ad2ad289a3b04c3b5476a976ada184b98cafaa18aa36f7571022ed5d118084ae45d0712016d116253663b328f9cb8673a5b94f58068c45fd1c431954f108b6cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v104:=seal70 0x3ffffffffffffe739d0739ce83d 0x200000000000001000000801 [] (expandW 104 0x3a91aa0ce63d725b9ac9db9748ccc6ae10cb67531a3d3e13489a4bb0fab24a2e8c386f3336e3d2d733a3398a915d65cc446ee8d49cdd1e71254156f8b116225a530e446132b2330e3970ce69d2dcd2a7ae584576e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v105:=seal70 0x37bdfffffffffe739d0739ce83d 0x40000000001000000801 [] (expandW 104 0x7502335c819ce95ca7ae582635fd91e3f6079040e012b0e1ad173162b21f542b7399b29e8ce74b488165cc44e2d312de75711184928ba188cf13ab244191198a681ac4610a92987ce5c339a74ab92dca7ac2206e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v106:=seal70 0x3ffffffffffffffffffffffffff 0x1000000801 [(v102,none),(v102,some r70p2),(v102,some r70p3),(v102,some r70p4),(v102,some r70p5),(v102,some r70p6),(v103,none),(v103,some r70p4),(v104,none),(v104,some r70p3),(v104,some r70p2),(v105,none),(v105,some r70p2),(v105,some r70p3)] (expandW 68 0xeab49db03296e6913634afb9487bea59d8a5bad480f245624d364acd259a12a2491db4749a00416713888e445f9a42c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v107:=seal70 0x3fffffffffffff7bde0fbdef07d 0x80001041 [] (expandW 106 0x75a35a51348e09876a8ed52ed5b43097319079491546d17471022ed5d1195ab9dab091844248d9da22c4a6c44d22ccd9f385b765199ece8165188bfa1a831954f108b6cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v108:=seal70 0x3ffffffffffffe739c0f39ce07d 0x40000000000080000041 [] (expandW 106 0x1d68d50673bbe1b74c440cdc6a1481171b8566b36aa2422c47d50ae5ba63d72339d2d22059731138b4c4b781bb6a708a4d24a2e862b3c48a11198a681ac4610a92987ce5c339a74b4ae53d72c2206e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v109:=seal70 0x3ffffffffffffffffffffffffff 0x80000041 [(v107,none),(v107,some r70p7),(v107,some r70p8),(v107,some r70p9),(v107,some r70p4),(v107,some r70p10),(v107,some r70p11),(v107,some r70p12),(v108,none),(v108,some r70p13),(v108,some r70p9),(v108,some r70p7),(v108,some r70p14),(v108,some r70p8)] (expandW 68 0x755a57d8190f734b3b1a4edca52df5226c522ad49a7c959896eb259b4951091c4901da3a4d0020b389f222222fc242c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v110:=seal70 0x3ffffffffffffffffffffffffff 0x10000000000000000801 [] (expandW 1678 0x75e871968de81df36fa6e42889db7406d36888a501b56b5c4529e5613665597a68a155becb33884d755b4144d4db078bed50903ae42265566ac0553058b709951ecce27819d316c3f2af398b35d945be19cecf931f7dcbc542cd740547317ef0f1cb1a5b0d453299c716c1987b87e139aa2a984da0cbde5b529afeeee137ba321bcbc3acf79bd356b714b84b4c5c71a31c05366331a75f0084abfe7f19a51f4c4b15f1ccd57653d2faf9fb409f1a14d455c1d253d3f9ac30674cd53397889189f58f15455cd0451c44ae6a10dc04af9acfd261ea1c25768103b3513cf9ed8e181c95e654e539901ea479d6d43db1ec773559142b0f5579e6a7b6008a1940a388814228cae8c26dae23d282d9b86ab2aca7bfae6602e856b718d54aaa8da2b5be630a0a3dcac23507f7886cf20749d490a98ffcc99efadfcbae51efe8c881afdd121f303ec59c1406c69865a83e835072cfb093d5c9051c6caa3f39ab081387dd1c06c760ca6cda2b99ccc46a48ec55cedf053d3a2a32988fe38f9f558b94f5c8c46a3b6b8ca45c14e8b646ab94f644696a100fb652f5b025c76ce54318036818cf12c0fd86558d71ef90e670c5820a9d08fa62b95df4c7ae68c4d35a308dc6577c2bd10e99b184dd9ac8a988a52253a652319ff9aeae382d5cb15c8dfa7a30b6731ad862d4aef4126618501caed50c572feecc47a340b28fb0c5e6c56705b27ae73541d8d07d82befd852f42a98e510860cab8cdba6ab14ae53bf56625eda5de9a79992282731342aafd5d02283ae84b85a12c62c34a93618c5a2b2b833ae0490c1b168dce10b30285ae2774866f556d9594adb32d77e62bee984fd51f5b29cd37c08d4ed8180ddc239157dd04b54e807c339f41d23a7416aa1abf65b8f66386cd046a96f94a1ed93980d5f60787d8dcba762907c239cf9be294c6bc551eab759cb3d51cb3113d4263fb82b09b07fae857ec194ecd18bd0a70826a415b35ad6840705c850f82aaf450b676bb29c7a301b9892b54601a613fd07f6c3565a6fbf66710f63401f7492d0541137491d1437a9995d11a59832abc14cca8f66bb34e22bb338b3be32521034d1d2a1340a1d48d4f5cd0d3d5d76aa035526e79524304815e7ed0aae213f118c4bd49a46a8f9c7aab0955938b1fcc2c7f21630e1f35e0d54dc642c6a569aa956ca329c8db4c44e9b8d4618c2934946d59b56c476925f1c6c23c2c2b8ca99cfad2889c3532b7622c1fec2d7429c4983804e19da7ac95c4e043c0e557acc50bb379431c46e6286a0c659a637c711bb425032619120f7c1850da66780fd74bc1a9823689f8e2e718016831eab64ab99888c6157219ca63846929fe1ad3ba8b69c58750a64380d36ddf0b2a50538e2044b118140d96206cf916a54bd556c26ece9dd566a4144f3ee88288248c21c8bb05ca7b71c068c5140ff4450260d131d3fce32518259bb347511905308b79554d004b90b18552b962853d736735ebb69bf57489c0468d9c53bd26f50c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v111:=seal70 0x3ffffffffffffffffffffffffff 0x20000000001000000001 [(v110,some r70p4)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v112:=seal70 0x3ffffffcfffffef7dfdf7bff77f 0x1000011001 [] (expandW 107 0x752354ca7a334be674096ad859371a7c6a588d655e59b35d2121095d61e1a16a519f95a7729edc3d1a1aadda2482363203845476d01002429902217aa5b955c8e9d1922eca7a97c8cd69d2dc2c03731425698c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v113:=seal70 0x2d6b56bce701dce71fdd6bf073d 0x100000001000030001 [] (expandW 59 0x1d78ca31c9919a5f33bbd55f6b70fb672194e13f69457572288444e91840a41060ce752f9725b44cad85846e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v114:=seal70 0x3ffffffcfffffef79fdf7bfe77d 0x1000030001 [(v113,none),(v113,some r70p1)] (expandW 575 0x3ad2148e1b85665215a7a6a1ea6abf612b0fe336c19536b8a0f86694b70b9588b140ae6c1853e00dc5f004fb03460a0df96ec7d13762efad91a3d5115ae622dea8c6d6b9cf54e8ccaa5725b448b1af3d57d1b9466854819b99df254b689922cc33018e8d0b1d1b8562ae63a3690f1bb314e709119c3c6d4c186d81ea1916a54570ce912d9a4468a60ce6f8144be4ab9c2b119ba23595b98629680beb61b5837c68d77424d90d2065bc4be7dca58b48d188fbe33a8ef9469ec9ec30bcae30673a97c969572b6198bdf7684beb2496b19c1d60c86e7787db391add29709698b86af81a83b182a7639da4aa2138d471414f3c6e39dc613086ab989fb9d86317881b194d2d03bfd09d8a18466a8f69d4a11f4c0134332d2a97cb9a2d4ce1227316f6c86026937ba0aad29c836c910711cdd19c19ce969599c9123139235419a576e3eb8d4329c27ed286eae435031dcfbb48c2053083128cfcce96ad859462aac6975110b5936c3631ac3b71ad8d227db0d5648fceae94db56133db0f4d93a35c9a1cd35a9c94cd4cd12ae52f958673b22dc2c220b1425698c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v115:=seal70 0x37fffffcfffffef79ddf7bde77d 0x800000000001000010001 [] (expandW 231 0x1d568dec18fa0e3761489d251a430878df3846732ec3fe99c5864d0a908cacd465659a53ac2d588d0f73b1c418f662940de6bd86d7dd82eb760078d4aa5f2cf54fbe3989fb601ea973d835a7aaec2332d516b008b178b43d8896b1af9cd2a94f46776199692ee59d60138404ebd641e2c84580d8cdb0432ac39b82ad66cdf2946725a74b6ec27abb958fd534ce24431d5a510f99a326b1432af6734cd7ac04d23ba316aad30de813aba66a97ce6e52a333d9d58b70c98ba05162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v116:=seal70 0x3ffffffffffffffffffffffffff 0x1000010001 [(v112,none),(v112,some r70p0),(v114,none),(v114,some r70p0),(v115,none),(v115,some r70p1),(v115,some r70p0),(v115,some r70p15)] (expandW 1322 0x3ae4cd412e13747d331e0a5a5caed8de39db8f466552b92d66199ac6f1b6974fa6184fb353ac579733a54b58670cd448818246a75368c0a268344cb6e2abe506dbff58b91470a954a8b6e2f2fa20a2205091a5ae7618c5e206a394d2d03b6ac0a7fa13ad373c03c2d25646907d3004219e53d2dbef1e75405e62dee81f11497ce16a668e53d2ad8d4459b31aeac31605b4638dd4ac83e9c3601541f6c0ce772dc7a55c865519651c247e627ee8440dfb835f8aee8afc4cc7354a3cb16714729528da12f524eb8e2c1637dadf330ac04e627828b43ab8b8dd7fee88f0c6d7403144a90288cbd5fb42345d543c525f2b33081b98a336826a2076f4caafa97442d26d0c6b0597219ac86515ca97c9eb932339d2d5e9fd0c34326272065018c30c50b186cce3da9f0ce768e15a45ac22076715bc53794d309b1487b6a59df24edc4a5b9d84d06369f9f42a5ba53b5833ba6665551eb54b87c9993cc4c78b2acab06c8f3123c518a6ebf58365cec11718b16a184dab86b0f66823447f79eda5e1f60c1bceb52837564242d1f531b77bc77332b9c20151eb5f2656aeab5ba52c160a63b94d4f7c993989fb8603066558d529eb9c3363fecacb68ccb967e81995dc7f353d33fa357af56565ac66f6e622862f5b0dac14bc15dd82ec5c33cb333f49947be4e622ac19dac857d5f915d28aa94c193785494e867765fd6a552e1e853db52e95b057cbb0a5ca55581e2f0c17d0363e0036e554c5acb76bbefdc326be46654f59f310ca58bd0ca6d904642770c704dd00fb5f5947b2b05a9958855cd854867fad70e695a650f6c8863569060d9f6135b33b601f4d3b05d2ac0b7800d5d95ccc94cff959a7bfb29d7989db331adbc15a68db06d5eb2ab7b6925e0392b734a6ead40165b9ce14be7f5ac8667ac9d99c453730a40f41da0c236356c3f75b06b2fae85358136ab0e4f61414d952b5332fd2b87c8ce759338ae6a5b05657294cb5f3865fb3a311662b8c8a726cae4aa532336b2a7fc46b6b6b90ca72e9c292c7b8e77dd4b5e18fec15f3ec3165d352e810688d8fca1032ca896515cad52ca586af7287ec297115a46d43c5ef60c65d80d61414b4c525683c2d5d3669eb9f26708cd9fa73107732ef58b0ac6c73b490aaf7974d94abf5468c69778f08a0eba12e12d3170c8912009a14b3795d136398e6b0bd8ba610fc334c0d9d782bf575162bed92dda48ea495a89b46d5da8b4288f56d40a709b6ce84b55d1ecb7d95a934922304b67d11127faae20634be624a20d51f39bdfa8ad8654628e4e97d07811d475750f65f4dc9554e2c158ab249019a3a8ba28c31815ca7ae736e9866d52f9333b456fd5dc3266ce222913cc134c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v117:=seal70 0x37fdff7ffffffff7ffff7bce7ef 0x10010080000000000000001 [] (expandW 239 0x75a5760afd054db2960c06c0c972194b3170350c9ea1b1f56173c6c0dbdd07d10256442aeeb5a4516c3b40000d8bc0b6d7bfbc649c6429188ab909a430bb97399b219c192e74317d332301b1816f50d70643c718b26f72ec77e854ab0132e54d9942c50d513884423474331825cab718a664de9db3997e8503654c2c447b698b211b4262296a343319c0da0706c337b278a58ab65da415c9d640a9fd858a6fae84ba9862c4ac400255040849426db31cdfb47d13d3a56f1285b3c64e58ab3933b5e9d253fa06162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v118:=seal70 0x339de77f8fe52fc54ac7398c3ef 0x410080010000000000001 [] (expandW 72 0x75fd8026e8c9edcf09840010f60e2174b32b2a5dacfec94cce224a4ceae7a20c98d5b0e9d7b0f2942b638e54a15cd96b14ed2a7f65b3cc5ba0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v119:=seal70 0x37bdef7ffffffef7ffff7bce7ef 0x10080000002000000001 [] (expandW 154 0x759452d8d914ed01ae32a50b164f6a8ebdad55132d211768eb18eb1b3c541faf996285e29649d7ba54b5d96026654735457b543ad394a8f722e50bb25bd9277132a56d345a81957557a2ea636361d2b72458d8caf6d56d30ee58e8c82d1255aa81cc2aa82422d7714ad62859394cada6f4eda5454816b0888cce8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v120:=seal70 0x37bdef7ffffffef7bdff7bce7ef 0x50080000000000000001 [] (expandW 618 0x753f32d1ca92f6d654ac051c2611689992d5e4b64e5217694cedef9ddf16b6edc6a3914f455270533461cad855aa06b9011168b5927250a47652f5959622852ba0339a06522b99344cbc95ad95244ed82cbe6252729ba0e9414d86dd823f45b2a5e726689c164b6c4508a9d354086a8255142d17be2ad8091a2a53a32f61945296846bfb7b9056e6d70e9183637ae83260f5724c9f90c7b3d82c9b6435e89d05294950eb5a6a964a754f1f7e5a445e2a36e8c2d7a0a6335032591063229cd5063d8501aee92db741ce95615bed8304d52d953ce539327488dcc46dc751d00d83066b73eb9734e6a4d23c1d757456d8da0d0f526d1d882d4d4dd1a03889295ca9b265ad17829cb1193cc52daed9b78c4d7ea8202d972a5ed9aa53a8c5ca45faaa5e2d98bd5f2fc5e2f57f12fa6bba62464d628fbe270dd88ac2aa26b94832e42d98aa68bcd72a52272c46b57920e6c990aa5e8b94e90a0f7c81d2f6ebab612f28036c62d915aa5ca16c9952e68bc71199c4fdb280c8b968da929aad4bcdede0d9ab6a4cc66896a5ea708f1274a10dc5ed1a733ba971eb6d157cd119db03748786ebcc33a92d52c5caa5ea2711d98a7b901ea4add0970b518e17693b12274e2b6368d31d712d992d62990b95cbcb513b692922051628cae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v121:=seal70 0x379de779fffffec39c47394a783 0x410080000000000000003 [] (expandW 75 0xeb26a816cc539ed92a96ba56901a351d87cc2f6895cab5f40eaa5dd82066483b0416831d51d4d4ec4b88cb0c8b4964adc629c15ad993ca76d2f31718aad8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v122:=seal70 0x37bdef7bfffffef7bdff7bce7ef 0x10080000000000000003 [(v121,none),(v121,some r70p16)] (expandW 807 0x3ac29f98335b9f5cb94e474fc29576f60848fdd26cae548507ca643c7a47629e7ed15480a1c1a978f6637d023128af3bb05995ab073fa13a3a469da24b643e29abc7055a5c54dee9f98b0c5cf8fb2354b6aa6a174d851b49fa574c1682b11e364239a6deac2463b0d3e997312d96a15aafd278f6fdb582564956bec550ec2a706ead0323127dcfdc7d4fca74dcc52e6e8c52124ec9216d680a1d01dd172d10d9dd8207348220f4fd664148c4a5a653d46055978e8b0f553d475830fba7c1fa774f83f2989ae043cd5299b274960b44acab6b0626bd1d5812ffb06dfb44f28216d1d2207d7b62546a5802acd6a8662d67f537a34e520090ce298c3a460d594c6454a65ad1396932a53968c2da31fd86bfd5836f35a9a715d26d0c50faf6c238a153d6562aa313f74520c6422d6c6df8d251c25d710a26ab9dd2883d756867314c1a093a2449842508c16722a579a9d470c4c634c980b40660306664f636dd490c7ec1d256e934018ba166ba7ea9905bf3cb35382ca8ed731129ba331b60c23eaaf62994b654bc72d2188d7b6056814927498ea8f2c3ed3b5800525b37af53be537314ed2619a965359199275ec5592bd465be4ae5b8e4a5bd6af2dc68cb7dddf260a0e710a745932bdb2649ea02469976365c692a5916cc90b7b5e5713a530adb5a12b92b01d575a406993ac34ae75f68f3f6176ec1a21dec21a8a664f1bd78e95188f6a63318264d757ae48f6b191bd7240036b151b74d42c94b16c993a57b45ed9652d21146db4655504c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v123:=seal70 0x3ffffffffffffffffffffffffff 0x10080000000000000001 [(v117,none),(v117,some r70p16),(v118,none),(v118,some r70p16),(v119,none),(v119,some r70p16),(v120,none),(v122,none)] (expandW 1619 0xea290f1289be4acc4b741acf2bf6f73ca2ed2f15bb3ca6d4f0892cfe4363920e4b42759c629c6657a972d9739efbdb025c94898d90d8e7b085e23361a167be94379ef871f1d16467f54dedcc53a2153234a9a2fc57ef241f1dc117e43634d0d98801671d6fb4825e3c9256c9620a1b1ab61d3976163f6396534bb115c47c342a4cd5a67694a4bce7e6e65a92f24c965e507596a7dbe26ce8fec18fdcb9bd81097c160cb55b94b13b571ab602c67ea5cb0fe3a7f1d614adc62c131fd4f04e8ed338b1b6493ba485bfd8026e8cf6f2f27b73c89480cc06be8760d390cc9b554c2bea598992b74792f32b8a5b29e5f6573fa9b5f756c0631e5303497aab2aad9c1b26cdf192b2a72d7f65456621d5317044e18dd0db96c061a4b865383146a0e74280dc8a97299928efdd9662eda441786e37d1b65aa93182dab548d24056f13062344451249ab768e8c628354e1c3957526a38d88f72fb90c352a19e62c6d94050638151abb21d565d83c47b6835cdb48808a6aecfcb115fb462863035c304ccd752024e95e0d6aee295e7c74255318716a9764a931aaf56caa8eca7f5a458a4ccc6630a8487b249db64cd319cfd24e93cb339526549428c12e615b057c0000d8d2f41d6fd9398a9b60aac8a99b93ca6c18adbdc2ed6cebf4a8c08ad1a563011a67540f65b9b98ab44d70222991efdfb6644f16ad8455b11fcd629529eb679281b1d4c2cf760c59c6f64fe87cd421352978e5a5f3160f078b6d4c6c77f15c4969356d2f571937af455ab4fce54a8150444a44bfcce4c01d14f15445550b51bb3f5f2f5519508b48c9f694abb60d1a7ca92a92f658ab39334a44f345996e38b71b2f78a324f4e6d18d058533b443c6614d916db6b8786b0237054532d4e969fdcae4e62cd064a0236f5e293024695fa5abef1faf5c3c7fb9ef808a9b3665a309a102f75c6f5ac5d216477ee54b308f4185599879e5b4f642c448ec0243817a80bd2e37a167aa3a4ec36f5ae3b2a1ff7eb3f8e62354ba5e2e50adb29fc7952b9b3fb30b1b8650238bc78ce9488d1d60c7ac4a7ab42b160f93531e31b682b6ce3a6f5a858a652d9ca739ae8da134550182ea695d489544a53426a8c2a80b4963d8297b82f58f4e95b0d42a5b3c72c572674de8d957efcc57db417ba5ac50a65aa3b323571a571ae70d6822421c424a2309cfaa353ea8299bdd3c43a3496dd3ab212814896751692e59e8dbf694d121e5991276d390c0fea3176337a749ab98a36886de31a674504dc069b402fa077310d04d008410c3b343436e9353b41b60e1a0ab2d42f173a689953223338b2b0667728a3774320dbb01a680aab03a346a9ba020e20b6cd080e91b60dae255a4b5ca178c5d862a03338a660c96c8d534c96a15e594a5b274a6a344cd83254ac24693909db041682b51ef746af250ab5993a789d25373111493b60d2b200b8d57cab4b6e95383848c12864485b1b41a1e49792ad678b50ba549d2b98a4a621778ca2b4744612686306b952c50ae6c999345ed96fd5244e0328d9c500c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v124:=seal70 0x3ffffffffffffffffffffffffff 0x100000000100000000000001 [(v123,some r70p17)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v125:=seal70 0x3ffffffffffffef7bdbf7f5affd 0x10010000000000000200001 [] (expandW 241 0x3ad3fb057c60c6d94b8d8180da192fc862e4831803681bd702dd26b6a0ba209d5330c5384392b591a3cba1b1b60c5ae3b2a557288c4278b5db0c7ec0f02827aea8fdd4431663cec09ba237dc6efd7274a4ac14f5481b30b101da4338325d50c5e5a98c06c6ce2b49ca966cdbbf4f5cc8e0a06cc329b48035c1e2c84c204010d194198f80259349e37255b34f72c82b9b277e81530b17d604b0d34c5ed4e4121002944921136cc6141af82133bac1f5eb06989285b3278ad96e7331ee69d25207f6162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v126:=seal70 0x3fbfeffffffffef7bdbf7f5affd 0x810000000000000200001 [] (expandW 177 0x3aca296c634061236c654b26e0aa5a9da5b545665d82206d758d8c0947eb8cb26e4a1789ca7374b53d580c8aae9c2d20c6c68c4eb10f277d091e007632dc164a53dcd3b8ad32902574b55d922c55af66ad06c65583ec760d36654b74d2560a54f735a9ca78819695d45889b4ac9ba6e9b4ad0923b3a564d89a0d857ca382807664cb2593c5ae5b960b366e92a71ec94815dc228cae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v127:=seal70 0x3eb12c5398318ec7bdbb7f18bfd 0x80000010000000008000200001 [] (expandW 72 0x75945778beabbc5d03c865e71b8f72a57365a9c17f54e958fca6d03c5dd60c6cdc1a176842f5c865320e42ccd2b8e573652dc7056b253fba4f5e7a154c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v128:=seal70 0x36bd2f57f83ffec3bdbb7f4a7bd 0x10000000008000600001 [] (expandW 99 0x3ac3128507a96ce952d42c37d3539229cbed2b09181909d305a0ac478dc34fa65d0bb4431725b2d429ebc72d2e3274a97988742c942ad635e55b6c2a64c30260c8c5d65e4b278b5382ad23d53a5e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v129:=seal70 0x37bdef7ffffffef7bdbf7f5affd 0x10000000000000600001 [(v128,none),(v128,some r70p16)] (expandW 822 0x756a29daa987f6f54d429d2d98d11344b3fbbac1a6db4a6d830ac930b3e52d5ba7d22dfb2b2da635139389796a4a9ebcc5d5e1a6351a7056556587be92fd596a5e625f2984da98c6c180d9dcc46afae5c6a156a854d8d47123c1d75765042f4a91c92f2c6515a5fa7c3153cc40201d6a2e85a4c6ba12399026e32ba34e1aa50b6789bbe9374d9ba54fcc421d8dd23c639ec0574375c161776d54b154fbbd8116a4bd72d3714a7599350b9aa74fcc5e44d189591a185096ce9524dc63516c94e59b7ab09181909d305a0ac478dc34fa65cc687f7d9fb8c9d271543bee4a156bec55b6c2a78604819189296cf1507c6a74dcc4d0d4c8091e92453b61af4ccc673f5a8c4db0ca32e39e9a01a19acc2bd4738145ba93f89458688a34557d53c7b65f1ab662ed7a1a82af56820389fab0a1e41415154ad429ead9aafaee806c157bb774d28873d99f34e9c60954c561ea7829d462ab12e9a6d3fec9765636fcd429c9f8e901110b7e82d4c12f6c0e288d15cbab85a18e1769139184cae1a71b46989820a4b65dbe0b22a7b731536adc726b2734e9ae592bc55594c7b3ed7b498c035a9d22a3097b9866b91c429d2736e9597a658f4091a26da717b4ba6b25150558e3d94c20ed9d09ae73354a5b374cf1cb4862350943363ac315fdb0a6e1f680da999d1f62e9a4f1792ad3ef94dcc475cd115ac58ac86c631266c69c5cda49d661896ec900646eb0876e0d28d5d27378bcb1d2a31437746568cbbd2ecd463ed434d9c8b5d1f6e0b4230d42c9b92cd6734e93c5563d52ba0b149619b50c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v130:=seal70 0x37bdef7ffffffef7bdbf7b5affd 0x50000000000000200001 [] (expandW 605 0x3ab4c1b9056e6b24e4a1489ea97acad60500340713c826a399256e99e4ad6ca9227053d97cc5fad3fee2272d2310678d42629eb9cb0150ca58f48a1f69a989ab40754ba294e60342cdc1a4d46a911252b9994b52b65e382863fa0cd19478f2a98fdb07dd5b234edc8157e1edab01ada84cee4349d8b0140f6e9aa5926851c06ac68e32d648548736660aa5eb8aa56b9489cb11aaec297d757425d0cf903c5c9099fb611c0c6a272a087c72e5554f5ea6a39339b2a6495aa35fdbdce86ebcc12e48318ccd872635a598f6b25a0d6442676d874deb069a6ed721839ddec0e0a1b7b60c99aa5b37445534055280a8db060cc01a95ca94e85253123ca592c974b55d8e7697b4ed2ceea5ab4a003b53a982d978f54b96a94e2b711cab0bfb0d7e0f7c81d2edb0c5d3ab22c63e2ca76e0b5d0fbdec07beaf940ee8f5d06b6ac276eada619840a0b654957b29ce4f48cce27ed81524aa9cdceec19e6ee353b96d832acb84120af515883d4d29488b540a509063804a2119e23b09843892045ae0e90d6eb21667bdc348dcc435833f5e4d8a25ff60c7b29ad2306fbb5418a833a572103194b5a47560c14b292a9ca54e22b314f7d01ea34d3172524e9c31c2d4ede5862f62761f69d712d992d6e982bd9567254e3d92922051628cae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v131:=seal70 0x3ffffffffffffffffffffffffff 0x10000000000000200001 [(v125,none),(v125,some r70p16),(v126,none),(v126,some r70p16),(v127,none),(v127,some r70p16),(v129,none),(v130,none)] (expandW 1688 0x751489b6a4033551841825294ddea6337fbc9dd3cc6c2d60989063211b40d5b549a90dd45118cce33df87bf69fd23a5252346336c32766e0d0bb7a9130691bea10bdd2055c865808a980e605a0c371388a513c7fba6e62793c64714e5c66a86f8562b623a5690e3964dd357eaccd430a96afb1b1b1ca9b295de71529f354a148c95fba54e6c11499ae18c4af923d8914db18d52b25415cb63f9817aadb96b65967ad33facb0bdd57f46a988a80cb2d4d1454851a9dbe16de026a5d0a782ae99e1f63c4ecb5cb339ba47323fbdb065a31a0dc6d0c6da3f8e8e99fd2b90818ded8445cb4642552924ac86a4ad68cb876fa9b47f5c3e3f5370fe26d940625cbfad463f4a54c360a235aa5ca355415cca6b99ea4ae4228f1d9fd721483f5778cf4e86a18bfec26da8850c18d676e92adefa4aa1befd5f9a9c95d98aacc2c78d298ab2171e2614182db3c4ece5bbf5c9d348af1450ce9e0d56f9cdc74c564311a2dba0fb0a5ee94e00f17b09f207741f6e915db6c5712b5cbfa715c314f7d1ef5d500c1f399bce28a8c2add8f178badf6cd8388f03e7c6d4e0af051eac2a6ecc021f92521b1e90cb4387f1d2f8abf549cc53d812de62ce32e422636ac2977ac1a71c737420d531d51cc475fec0137467b79793db9e3111631afb6d834e53325225a852cc4ac3e4a03738a5b2d954a5ccfdfb73133cd28c326b3663f3b835acbf4aacc5b5a980c6e86ddd2348a6b0c65b2a1474948e8cbb2a57ebf7e9eacc4b5ca27b0aadc83d3bb351d11988c68b73681c410a738e6dd30a357ed1898dd74656d25d23d58db46dc69a3d2d98c4719084c184602e971d388d2a30b454f0e90975ca53fb862b757526a80995f442517dc8623d284c0960d60577ab7a5128710977bd5bb0b6cc6174c9855c55653d3f2b36378e50489a4e9b4c61c5adc942cd672b9cd2a748f74a9fd5d45e5c532fb64b3ba4a5b090f6493b6c1a568549cd589f25b2a7f72b93a5b416f54c351d00701d8666304b664f17b2dcb399a1489e6ae5fa4b50aa5e592d95caaa35e6ec206938769d256436aaa0a9dfb4c9e2f8d4d554a49db0695c32f50b8f43a47aaab5077760f2a6a76b9b60c891b6268343c93c5a85d296cbcb293a4c154a621778c0770dae8d7366e6a1660246b289ae332b4ab32dacc72c46aac3019fb97352b95366e99baa6d6b9148cd2f7d70567fc8f576b5ca334b5fdcd2a53739b274c469fba0534feb5ed5057366446b7b3a20a9a658363dec3b706da3d6ce39ba5addfb952a9598a7b14ba76debc59006b635b82cd952b9b3fa9d5014ea5754bc49540540527aaec6a9a8b1c102ec1b07dfac1a61404f1a85cb72573359e3a734e929fdf988a9d1492840d36805f40ee621a09a01082187668686dd26a76836c1c724bcd42d9e255ccda64a48cce2cac19665146ee86414cc069a02aac0e8d1aa6e8083882db34203a46d836b895692d72a755c749c054cce299833748d534e6b50b74cba54f4e668a6889a0f0a5848d27210b41e9a0ad47bdd39b8f374f1c6fa62aebcb9e55076e95326c4831361894dd894cd432245ae94e66f16a56e0a7b3693a4bb7314b688caf8c69ad1d05000c318352b952853d73664bd72d37ea922701946ce2520c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v132:=seal70 0x3ffffffffffffffffffffffffff 0x100000000000001000000001 [(v131,some r70p17)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v133:=seal70 0x175ace7fd681eb5bc0f529dcef3 0x50000200800000000001 [] (expandW 61 0x1d79406552ad628532d11a3ee8f37b3b84831341f08a6913d3540c0484a2426102c6450ad6aec64e9a45688d7310b60c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v134:=seal70 0x3fffef7bffffffffdcff7bdeefb 0x200010000200000000000001 [] (expandW 581 0x75e0502e95d707d5abd47dd1e6f6f72cb187a0d091849d8e3667c71a183b443507c6209555a13f0cb154975e62675956b7425891a4a631725ea31af610bcbecfc86178174883fb36acc74974ab9798ae8bc58cbed716fa093bf9a1e54c3195d3a89599c4da0c69926698174b5ab64c9d45e1a5371ab2c4481a1244474c5326aa451914649a88027a0d02d9d2d78d578c9c351182af69214aa6989d35099fb172dd936cdc637ec20f2ec367c82ace6f1aa3199975e39ccce23dcb46491c719199d1fc5d819204f485cdab678b519e9974a9d338bf5b68c63463a1346322d388a3d87c4f4163ec008746839a11a0ba7899b36e507552b98adb0615d30152d31784053ab51091d4e5714eb616ed501b5a40f4260c9cb47c6688d339af7cd6bdc77dfa9c158755c735a9dedf1cc4d599818f698b3d92f318f69436063b96e152065b918d1976ac36718974d06144174d5b2d5c8c2ca91cc5fdca1bb033048da06d51aa4770740139032466d5d3c5a9599746598fc5315b988f504097239814034689a4663fac2f62aba34c291603b235814da9b8d50b6735a9579c99d344e90c4575162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v135:=seal70 0x3f296f7bd6b5f73bc4f77a506fb 0xa0000010000200000000000001 [] (expandW 212 0x1d63ca6551acc596f976446bb79f93a8a86235160c9630f45cbedbee7f74aeb3feaa2e3b0d2b142d972bbfba5dbe16d9fc71462a16cfeb9bd5dd2cf539e4328aca8b64a85d37abbfad66234c62c0e812c8195b18f8db07680424675761c8aa315bdfd6b8625ec467a25836156c8c14ab9d2bad4c8c25218b6118f431c6b741de0eba6770add2f48d5d375aab66285bd2a339d2d4cfeaecce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v136:=seal70 0x3d296f7bd6b5f73bc4f77a506fb 0x180000010000200000000000001 [] (expandW 220 0x1d49ea67b996bb2235da01132abe57e9c157b1d5392b1bad69b7c90900355d87224b0e919864e13d470573a7f6f5aecc47acf13b2159fcbaa2e33c685b271573fa1e533d42df21948ab16c95bd0a769fd6abb311a631627481447784be36c1da010919d4aa56f4efd6b8625ec467a25836156c856652eb5332141d7425b08c7a18e35ba0eea4387856e97a46ae8e5aab66285bd2ae749cd4cfeaecce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v137:=seal70 0x2d296f7bd6b5f73bc4f77a506fb 0x80000010000201000000000001 [] (expandW 107 0xebc8a30846993704370fb065771562a62f6179fd9dc83ae84ba5204c610888a8c2058e35ba1cc94003c9fbb091d41a889083a46d5f9d34bd8dae814ab072f04ebd615a843081b3562857254ebd1b37f4caeccf314d60c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v138:=seal70 0x37bdef7bffffffffdcff7bdeefb 0x10000200800000000001 [] (expandW 193 0x3aca2978547a4376caa5576f74b533142d13b669616561f301a0890853c3463bed83ccab9b14a85d863976f5af1d35bf42c5894a0b18b6ac32d01869dde56c369bd5d33441be1dab463d213dc502f019561786ec74c35ef13345ae95d90b94739a31e6e1ad5a0dafbd834f6c8cd4aae0f4258550a1a76d5da99b758090a316e862358116d5da57199ad58a1734a99d37a76d2a232eb48b10b60c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v139:=seal70 0x37bdef7bfffffef7dcff7bdeefb 0x10000200000000000003 [] (expandW 430 0x75e5019627e951786e88d6570f1a65ad993d161fc6f583067c6502194aa415ea270d223535833f4cc6dadd2970d812e4f1a71522eaeea0e1f50d761fd45e3a8c4fdc6dd6d2566331ba1495344e9925d412509111247cab8cc26074c507c66078f6a82a37e95045140ea82c29642ced6b81bf19e316ccaf6a850d1319832db1341bf35e3542e9945b273c36c048d7e8305be4c34384d4d4cbc766fd7ba6623526ebab60e07aec1fb0ec16bb6c2a70be138a16cbc75cc47df02964cd08d1f63737b9719b4a1b801e3aaea8828610617410500b0c1a3533465315f518875a6ba212ab03729aae37b2d356cc50a76c334f31454c8494461a39d06a66ad9a3142f1bd7b61a5a4e6eabeb0636d5346ee76769f5850291260b4970d7b1743d0695ad60e76434e0b8c50ad6ad9337a76da5ea2349a058ab5f2be634c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v140:=seal70 0x37bdef7bfffffef7dcff7bdeef9 0x10000200040000000001 [] (expandW 363 0x75230a5d84ecbb09bc354c67a1a9d86debb7c33a32db2313b045906c6b064f55856ff7a1fb40a982d98af4b89c369dbe628fda305ba86a98ab9edfb6e88d086182aab032991fba4988c20673142a9acdc5444e1b6b98bb4980fcc95b2e78d59af64f4526fa7499970ca7daac1a6fd84986ae6a95e3359d21459474ce2523467af50a0d8dfb001eab0fd89ae85386a668957356ccd27889cc43ad72194e1cf450b54ab9b326a648dee9d88d44515a2aeda7658bad063a35324e571aefda64f1c47e623ec4d744269036306a66a95a3142b9b3c6f5ed27332a16ec4a0a6b283caa5d0f6cc61335ab142d933c4ab9bdd345e3b61a445ad9c5b1218ed10d74c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v141:=seal70 0x3ffffffffffffffffffffffffff 0x10000200000000000001 [(v133,none),(v133,some r70p1),(v134,none),(v134,some r70p1),(v135,none),(v136,none),(v137,none),(v137,some r70p1),(v138,none),(v138,some r70p1),(v139,none),(v140,none)] (expandW 1810 0x1d669591a5ddbea2bd77c5506ea3800d5fb56caecc31573c6f74ec4695f57c964b25b963e69ab639ead0f2a08bf1d9b7bfa3695d9b8c110cd0d18e7e66a64c05b14372bb696cb2ffb3954c576d35289511a890acab0735e5453432369848d04f19d355f72a119a86cdfd5d9ae62ed14aab52e9f24fdc4b7b2ef2c745361e97a376dd6c7c9d1af051d7a553bf2eb55125009a31bb0ef1d00d3a63d08005866638a17a054c2a43728400f02d58a739bd1e8d32a14a8ed3b6fd1a74efca0dbacbf52abd3b4e6f119baa809f326766250dd097b5d6d18d8b4e92d81a599009c39d073d672f561a98a0702c50aafc1408d5a78feae9cc4b1d0cdee8caee2f17b0bc8d8375ba62e38d18c89a420ea1b5714728a8b877b1b5d02c15961b3a8430e97d2a0ea9cc50b30d9a77eaedcc41bb858c9a1b4fec95458ad272eacc504684ca1b155b3cd4f61c44bbe9bf19bd3bf5662d96974e7178b6ac5185b57ca8a997366285bd9b4f1cd861b845166384189aba635f8a698a85ae95b1371452a769f19cdbdd270d2fd5d458afb6487ba4b3b60631bdd53ac51a1426663e8a642ca89db5527fcf5b210a32d42c5951b276cf705535be38f778c7d9b055e29ac811fcf1d4623ee06e99b6b6cc5c1a998a16556ced44678eb98a7407623081a43e547cd6cac38ce79e7e84c28077a8a924d3078d5ea4df51e930a8fe306f8c792a27f1c5786d86235b5f280c6a66ad9977457446874cc0b9501a8fb6b740ed62de883218247d4c214a6abdfa8ed0d356f7c3ba819909850ce521d210e7b0dec6a78e951f6531ae3291349adfcfaac5519a80da92a5075c12d2862eb43576450bb1146662ae4e2c7d7da311f858bb59aaf1999ca37d2681f7c9b44ae45aa1766ab0d531d239898f29629a3f2b7b0656b5e7133cb98352b54b83ae84b1496f9198e7d3899ae15b61d90f7d576b2650e2a435cc5fdf22914cd18d7f6771fb9738dd278ebc54189a0f8a422800f15573fa197129885136b991142943e3a316ce68c2ac6804344d84da2189ae9040fba09a91a03e4095450b676388c4b0c47abac3276226923c405506d31ac2cb17a93b187a4fdd6a5fb481ad6aacd65e2b385359c2982a220b60f1936f2557ba499465aa3b1cf246f1971ab40cb1cd6210e2134e1f54a30856c66f74f11e8d5aedd831d590948856da7a3664dea143d46456b8776858846603e738debc54d763344e9350254c5b58cdd3892fe6e36736285737bb1c78ddb38a2fd42a2ad6285d3b1c46cb72804ae081a6d23ba48309f46cbab35d0a0a43efd43ef1d99b8e6b9bd8a6463bf667166c454ddd0c865d9e0a58974c86d51aa1c020f20b6ce8027207b64a78ad99b378b50ba4639766715123542ae5ad5b2648d178694dc6a0b6dbe16454da730bf01a02235347aab5a364c957234d223731650fee239ca9283eaace7fa7153f952cae8820492a58e2985053056672f55b2d68992234ae62d12a61c7c4a42069a0dabb509a05384855ea3755db3a1ad5743f2df67635a586a93182173e888931747102223030b016911ad9f38f558bb05b270d462864645fa08a1b0be9523a21b288fd509601831d466f290c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v142:=seal70 0x3ffffffffffffffffffffffffff 0x20000100000000000001 [(v141,some r70p4)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v143:=seal70 0x3ffffffffffffff7fdffffdefff 0x410000000000008000001 [] (expandW 252 0x3ad3fb057e009b652d66351a0971041a38ab58bd2d5d0078a06d901b40deb76c26bcac2b5abba8f5036620b7360c59e3acb9aaa52918b760cddb0c7ec6e4338dc35195018860163eec2d79ec05764972b59e2f255274a6cdfdab1728d0b12d618b5243d431c6305304a706b7b26e39b26aace6cbd4df5b2b2c2c41481960f16701108136bf286632b4680d2b65592f4cb39cde3652c51a59549d1d53e812c6e9d3171665f116699c0039a9a0b1ec14d952347d4217b042b4526aa58ab717b2d99b35c9d2194fec2c53a0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v144:=seal70 0x2d5d9ffffeb33a32dcd32cce583 0x410000000000000080003 [] (expandW 64 0x3aed13a0c196e3d6372eb972188119c68faea5841258821aee309bb1c6ca21a094b2198bb0886b552c5d961a5462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v145:=seal70 0x3ffdfffffffffef7fdff7fdefff 0x410000000000000000003 [(v144,none),(v144,some r70p18)] (expandW 811 0x1d44d4dc0907181c50d678bdc051360ccad186f9c56c345928c36660c26c44f1b5907c227ec6e51f1a1450d174c94e2953773a55a602e263714b38eba50f3a095b36caaa4b262a6557d71c7aed04ac7776081ac41153331beda5574f18bd0fea6c19cded1b254959761958648926a386e4ac14d03e3646743b96e549aba71ea52f1cc575c506e07166a95b0ad94f1b2305024699b061b6195525e0eacb183aab08824b7420aa274064980d46a106bc7611b262c822a9eb98b6b478dabb35478dd28ff9ab388dd9ad58ab251a52789c54bdb4a156d5bf0c965d1815b40f60c73a087f98248e4128d18eb2ac56a50fee34627ae14f59bb0cc0e977a095db60b791dd993435592d5da5262e9e2327edb1ba315b6b906d54176aaadf3ca462346d8319b06bbf8df20193e56cd64b69e88d357c60305cad83ca796911aa6e8cc6e94bf0aa612807bd50d5cc4bbac18e3c82d056c379e5cad82b02691ad71fa2034ae62da0ee561c666074ac8d542b596953462dd14cb75c65f7c93d52d5fa3d5d2cec3055a5a64a990897972b1d0ef3b18eb972c63ac74234268c803442460cb355aaed273a35e520440d91aa05d2a5ad5d964b14694d46b82425479771849d08862c050d4b6d310bba432195562ed2d216c8ca6e62fecd817f8650dd8191dda89a129981d1a6ecb3416c343da0d71aa55a4f1d2a48c5a4251492b809dd32cb2e911698e1847d86ed889a5571d13db8cac2d4d943992868858b5458527885b2f35aa962e9d963948d2058a913525c86aaa0cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v146:=seal70 0x3ffdfffffffffef7fdff7fdeffd 0x410000000000000400001 [] (expandW 577 0x1d68142abb42353a17832dc8cd90ce180da5e7d7678268b120b97629521213a6d143d9e302f646d0553357801a865a496caebcc5c762598663626b901caa30539e2abb256d3c9bd4d796bc622454a49698fb7aba6cefe555091fb5a6b01977ed855a3b746989d84dea8aa5274aefcc50db798ff35ad046ec3fa5282a37681b1b6834f43bf56839ee6605ddd60d3446acd2a74dc42ac359930caaa0cb6d5b8fd994978ac32b7cd5ca1bb03246d2428e0934d6c3a49cd091559ea7abcae2359d2bb338bf44d329055ae6f1982e93a4ba376aacd18d11ae85154a8cd42bcb25b274a690aaa24ed83b88ff3556e55283a24a16da6bd6da432abc552b558e0b3591a57314b9ba329b5a201750b68744695be8554b25603a9d1aa118ec2ee5579a953a4f10b2d23d535568c7af363c862c1b05def58a7907edd361fb6c4a2db3c4ac6a7860c21996a9ea2ad560d54974e62eec653d536c649ee80e1a5566a3493b8e992ea94222ec4976fafa458df69ba6f674ada134dfeece5da14ae83112399286cabf41634dc4aa4c478c96a16ce9aaf259b3562a74948cbb8452830bb0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v147:=seal70 0x3ffdeffffffffef7bdff7bdeffd 0x4000410000000000000000001 [] (expandW 942 0x1d731c7254b54ad17e6caa232cb33942c6a97ebc8dba25cf8ad9194cd152b406a112b4d44dc5805304797d4da2c5bc0d5d0ab5ab366914b25233c76599c4d43161463701268aa363a459535986e2f1d29247352a9dea832e5652f9b9055298e9578aacf9acc4761f65799dcd57a064be9862ccaa98cab0a5e25aa8af16a0e44c8e6e505974fb5b6af67da9bfe6a5465297e4aa445ce582c6a5272b6319b9a00abec7b3eec06dc9338ae6c94d58a946022a258c6d6a32ecde7763728f109d31a1ed7d0048282ccae19461dc73669492b16ac8919351295319a65b65de34a1dfa24b4e4c103d4564a7352f42c20661b95bf355322b9b32518623524186dcd0457ccd090416e4ce49e2729cd6a552ca429333a3135acbd02d75aca5d6fed096e7a29b3171b0ee65f98d2cd4a5dfb031d6b036c6b07dd21db2ecbf2e954dee525cdcaf314af68c96c4d7203920fe2ad789c3455324a476235bf15dd82be558a20f7a84263a395f929ca5e966952334ce25ac316bac63d52e684c654a745bddbe92f3f54d663aaa52452e6bcc47d83388d070c203c5bd7734c6384da46f4154269334a6867ad1f842a92292f55b3c4acd14e38fd339c7ef3a0c6d03cd583a581d048dbcc5e6f2cd59ab34c7301c3a54f35e2552c552711cb73146574654c681050fa84864b2d5ae98bb9aa31b112429c19cf3d838e07dd0072ac1f58e9a76f525eb35666a55ca93c7cf0301bcb0374e98b1984618399c995d1a74a5360ec220810730c6aabd65a958a70c979beb6c1906513a00429fefae00aa919a0d35b0f9948bc105a24f17accd9ae463948f555d9d1cd852c8c2cf9a937744b06da62d48103b0f18c7aa6a0bbcca1e8d6a3dfa43d5437286ec15f8adda203a24164d362f362ac06c7330b5f7b06a35856e5062293578bd1662b9a31c44e624bca0435c9355aa57a2955394e23331acac19f5edfbd421231e2c0dba630b3278b5aa962ccf39cd2b9549c34bf48ace2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v148:=seal70 0x37bdeffffffffef7bdff7bdeffd 0x450000000000000000001 [] (expandW 1260 0x756035aa95946ae7a1a7c505031298d8c123acc6c4ef5834d8154b81555e5aa52c33599ea2a162f214bd876ab316c73d48c5709b498c84868ef24a552b658b65ad2354c348a8178e458bbb0a5d4c3174d97a2b748898f0aaa25aaa6cb1528ca42d9618a046a2a8b14965f8344c63560eb067d6370b40c7a11a033a89aad940a59355db354d20589a78bfeffb42c622602c94b154ecb68cd470d298a814228caea6074b73d14d9393f9343d719c110331d6a293bfd0d2fa13390ea4b6d152e59a52428cd6aa90276214495eb192d91a1850a4e794e6aabb0e4fe02ad4ab305bb2181c9760c0c9b879df903d01dd30218cb252b214d62d576f809d8cacae62d030ec0a6a6bda3b43a9dbd16d6f3aa9b4c44c1b38b494b940cf196140a78db68c6769545a79965fd72e3f614be72adec0c70e9a9b60ddbe991ed64377a22207d3416cc573b2d5665394692502d53ca66e0d29771199a044b58b2c9a98c6f01f71345b355c85d8658594552b5172a2a74a5ca4f501266162e7b086d9666582b94bb5878da812a0b13e812c1afd662e6beb6631b20e7c1471fd654b572ce540b17f728ed0a58296d662ea831c5e31852191f4c3a70554d05994c95b6b3962b91aad32be628234a5cf6133ef6046f5864f5bf5d107a9901baa9d6a4ad305dac8d253962d5727017816296d75b192790c61d962cc97117a9c2aabc19adcca171341fc867502a539ae58b4154e152a8a93b31d3b31c9731f17d39a974be9f58b31e66c66398f339da8a99c3ba68aa218b0655289499e4b2adb2c5182caab538095d849a4ea0c9b5a6356c0533451a5ca3475b5e0cf6e25618ba29fcda87c7bc9faeb069c49e0292ecb4de6545460eaa24662a7ca599089e0e06892867558d40e714866192a889969494ad7280143552b8e53194e8c129a62b7d09ae439da68a70d9560328bfead4bc9885b064a1d2feb025ee8dd3662d1bda94d96a855b104fe688f91a877dcaada9bed224956b216618aa4e72c5380bcc5d58d011949d1bd40f2cd0918b581c103ee8225a4d51242d9da2a9cb55e3809cc5358316cb19a374c0f17316dd0450d5786c21beae94032ad34267b5ed1a6b05390674b4c98505b2e765230054d680d812e562bb60f171d5d2af02da18e0052b2128d68ec6a9734d4aec9dfa65808d2b988414b920c7075cb84e9a31d889a7f713dd35beac8d2664bae8d387206a71a4baad86955ca962b52efd494ae53853162de0639afa22d1db93abd634fafda6998275c84cfa1d7532c964d6ae58bb0c540dcc51b0341b485519351741645988f54b9a96abf55b4b639a758e748c27124cc101c0840d9aa964b58a16679ca95862b94eda44409170a8f58c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v149:=seal70 0x3ffffffffffffffffffffffffff 0x410000000000000000001 [(v143,none),(v143,some r70p18),(v145,none),(v146,none),(v146,some r70p18),(v147,none),(v147,some r70p18),(v148,none),(v148,some r70p18)] (expandW 1551 0xebd4a5b1489b6a57df243dcd048ee8c7c2de6564661e6de94e826db5a9b0a141678db1a931fdf3150e8c5bf6fdb4c6a11a4d749b9a770dfdf0aa3aa0222592fa7db8b2a4b7ad2b63572bd4daf3114b5be4b16c9ca72fe8d25843386126e7335ccce71497f62eb718344b25b917362653d41df8e0aa7db8efb6b93416ab467f45fd4aa4e7f2a50a25b1e2f17b36bddb0e736693c53aa5277ee51a5b0bdb060f7007a226c92314b9d003d05368b1715a4c2a7352d468663e066c49e33077e739bb2c34b29c3d1bf5812c6154d98b213257a8ea12930cc77583ea10bd7ac2b5a93c42d94b1665b6739b97967f7e814589db895964a8d240f63eae472a8d6662b25e6abaa4e971d3b11a9ed8da6c7b3b1c8e95b1b1a5745ea57fcd5b108cd366fb28294355952d64b05154226d0631944f7fac6c65db4d8e4763639ecb1c63f4a83066687d3d50c72ec96aa5e2b04546dfd2a093374ca2a629bbfa064bf08abba5d9858b6218da531ff9525298a0b9a369e3566b326beca2af315d0dd197dca16aa982255143ae153f4139b1cc0dddd615bcef86df7d32972ba73cf3148dba3248602b698190363f0fdd30aefe2ae532861f49991ca8acce22ec192d8604e584c4193147d661be5d7a6712e83198e56d9581dd74e9f90f5dcb0bc6cefbe6aa64f1cc4f4e9554d2b3caa3be54ec15992fdca8369b9a377ae574c3a65d876b59a178cda5a9f951538e7ff3e6af21b2ee93b410c38684db09a741b40e2995678e99354652f532969474c01df0441471cce379b191b68f58b9519b41fa49f95397ef6d4c5b60cab2e537ba2bf2d83a8eaeada325816f4c0ffbf0ead0d540ca34058f0c394f5bd60057eeec22dd60d396685938ae34df1cbb731756bb017089b5a192c64deaaa29b4f27eb5eb42a79ac1f78097e73646d325254e62fec92f1c12368184c1a55bd4b51d092a8cc192335acdc64d5d25465d527318a98ad9d1402195c1dcc434935a1848d0d0dba4d5a55101570acdd2f29aa3059576aed1933a6e8ce84bb8a62f14c73a0f5db61d3e69a2c69c8a94c0e49760f00001ecf00d758cb01c934193391ac81e4cd542374e4feade40166f7c79248d2971b0510d7fcc86ae625b103b91d3c3c5ed4a219b2c246c7530aece888d232427d1ad1512eba34e0874366c45526cf180a8e3988a7c64b18ed856a9e7d637066ae84bfd0c591da6609ab0ef623081f51642b9194cda48c5d6d742583380ca545bd14c6c5d0298dac86c64db2a83b5e553a1b604d0a9eb89ae8fb302574eee916660d3120266cd6ae5995a6d94ba731354247ac5d6b1bed76c58fb58f5c44a034161a425549d4282cd6735e73a4a9c3494915dc22e3ca3199d848a9259ae1136da4c5d50aab03a30156ec055c602a4203a46d836b9bd5716a9d569caa4e7eaa660cdd78a8e043069b1d594831c54f6cd0918b581c1c7284463248d21b1529eceaacc94ab653948199c5358300ca28ddd0c865003069a0b12e990daa35438041e416d9d004e40c9c2b366f16b574c5d828cba74ce2320c698d007dd2485030d6a611ec8aadd79d1b69501d11aa3063c55ccd664d56a956232533389e061d063a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v150:=seal70 0x3ffffffffffe3ffffef7ffff7bb 0x300000000001001 [] (expandW 115 0x3ad248a89a5904c3b5476a9436aa184b98c87ca90aa368ba388113ba85dab62302694300b4fa5b3b400497104c942eb67ce097aad9dd7d1b9471d5c6d5102a8bf4406b55135949ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v151:=seal70 0x3ffffffffffe3ffffcf7fffe7bb 0x40000300000000000001 [] (expandW 111 0x3aaf4530ab96bfefa8bc34a6e343b1417e3edd9b57a0d4264a111a9a3d55ad1b264ab91a6911b98b287f71048943b12aabd9fef6ac35a984682816115d03c14b512985053056672d68bd56c992321ae62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v152:=seal70 0x3fffef7bfffe3ffffcf7fffe7bb 0x300000000020001 [] (expandW 489 0xeaaa78ccd5b2349e55315b52ae4ccd46ad990cf1cc5d2351fcc65ad91347803469089fd532268eef03e94a31946c342e52337c55ab9b3466335488cf097d99c494507fe60f728121f576c1e2dfb001d2b0580ca6c7264ad56b466b244612f6ecce20b112866760c47ed154c6689123109188fdc9598cd96b45594fa7311b72858135fb132aeda721293683a474e81c2ad667354cd1dd1245d95cdf280ca2d6ad932f0d2232235fd800f0f451829d0ae32a6ab668bd218e62b3c9ba88ed55c7e22fa8f50120055498dd5ad31815ab65cb533bafa2688c46e62def762571d6064b4ac31633d86631e19091de90e3b3d00b045452d552b65cccd4cbe891a47315f7373a62f518ee114d96bb113415ca81770b5d12d02811848a6188de6ab0298a6aa55cd979a9912fb47746232e02c5b5c658c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v153:=seal70 0x1fffce7bfe003ed7b0f76bd87bb 0x200000000300000020000001 [] (expandW 126 0x756b94cd7a90d25d3c4ad7785dcb97d812cebada31c76037c93620404eda3c1dfb08edaa19018d614376814cdeec1694d9bc6ce972348cbd5577766710dd136b83259e862d11a9ac1e5c263ca0c39561415058635fd60952b834f284377ae39b64ce9dd9aa8ce64f2ecce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v154:=seal70 0x3fffef7bfffe3ef7bcf77bde7bb 0x200000000300000000000001 [(v153,none),(v153,some r70p4)] (expandW 937 0xeba63bb06377bbcf2278c654712236b4325b59fa28d211cb0efcc7f32c28e1c6f516a705013c72d92b8eb88ed878e3336501f5cc4c01ac65065a019688e5d17ae69065c11713177d41c7731035540daaa865977457c91dd244dee82666c45f8e1aa8bd56432ee6a92b11a0c973d85ceb5c7581c76ccdb13f556b64cbb28693cc43d38dadd8bae62b8ad5551fac10bc5f891fc8df2ed179e6263752ab81ba8184d6ed595515b2a83071fb19441f9ea2baf31304c790611e3c547c703bd44589658f5225cb696d70673d34eee6955d3a836435932f314308376f316740361284263ca07d8901acc805256b1831e50839117940ca1cbf0d272ba57e62db84fae197d849a925247babfeafa135c67040a73a77576c99702a8d19061c28e6bd5db867dbc035b04f1cd33674eecc3395efdedc05222a611aeec6e3772e1087708b12d112caa75090d872d8913b50f0761462b9285832c25a0889b143461fbd6fb4cf68bb75dd459ac7456c5ea31ab23530d05735ad55d13c563f4c03149684bd2141013b48f07a0e3e13c4ae6cc8c35889a12e4d4f683097c9837284dac8d9b8ec1685c6366d3ba56986ceb142c62b76604833299e13a19ab831dda6a6816eb951cb0accd6ad972674ee8d25ea8cc70f6317d5c72e863fac0775ec217124380cc0609190f1d5db061690c34564cb5aba775ccc348aaedcc5fd8d00269861ddd32b3eab091b6a6467b01d0a0dcc6689b6519a3ba5654ca7819165146ee8660f6d6a6a870257048e8020330648cde365ad599ed25465d3988283188123d45574fd2308f11348b75e699a278b5aae6c99a2f69dd90c4574162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v155:=seal70 0x37bdef7bfffe3ef7bcf77bde7bb 0x300020000000003 [] (expandW 57 0x1d7814bdab674bc204a3edae4610b0f21a1689f1209099a407880283069c6ad9bdd2f0cd518b64d8d810b4c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v156:=seal70 0x37bdef7bfffe3e739cf77bde7bb 0x80000000300000000000003 [] (expandW 99 0x3ac9a632f46b2644f1d3bb45e6a6a352ea5a06588ea776d04843868896cf8d017b62c24862b889b26599555edd1919573574aae2c908c44d6ead614610d10d56107826ad9e2646bda3a5edd6ae62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v157:=seal70 0x35ad6f7bfffe3e739cf77bde7bb 0x300000000000103 [] (expandW 114 0x3ab5c065eb5ab64ce9688d7f6f71fb970fb6b9ca98e81c77166e11258704e92b01accab65a991a8dee9e29d1b04e5aedb955c138eba0f2a6140a46124a0b49701dd8330f41d1adeda41e3533568d9e37a3697a4d5cc5b79e850c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v158:=seal70 0x3ffffffffffffffffffffffffff 0x300000000000001 [(v150,none),(v150,some r70p4),(v151,none),(v151,some r70p2),(v151,some r70p3),(v152,none),(v152,some r70p2),(v152,some r70p3),(v152,some r70p4),(v152,some r70p5),(v152,some r70p6),(v154,none),(v154,some r70p3),(v154,some r70p2),(v155,none),(v155,some r70p2),(v155,some r70p3),(v156,none),(v156,some r70p3),(v156,some r70p2),(v157,none),(v157,some r70p2),(v157,some r70p3),(v139,some r70p1),(v139,some r70p2),(v139,some r70p19)] (expandW 131 0x1d5a8ed04d84ee923ee01a829050f61b4e50a103e738b5337b474c88c42e3236d8cb9b4d923746433d291197574b7bc326ece9476865960c82ed232b73a05a57d8190f734b3b1a4565269f52b22966b52a3c91d1276d9296e9226c25ba4901831d108f45d0ca74c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v159:=seal70 0x3fffffffffffcffffff7fffe07f 0x1000020041 [] (expandW 109 0x1d57229855c8cda999d225b464c9bbe7c22076e1e186037483ea85ad688cccce9573349846e62627005e70763dd4ef4aea36dd26cb6d1746129abc3198957007d13a720043e70acce4b4673b45a9922c95cc5b5c658c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v160:=seal70 0x3fffffffffffcffffff77bde07f 0x40000000001000000041 [] (expandW 795 0x754efcd246957346e2334a91ab177ee22a2b4622a2374851bb46637c8f234c81a374ba235bacff8f7299a204ab3f8f2832a7c60332b53da205cdc4652234141853731b6b74a5a50c5f54dd03e9cb9571206aa7fd76794fdc4dd4591323d803df653dfea8091bae62d20c46e9156a269091e556ea29c719a557fd1da87c1f2a2a4db0e948d5eaad4c18fc0438d40afd2988d18a00a217d1d1090562cbf6139946b81bf196a54f5c86a8b54330d554c186d89a4d3f353395c95a322d9d220664d2a298339ba45774399288d81aec47082a9e23c30ccbd505e2130acd683729a992d8d52cc4ba46bb619ba1bf2be1bc78437e03cf1ab317f66617b0eeda97a86790c2994f5a93d455cd18afb6b8c6653d025a4ca19cec81a320cd3047ae6c329b6153256c11a21b185a6850ce75a9991522e6e6229a5a62e4a5745be2f1a40e53ada3f71169d3894434e19547648472079a236f8b4ab919819d958547d9309f969519937dddca1fb092e620a89a23a42422db398b2dc968754731277c9868a70b6881ca7a4466d4ab9333a048d2f6103b1d98d6c1bf7ad82d63ee32ae4b4673a048dcc5bdff50fc8e69dde591a8611abeb2c83504d7726ce5287a66846afb03cdee5c66d252b8927a1489009848a10a1fcc800250935288305c36e032a315c3566adc6157333a1dab4e5eeb30c6eee0bc67d63bd3a66c0d741340a0461229862331fd0a7053157370ce74b5ae53d334584640416242868c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v161:=seal70 0x3fffef7bffffcffffff77bde07d 0x41000000041 [] (expandW 498 0xebca0a961a9a999d688d7f74795e5108e40f0c137403ea86cad93f4d2a2c237315c178c1d856e9b7f55d459300f9130d4ee54d4cb81546e6252668c1d070d2ad5c8ce8de919d077d5d807be82637483e91b01179455c51905466e4b66333ad43df32f43ca13301db8d307b6b91487264aced1d244665b223403dd19bdb388d87ce011ba418e8d7ca4cc0e4399d2a5ad467319232e3474b1e620a232db434ccedae06f18ce69d2d33c6f47b6fce8f5973a1d516e91ef2d4b5c0df9c959a74c8ccb6f4344cdb060993428a73e2a19b59dd25bcca61055cd831e331b49aa25196b1605ea31ec462ad07d38bc69c72861e1572d6baa2dd3c48c8e623ed90c04d26f7417d74a72266488388e6e8ce1599c8ce74b48918bb7930994e4dc64def998ff8091a88d8a75bc634ac38d1baa997aabdd3c64cb98afb19ae8494d8b08c9eaab023d6cec9620f7b069f58d61565da4e9c76dd60f4cc39d4cd4ab932339de25b4657ba5845a058b6f2858c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v162:=seal70 0x3fffef7bffffcef7bff77bde07d 0x200000000000001000000041 [] (expandW 1129 0x1d78c3360cd0aa7b973bb671bb03327a2dd06124a01d70fdd118e0d43318a52ebcc51c4d4f315dc1a86c7543e760b4f90c8e60a6ec3b05af61af8c2b8d876b90cdbd8346323dd33f3e19e6b5cd8a72ba57e622344a46197dbe196535d7041fe6b604dad119e8453cda1f16b40696d1af71aeccec8bbf70e587456206a214d4678c35d0ac590069ce6035693489c5bed077ecd3220135d7989499a3349ec4f60ceef4f19be3cf377134aa6ab90f1b63b02182511ff154fe6a3347fc07dd31614d7ea25b293eadf98b40260d8dbb0e249253ad85987ba78dcd4665b44ccec922296e7d18b4b9c6d645541daa2cf7d49ed2ab531d49a7008eb9a00ef4e848e33e1a7e7e2da37316eb223b057e49dd3170b0faaa8542d809e4d9a66e3d7329da2d5774dcc4152d316069c1307f3e360238f61f5af6121f8bca3ea80dd604966dd011ad602aa3dd5356462d5f57e448ed9c4672325b9a7ae576746177618b8bc69bb8d7ca55133a9a06577b0cbba1d3b6c048a6ecaad2e4c9f54333d1eaa7b0a5b90e5f35e3f21fd648f52a2a469ba656ec2a7c3aab04fd60c7ae39b6154ecc334428b5766717b6d06695542866d5302600409da87ed93a82126506947569a78b53d19dd9b315ff0d699ed2ac94317903b4926c9cf0516f915fae9b49eb519969e32290ac635628659f54674aece8a10ff8dc667450a99ce30d9246a69415cd19b55de37499fa61f9fcd7009c1347ed86815769e39a571dc726516ba59b07a132b884d235c4635336e3d9b8b519e99156efd5b250b18c5813729ccd729bf1ee95d93262341408ebb70fe716c0ab9012c333bc6ecdc771e795d5998aa0cb6e77836923183dde75369da05ea66b0acc336b7856214bacb98aeb0ddc8a93d036ee404846765c235acbe6a93095acb04fae907db01d76c1e6b4667466d4f74b99a4c2abb7317f6c8253289d63606449ba51a2744c24eaf847119b7353d98c8ce89595b2b88dd19165146ee86416ed036a8d50e04ae091d004e40c8cca9d2d6b369199562e9cc46418ad8123d3eb284655c53b63a645a0d8c4cd7aacde2d6e19b9333a5b44f74c984574162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v163:=seal70 0x37bdef7bffffcef7bff77bde07d 0x20000000003000000041 [] (expandW 71 0xebca50f4cd1611a7ec0f36929581e2e2405b0c3d23a6c26006751a28246da50304f894595ea120cb9a99ca7b464068c5b066ad0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v164:=seal70 0x37bde739ffffcef7bff77bde07d 0x100000000000003000000041 [] (expandW 96 0xea26a8ccb2333bc6e3dd25b440cc46a4c5a62ce29c80bc867373e6995c48a69617638dc6676d94d68e994b28a6c6955a754d1d750c22d3018734a4cc006b02738b53374ec8b729ed1d206e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v165:=seal70 0x339ce739ffffcef7bff77bde07d 0x3000010041 [] (expandW 114 0x756b9460cf3df4eb446bfba3c7ec0f37b671f5945dc20b669050f21831a9919ca74b729edcbd1b3a9b4aad62ae00f2ad336d1e72a740a046126126d0c4081a2d55018e9c191ab8673a5ad729e99951601b98b6a6c1d61584c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v166:=seal70 0x339ce739ffffcef7bff739ce07d 0x3200000041 [] (expandW 110 0x756b9460cdae53d333ad11afee8f1fb03cded9c7d65174a7868b66908ad060c6a66594667b3a5b75102cb989614ee18e556b4cdb479ca9d01dd5849849b4310206a74a04018e9c19397653d6a33333a5b2a2c037316d775db0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v167:=seal70 0x3ffffffffffffffffffffffffff 0x1000000041 [(v159,none),(v159,some r70p2),(v159,some r70p3),(v160,none),(v160,some r70p2),(v160,some r70p3),(v161,none),(v161,some r70p2),(v161,some r70p3),(v162,none),(v162,some r70p3),(v162,some r70p2),(v163,none),(v163,some r70p2),(v163,some r70p3),(v164,none),(v164,some r70p3),(v164,some r70p2),(v165,none),(v165,some r70p2),(v165,some r70p3),(v166,none),(v166,some r70p2),(v166,some r70p3)] (expandW 353 0xeac8a026c477496f6f9540a7e199228da5897ac83e72e19ce96e53d02462ed4d94ed19297a43a46426e93d86484e91f6865ddc19277b4adb5a42d819636b35d6ecd2bec690f729677d48a8a4d36a5669da1f1c5fc75da808564f851c26c0b69603804868b51f39c5a99bda3a64d0a3e64751a06c37dd4401ad55135859353b71296d9226e92cd0951248ea10289bde130ed51daa5dab68612e632172800a8da2e8e2045daba232b573b56123088491b3b445894d889a4599b3e70b6eca333d9d02ca3117f44d1171597c883af964d601831d118dd117e174c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v168:=seal70 0x3ffffffffffffffffffffffffff 0x80000801 [(v167,some r70p4)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v169:=seal70 0x3ffffffffffdefffffffffff87f 0x10000000000000001041 [] (expandW 117 0x75a14c8701a6b77eb61a538e2044b118140d96206cf86df76a6a814e12b48c7755db3d22225007badbec2308288248621cbb2c5d829e9c068c5148e3590cd5f1164523aa8284c62c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v170:=seal70 0x3ffffffffffdefffffffffde87f 0x10000000000000400041 [] (expandW 101 0xea46a9a735a85ba65d2a7a7204535c4a7840d270ad7b35643dee8dde3cdd3c4e92edcc52b4aeb6ada247aaab06d7b0795326c48313618992c766d83224e9c6d074e66f1d2d4adc14f665d3a57314b61ad8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v171:=seal70 0x3ffffffffffdefffffff7bde87f 0x810000000000000000041 [] (expandW 969 0xea26a6e53a20dcba6ce6a3de377c158d83177f1f1b52bb01cd46e3320cc6c84fdf0fe02562909f89bb47c6a1501d3164bbc254dddc95698a61263714b5d4b4e9f4268259b35cb111515aaaaac71e9aa284ed7b040d6b2aa9891f6d9b95e0a8a1a7ea6c19cded13915978332100bd879ba654247675340f8ccea74d9818dcdd27a042aedc73c07d96006e50067da7668a8f574085024699b061b659559b7175658c5d597406496008a20dd8a28d133a26b93cd8b23d0377055151e372ec8fe3d28ff8f5a2376cad668a04acb378b454bdb50155d9535033159749056d1dd831ce821f649443900f518eb32c56a98fee34621239550bbd05daa6074b4ec2aee80976c16e357664dc2d236d0a8bc581fdb137462b6d2b2a15b8ee9b4ae8c468db063360d77c9be45195e56cd65369e88d1ef19461395b056b74a6911aa6e9426e94bd881404da122cb179418c63da2df1c40760ad86f3c9a1a08e82691ad6da5b41d83da01895d0e265ce28f40e50ad65a5768c4745102731a61f7ccdea96af99f343d03b059a5a7357642eec317b132b9738c7ba0f3abbecb530e9f3943a6915341e689acd976d39bdd55dbdf9a91aa05d2ba00d97373cf8208443074049056d371a582a66ba2949d81c321cacbb45d320a7a0576e62fed9adfed0763bf33576e3de8a66194376066aed44d23351aa1d26982d874091903271acc57378e95d2313e9f907fdaf689d061503ce4dcf2268ccb2e4390353886daa01d1c6c98890252c866b92a6043ef2255008c09dd221ae5da62b140ca8c57013baa26b0a7222d31c309a61bbbac2ab8e89edc6522ce90cd0d66c90a2c3585059bc6e99a95cb1429ee9d8e92e810588a6c68c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v172:=seal70 0x3fbdef7ffffdefffffff7bde87f 0x10000000002000000041 [] (expandW 736 0x3af1cc8d3d95d440f4469759ff196a7b74a2b3f8ca832a72e1b94cdd256501911a69830a66636d6e94b4ac316fa55c68f5450f5070fa86b94f5de2a8e854fdc6dd2d9e3c3d8034680554a8ecc4c58acc6136cf1488fe570da276c0764ab177ec329e9d4fae3a8c84ba0cc6e853c344d12aa15834a71c66130076907c4c6aad84dc3a4010a03441d20252b994f6285bb60275189dd78d6450186ac552c733b6915dd0e64213606bb1b442e9208f0c71211e9a065966b41b9448546a96625d22ed218ba1bf2be1bc78437e973c6acc5fd9ec2f61dded2dd0a21851a99ca4f5450b462dedae318d4ccb8a6aaf74c81a26c19a60eea27509364360319fb29e818a705d988a69698b9295d16f29d6d2078bc68fdc45a74e0890926230d1d96818685337b2d20602a3efb40fc19514cdd7bda37bb030fd849388d5a220d366e1507468f5544e39893be4c34539c6e9353275ec3fed2048d49baead8381ebb07ec3b05ad87852006dda6475cc57dd754fcd1aa209d3f78c9d0538b77263bca50f4cd3d57d81e6f72e3369295c49890a2b5508d46cc6122849051e0a653d6a66e032a3462824cd5a18864d74423903cd0cb142ec7bc47aad2064734f310ed5a72f301798ddc1e84b3eb1de9d33606ba098889474c9774c5b4382e37450ad4cdee5d8f74d13a405a058a3c88038c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v173:=seal70 0x3ebdaf7f903de7ffbdfb7a5286f 0x80000010000000008000000041 [] (expandW 91 0x3ab5c8a43573232174e5bd3dfdb8e024696fc5ad6b7e2de71dfb7ecb41a6000017a5c4cde8572d65a4eb8f72feac2a45129e14371e2f1a3f65d8377ad82d7537347b995c996a16f6ee2748f74fecce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v174:=seal70 0x37bdef7ffffdefff3dff7bde87d 0x400050000000000000000041 [] (expandW 67 0x1d400f4c857244e688d05954c0e1bdb8146d440a9f4170a541280b3d371a2102c2f2a2498452369a3880b7197271ed123462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v175:=seal70 0x3739ef7ffffdafff3dff7b9e87d 0x50000800000000000041 [] (expandW 84 0x1d4e855d8e99685a353557053d9853476d00928868fc70b82b5733512a7a66444e620a1b2b613330cc4616ad174776b4db06c832e5ad198adc14e3d911b98b61ae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v176:=seal70 0x2739ef7ffffc2fff3dff7b9e87d 0x50000000000000800041 [] (expandW 86 0xea74436c74cb46de32370591ecc29a3a64b90c0e8850818d4b82b57344acc64f48c8e620a1b2b613330cc4616ad174776b4db06c832e5ad12b74c14e3d911b98b61ae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v177:=seal70 0x2739ef7ffffc2fff3dfe739e87d 0x50000001000000000041 [] (expandW 92 0xea26a8c9a2b938299b88d1d8f662350332480bc91d2e1881a7447aa758ba5c64ab999dadfed24c8639b0d6034d04d31c585d2b610da0ce192b74ce68c53829e91dae62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v178:=seal70 0x2739ef7ffffc0def3dfe739e879 0x50000000800000000041 [] (expandW 96 0x3acc33510d4e8b715a2be5498d5cd3803636dd98d6c61208481898d4add165869ecad95224cc62eb85b2b6133d14241a04dd74a5b691a419c6a5663344e0b74591eed731797a8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v179:=seal70 0x33bcef3bfc3defffbdc7394a07d 0x8010000000800000000041 [] (expandW 88 0x3aca02862fb5ecd5a0f7be9874e3b0125d83dc8a566e26736f4ed829eaedcc54dee98b720c6543974d0932c28655b6ad3a73d876e50129586d7580d7b069d0d14ccc5429ef1cd3a57bb2ecce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v180:=seal70 0x37bdef7bfffdefffbdff7bde87d 0x10000000800000000041 [(v179,none),(v179,some r70p16)] (expandW 738 0xeb251454f52aa9a85d275f2f559928b40760ac478d9089a1265848c748c76b2066153d188afd2acde3dbf124974c550ec2a71404a6c1ad032311246f1873f2ee9b98a5cdd18a44d729056ecd3d99a9e141624aa9b062926f3ffd9a28dec1039a5958320c6808c828baa8adc65aea952ed10a731269d0dbb4745a5a73e9936d7453891e95957193da2bb290b6bb2b19534625f8cee82ddb2902987b5696b12307d7b94ccd2b15a999a89cbb2d98b6bae8c2d3a3fb0d7c281ce22d0b72871dec30dd6037b6113552206ce8fc35a85a2bab313f674050c5c506d9375d064ad691351ad2306ce66c52b7355da2462f6c193df5b7525dceada4add26829c2d1d4f54c89ef1e6b5382c09f9e625d06636c1859f355e958a7a6576e98e90c46bdb02af0d59a4239b262cf2c69a76b041aae3d9b8e6bc3e39d09776495b6663a63cac79534693263ce3a65957a54f4e92ecc2eeab16c1a604ae0b4c6ad815b8335683ca7a19ad418d50d84d628533c7a1f5ee9402a84e3c6187d9d1436e93500e9031a81690cb9aa250c2474b6fae0a64f65a68db2b8bcbac627728a3774320168d52471cd29623a009c81923378b50b3452a769d974e62ad78cb182db261729ccdba6bd8a64a9eae9c38bd4d502945e3b091952ec32e90ed65d345339a54f789d2bd5db9884c9ae88cd46342869db576a66c5ba8c54b6d08f1a85ba2cc6736f4a9c7b2a3b2eb40b1797a8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v181:=seal70 0x3ffffffffffffffffffffffffff 0x10000000000000000041 [(v169,none),(v169,some r70p16),(v170,none),(v170,some r70p1),(v171,none),(v171,some r70p1),(v171,some r70p16),(v171,some r70p20),(v172,none),(v172,some r70p16),(v173,none),(v173,some r70p16),(v174,none),(v174,some r70p1),(v175,none),(v175,some r70p1),(v176,none),(v176,some r70p1),(v177,none),(v177,some r70p1),(v178,none),(v178,some r70p1),(v180,none),(v180,some r70p1)] (expandW 1861 0x754d915a3269bd22a464d360f1fa1434ea4a15418316235aa87eda4a10ac389f4811b72042b48a9aa046b7550d04e8f74acd536cfe6a0a8d3ef6e6f72e1552ba63a1d439601831a955eabd9531190f5507a12c1ddc2bd095d8d9474422c76d00606b831a602f33a86a566bb2a8b284a23b3acd446811b21132f6e955c32e99d22d4324d2764d93218f92771e8f86b6d18cf75196a28fb2fb8d2bc0a350a662953da323149d4a331b6b74a5d50da8d4d0c183e9081780c224cab29edd44ea314ae998c2ac002993d73046a362300ca8510490075fa4cda06a6874ba27bbc4a65689e53da317f7c23d4328f6297097b629ce9674d98ca4a8aa37653d388cc9514f3895538d7a84a6a290a1d86138b01ea15ba45d60c5ea8adce68904d594f48dcc4fdc190cf697ed324e71aa0e5befb5333512ae6594fb288ab51369bdd05d11b40f9076752526d46b55f05830e26c5393344891bd6f5330ad29ec0c8bbe52815cecc235fd91e6ca5281e2e9258cdaae95263a0d3471b088d93fa8f94a82612f536343aaa805c2d64450b3157276c468c5e50ab4d4840f44d91aa5ee906f9abf7d371a8e22e364acb35884388591447d51bbf51daf74f1393bf2d76ec180dc00c95b67516fccd4f46ca5bea538646e1dd80d6e87f41f38070699d344eda4d204f962a0ba05b4f2a9b9d390454d59251a1bcf29047ee8cdec29195cdec5307f7ecb35a85d2f3175d298004ed487c4a9682c6311998f3e9041d5b02a5d865a9859f219a2cae6ce7f1d2bd988ad3fb9bf3149a9b6b185790c1efce4184c0e2ba66626b6d5ddb0668693d128f0af6984c51fc27ec5ca3354fda0fba234cd8337b9a297d3d7ce604e93b88ad81bfb71d21558975e415fa9852fbb0c5cb2b0641aa06d81262bdbc72ff4a9ebcc4d8562ea0cb951b07cd5806f32c57265a85bd1871febcc52e6e8ca6f5228189dc5e4573c16ccf3340f4c790d8e1491345aa91e34295b8f660efc4ab486c10cfddbf07955aa4a1c65194094c3c301683332b99abf352a14f4e92b2adba62e2a7455fe48d99ae9b42234d19c468ae5add2b792b749a220e829c2dd752f6e8c86b962857266e3a69153db9889b321a55463d6c2b7d95ba3cb1c4bb0ca14b119a9cca1154182e37a3115fd55189aa49e8604d23d1a4534edbffb95ce96a14e927553d80ae3d13a6d3b6f96fc7152746c43264b255ec533397e6b9631a88d0a8dc0761c371e7b0facdb0b2ad83d7efb8b50b94e732d23d54d668d59a5a5458d468e8fc63f45339b7a68f4feb0a9028d1e4ceb865184234d3fde445e2c6537a784c6e8c72d79a42f14ced10f6d2da159d934caccde2eefbf5a9c165a510a52c88a2855c60016396e92915368cf6d043e2944a7850cac53362ac87978d72dc15cf3bed3befbc89a312b6b94bdcdfd8a66e9b2b93b8629a10923c846588d37924780c61c3f1e996e73345337b9a8ca5656b615592e24189b0c492553730f26ddce3064632c532e73df1d2cdfdb98a46dd195a745040bb06350e0d90a1c2b60c64d4cd29e1c3a4456b96f4adb7d2b657360c5ee505d8483092e990da4eaed8ab61d0280660c90642b93dbdba6e39a77e9cc51d8303b5977aabb518ef60d32c74c9741f6c0d7423174cd6285337a5729eb9d274bf574162bee52b3d4b74521eda9677c93b71296d92cda4a8848e2480c18ea3c93367cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v182:=seal70 0x3ffffffffffffffffffffffffff 0x20000000000080000001 [(v181,some r70p4)] (expandW 2 0x1d492) (by decide +kernel)
set_option maxRecDepth 15000 in
def v183:=seal70 0x3ffffffffffffffffffffffffff 0x40000010000000000000001001 [] (expandW 389 0xea2c356b16b7d8f494649c99a8c0f311f83bbac68ea0d6821d4ce954de55999a5594c53829cc464194480da7899c80f80a21511adc52c1e480d531729c14f6e627eecc356bd3dd7042d830908c648ba92f554ab79538e51d30beb06669b4563d50bb55c92f79e77ca429eab9546cc6dadd1ab560f4a55581f45587224ccde594dbaa8c5245466570c96563fe3a671ef94cc46a2bba2bf1add0974c7fd338b9429ea938e62bedae50224bcb4cd5be53223555830ee80f43034e00ba0675c8266425903cd6820f1e92b554be6ce50f289dc6f46d04ed422c591b55004ea81d66839c56d5fb0bcc79429b0a1336119d383b24fda56b4c3613d564e54b1429eade6cccce02a7e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v184:=seal70 0x3effbffdec7bd883fffbbf4a7bf 0x40008010000000000000400001 [] (expandW 60 0x1d466a9373926cbc156aa57c9eae9d3392c46bdb0c58a8b595c31be855fcd83ef903b0c195e793daaf2c5429d299d9e32575e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v185:=seal70 0x3edfb7f5ec7bd883fffbbf4a7bf 0x40000010000800000000400001 [] (expandW 77 0xeb28a6685d7064b9ec3aa717acd52be4f5a9c1666bba6676f29b40f179418d742476bc6081937761a15adba4ad07946b069c999d337aabe4a9eb57829d299f1b2bba5e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v186:=seal70 0x3ffffffffffffef7ffffffdefff 0x40000010000000000000400001 [(v184,none),(v184,some r70p16),(v185,none),(v185,some r70p16)] (expandW 976 0x3ab06975ce4ceaf93a481352eb50bd115b11a2b9764ab8e6aa6671ec9aaa3549d2bb045ed82be2d3ea630040ec3263a3f86bdd1537be93a7e62fb2a86e514cd0bae0c973d8754e28f3e6a70599aee939c0cd4da078bca0c6ba123b5e3040c9bba722ab6e92b41e51ac1a726674cde83a6a2923667c5774dcc52649aba4bf58557eab336a21fa52a61b2c0f2cf4e0ab49e67aa1b90a1c2733f2161df4f78dab3a01b025ed44740eedec10ff6135152da071c86fa66f055bca5d98beb9858ffa66d6af93d0b4ca4b33f950325b67b2cf5e99f93964b2742aa7881a8df79d029696a3516bd17d852f0b590192e8f5741a0fb7480ec6a3383e5533392e18a7b672ae84056faaf2b4cd29d21855bb1d6ea6b48b3cb32a66d42b3286143ed097ad831c95ba34e742cc99c6ed2cc69a74d403e5a5b33399c5cd8329b09776495b7dd1b4f52548a9ab3d4ecabec197593d4caa54f7ca55d1728e2a6d135cc7b2dad9c7f1fb60c7ef8c0df82d53d5df2b3579286fd07606d8cfad9e34a9ed55d0be52bd6563a6235da6c34f6a85f3bd559396188d4cf9705156a7a1576aa5f366446b7b6b9408aaf25f2b59688d0d6743218d369df77dcc744a883688ab5aabaf256855a0dd193dca5d494d6c4143630840d3d6a1702a4b6667134f5ad3d6b6b6f567a99cce8d50e8d88cba169adca3d7966a1529d664bab0a1768cc6cf618e5747de253c20654660d360abb40d26d860588c69b313c887c566724dcaed54ce80c6093d8251249a90d8df432d38c9796aa57cccce9432a7b0c581d99c6112b131ee85903b5fabc342ae432f3615ad67945563a5c6672574e624b28ca087a56e695440464f7105a8ea7da03368471a852a7ba789cbb46295d1133e31a9425725603aace6a0b7b50d2badaae8f14db6845fb0ba0821dec20557cbcb4cf8c93a8c47b232c6568153d100281e2c1a85792ad66af9561abaf314889391420ed108cc7304cf60ad6350bc6abd252ade6ce92a7a74a66a57516289ae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v187:=seal70 0x3ffffffffffffef7bdff7bdefff 0x40000810000000000000000001 [] (expandW 1152 0x7586054d5c2bc5af998aaaca2853d02d35bbb6255296b1775831836d1eb66c55c52d5f8abc22bcf195110d7d7b057e5b7ab6b83a5f46dd097397e186631b4d7885c5253a2c69fa4bb94f720aa44d70cbefcc04313ced5b02af05c08d5056ab5d2a667c62a50aba74e35659f97b00efe0a0861584555592015798a70592eac0b119065168bec35fc6d92631f6f54dd66394564cb2f95d99d58a74ce2dae0d08a2a0e0d9708ca3574101a088163dec08c28076c1d8abac2b6603b6060d9d5492a01fa2d77e5dca0b14967ad8c2d19a86435a46a94ce2add51adafcf37cab0918e1bf7c056c0cacd60732a9b950553338b28d525ac2aabba318c0e6f22bb6608310d8403586b655fb4d54abd5790b164b3cc51b3cc602d0dd831ccf8e555034464def6095c82a7300c142360a0b8e960bf05f2a666702353cc51d83134fca8637a9ae54aba7793d9985954928a730182874be6c3b756c1ec78d38f728cc5695d99a9798a974392e6a156c2ad52f9aa71ee953942aec5585b5852f4862ee063ae8a6d83beee1347af9a582fc96ac5f27b08d533892b0c5b092635c63aec32f982762ab52ba62854a77953953bf4a26b631fbf303506b83064b3d18f598b8241a3ae31df95ae50cc680c9b412ad354ac90b33394c974f667121ec2b3b0584d4734853d5d99fd92bdbabc5bcf247a8590d74464ba098321f97401e1fdd31c5048d23dc373ddb0bdf6b039c21aa6089d6b066f481556c3b66e2d6a95d214ef33391eaedcc535833f78ca043593c529553a65335aaf95d588d3760ccafa135c6738c9d2a5a9c55766796acc46b814b5acb1fc314e3164db61ae0021c40998d2b6a8e78415492b552887e99aecced01b3dca28ddd0cb6d26034d0104ce0e8d2517882d8686748da06d738b5931857952b4cc7bf5586aea757064b8253a62f8b102b1561131ae86cfbad6863d4c6a11a4372d716b152ca3ecb25d398b0bf54334b1876fd612c53318f2878b8b1f35018e84c7b07af46a9bbed876a99a870b8c97efc72999e591cc5135d183de58cec096bb1e40f174dbc85000d38a94c60d818f07f686dd761ade560d37ac2b7a5ea9a954a7de3ab33819852c08993c60f3bd6c389d6f1c929a8c0670e91a21eae6a413badde9a4367527885e6569394aeecc4e5762b418d2b09dc84dd0db0961226c14c8cf66b0adb81ea0536d83ae82f9ab14a9ecccea3174d081eaeaa8598bcd1139978c746b552c50be64f1d2b15ca7b3352749740ace2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v188:=seal70 0x3f39ef7ff7b7f8431cef38407ff 0x40000010100000000000000003 [] (expandW 95 0x3a89ae40712a90b6568be4cdeccde38091a6325f17ec964b134a518336a4d952942f95a66f19bd8a72c20ec18d2dd840dc7a2ec9e306fd8b60ddca1ba2d6a42755b07af40eea285b297cc97a66a6f4c9cb4ce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v189:=seal70 0x3fbdef7ffffdeef73dff7bdeffd 0x40400050000000000000000001 [] (expandW 59 0x753301f5d0960448db18bedc3483af140b2cd8e6089eecb44ed484364588adc1bcd582dd49b215ef33339ca93d227310b60c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v190:=seal70 0x3f39ef7ffffdcce73dff7bdeffd 0x40000050000000000000040001 [] (expandW 98 0x1d49ca6794c0692b2bc4ae78fd51d718b213b4846618524a5f2b4cd4b53255caf7e86b5d5318502955a1cb64da9fb011848a618f5e62e88144523cd5899525aa5f264accdca95a446e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v191:=seal70 0x3f39ef7ffffd8ce73dff7b9effd 0x40000050000800000000000001 [] (expandW 143 0x1d589f14d11abc9257905cf246dd185b6789a14be9aba12de632a9c1e2ccb097108c131dc133bac2b768e1126288ce621d7565cbc14e99d5f265a9e91915798a8042341b663b4a96962d097b6dd2c46d6b179418e603ad6099c1574ad2355d26d20c932928cccfcb96a14a9d2227af314b61ad8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v192:=seal70 0x3f39ef7ffffc0ce73dff7b9effd 0x40000050000000000000800001 [] (expandW 290 0xea5629c6526296ba95d316559180633605b2e5dc34f52bde6994fd998b863d662d4816fc4117236d0280562065319bd482d05b33339cb55324a9ebd223338ba7318bf3c975b8bc5b18cc66f0011941c20c94329a9ca6665e579901105e3465f6e6137b76231e3192eba568329b314b46405b2654cccaf93d6a9489cc5d58337b230c7afb1e68136459070508a94ccda954a7b30a764d18ddf16e98f481992eef929ec9618515dd15f0ec29675862fa7068c753251a831acc80568ccce4d9f2f390aa5aa538aac7b2230b12929ecca5d5604b23c070a10984c6142762cbd24cb999b5f2a4aa50a7488ac7b0b1311ae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v193:=seal70 0x2739ef7ffffc0ce73dfe739effd 0x40000050000000000000000005 [] (expandW 283 0x3aa9896d0db316209ae8d21f4deb0b2055d0a7701c859ca799cac78d3bcb922b3cc5dbcfe3abcfe32bcf535e78dfadae5e4d5cb2f4cd4c9de8d3b7aada1a5afcc02d975d0c47401ae66aa28598a88b54a640895f57f3bcee97ddf7653888f12aa4d7d5b86c50ae52f96a648ac2defcc1d60a3eb619daf601ded60f656350edd9de80d6681829333528f5255a8c555f25d74e60aaf592ae49ca2321425a62f8c4e91fe9547a4c64ca99a92ae5abd142999297c9c4644ca8ed0a05e31c436422c879b4ab64abce64b599995297cc5382c88ac8b149b68c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v194:=seal70 0x3fbdef7ffffffef7bdff7bdeffd 0x40000050000000000000000001 [(v189,none),(v189,some r70p1),(v190,none),(v191,none),(v191,some r70p1),(v192,none),(v192,some r70p1),(v190,some r70p20),(v193,none)] (expandW 1634 0x1d7a95219499a9a51a5aeaf01b8bcdafcf3eb33cdedee108f10267d42ba3726a4aff530aa6c1ada54cd4863e6af339472957d8bc5d2f6a5ed8b96f1633c5cee2cecd6363d9b163119d5c612933a529ea94c212e2333ab654de9f9a99932a791df3696a67795c646cce9ecb53b11a242d6c25863c695ca97c9eb9b25ef95755ce251759cd15ec286aad6e297994a4b18bcc25318e0eba79e1406b220f1b61d08a4fd552f9658a3d733352f3146d11538c625499fda98052a62957bc746a8a4e04b3526c3e908739941403a8aa5558be4c9cf1eb9cb734c0d927b1ad82046ed75b4a3dac25b298500f0dc146a2d599b55ea949cf652b73175041ae18c4525bcc3c06fc1678a25c93acba352b0abe5243bf61cee41407d09285b2662a939c9ef24516fb2babf30c1a0b12d83874bd92ba6a3e95d222e9511ce8cb53ae30554cd2852bacad9a24c6b57c032880df8e99a99655a3e29a5825c3612c352ffcd533532c36ab6b8014a6b142e3d41aa911a0ec29770192a0c21f0a1497cc50a71f7e2accc541431ea1e2f8f1a31caaba65e0493d06f5dd7d02d073386c22dd615b2655b74d6ca5f2e5485caaca6b962208108c14f9d62f8831f56468fbc360f3f06ae556a67ccfde4f56628bc0022671a99809f653deae66364c256a0e6a633ac3cf671c52341b462d2cff8cb90b67ccccf59ff0cd9eaf6f4e298d4ad58a972ccd4f446babe0a95bd88f502dd18fdf98cef3bbae5a094ec7f355562a33334d5296a942b77e7ea976126a736914a666d52992a74a3bf190653cc31b1dcb1322a88f2ac81cd533cad7f4a9612cc62585e7acd09b8e6ac56a66c9d24aa667942f9d847f353238489a2accdcc5b2572a992f4505418aa5b1b1e2f16733afa836436ca8ae52d99299995cb30bbb061e9986dbae63074b066aac5bc0c76e55cb075558434d6aa5b2a954a62cce1ca00f3c619b585886e6bc59d8bc5e2d8cec2402f15f490c92c56a729ab95cd9915985958696305bf300589e81d2c6feaa0ce182a4cd4114d6acccaa58ae4cc94e53988eb2316339b331bb20ed83bc0d202a1606caab295ccce2a9f3956622200d69251ee98359988ab509633691a62878b63d463dd929035bee2adaf96600a8a74bdca788175c30eb731dd86bfb3162074b954e98b6ec18f2b0601ecb04cc74d1826b54af99525945cbb3146c579822d32e944593301e2e4c0d6c636d6da6b713bdac56c42dac07a7965a9ce42a94a4ca4ae5035831cef6d2e933510eeb6b681c01c6d603672a9999f97314ecb462a2175b195b31ef50168c6156cb533142bc3e4be729ebcc44da9af9c952be46115b8a5b1ad5b264ac5382b999a5f2a6594f416289ae8cbeda916f249b1219b25fa462e7b9f084f6c6557ac9572d4ccba169063274453065bf446d030ac92f55e46af87d5df83aba698462ec31989704a82d0c707eba38f4cb411e603adab0ab9af53b4ab0ad0aae8f4aac9b2f3533338eaa01f3ed25857a36cbc15ca9aa7258a44ab5cabd512ec92c74978ba6e9ba702048c0bdfa2bc15aa56ea94e55eaaab5c864557a66562d93bc8522e4c9eac0d65fb65fd65f8b99cce8034a133130f45d1be4cccce2ae4f48ac2e9f04ca44f5566285935331d13aee94b8945c9798bad0d5d8bd1ad4ab9327493aabd094f649176d71b0ae4978eab142d99996fc048d4446db45d5bd62c24b292a285999ca4ab923731398207a8cae8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v195:=seal70 0x3ffffffffffffffffffffffffff 0x40000010000000000000000001 [(v183,none),(v183,some r70p16),(v183,some r70p11),(v183,some r70p21),(v186,none),(v186,some r70p1),(v186,some r70p11),(v186,some r70p22),(v187,none),(v187,some r70p1),(v187,some r70p22),(v187,some r70p20),(v188,none),(v188,some r70p1),(v145,some r70p22),(v145,some r70p23),(v194,none),(v194,some r70p11)] (expandW 952 0x753a57da19137e624c9e206c67583f6bd82d7b583956c3b761f5ea0372c351acd363e99a55325eff2b8acf316d61f0d5333314bb98ca21b98c068d3a6641573d4b0a36ba2be420e81a574791869cdef95b8ceba12e8393142b6c7a204b2d4de9da5a99798bdca63f7064dded28eccc3561afccc2ecb73103630bcfcd49ea67a8e6279bca92b0bf2a093f3532a6f6faa636363d7f9402156d709b26044197e863f92ad6e3bb816e955c2b747a2a1c71153533a6e62deecc48140687edadd2b7037356c7aa74abd5850fa2ae5a9410d554b25d0a52b5189ab234c636ad2fac0c96b60cd739beabe52d9d2f2c15af3295b02bbbccacb1df37deca0bcdf35d3ccabae18bb15c06525b357cbcb4533ccaf6c1c7ed8bd01fd6dd8396558afd5497a66a6f4cb75435f261a038f1cb4ce8af1a9988d3163756c1c0f5d83f7b3d74fac3b05afbb0bde5a3f92f999bd2549cc0d5dac0f8e285d333ab658189f9b2af6ad960667f142d5b2c8d4f303e5adc6030846b2b3b835dd858c7ed6e06d1cdc321b4bc3afcf23c936c72aea8d60e32629c156bd4be5c1c711262e8e3d318d60e3ed35d1bbd8ab901fd7758151832de8391d09d892c0fa87db2fda3cd02cda1d018a152f9bdd333e324e52b5cc555c328f1d7a2df2b9575540576397a8b70fe6044c9e307ddae914b20c14da746c36f74c9e33352f1d73152eba298943607c6814e6e0fa8003860c5aca0b675be3b195731427746398650a186cd469c30dddc6fa9cdd191562b54b0d6fcf6745008657077310d2cdd870d0d0dba4d4ed06d83880b67c997af64f1d33352731176865d0eed463dd834cb05a4ba0fb602d08c4d4171ad54b142f9b266f5e5b4ccce929058a250f4302690f634b3b949dbea52d8a565a96ef259b12a2c915a49a612389203063a) (by decide +kernel)
set_option maxRecDepth 15000 in
def v196:=seal70 0x1d39dadfad7a0a53dadeb40f7bf 0x30040000000000001001 [] (expandW 61 0xebca0332c5aa97cd9688d5f6f70fbc3c82d20a0f84952090848438845a06580b1897cd5cab59c3b0d15e037314b60c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v197:=seal70 0x3fffffffffffffffdeffffef7ff 0x30000000000000001001 [(v196,none),(v196,some r70p1)] (expandW 673 0x3adbfd6464b48d584d0aa03d5552d9f233d856ca0ffb35814b357ca519e3dc2b5de1551b312853c14f3a00da9e196b2a8c18febb0d18afb803d336d6d98b855b297c8d94f56780dd86e70d14d3c43903da41d3202ab29eb038ce778fee0718da12bac921ac1e357a93591e93f28fe393c650209fc696e02b0c46988206d9ca7a33d701e88d756618a5a62eb418f6d6e975ee8495a5d128f6888cb79572a53df2f2c068c47df30f5207de174847287b59006632a61fd76119ec650ef26e991b0d56cc50a04b1fd84091a747ce8d4263d65653dab6768b2e501b98b7be5019552f9b2f50928fbc3c2308848438845a06596601f9554d18d900d866562c87fe4f72a55aedac8516f9ad222bb8808750558147b56e8bb6118e628bc0c3252f947d8312babc4b679106ea3adaa5c71a31c83b7894c3ee3244b3a1c60a6e37530a29e19d6d654be4f7faa8bb050235cc5fdf22896cd18d7f7878fd8dc12c6ead8141690507c905b298c2750cd89ce55092896d73212f9aab597b08d4628ab518701825f7493104b30742d88d881860ccb71ea5f2b612316998ee98bd4edee2b4c9d889a537110adc1b4ee69d2cc0895474424986d2561dab5a3dbb2c50bb3d552ade6c813b08c0b1425698c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v198:=seal70 0x3fffffffffffffff9cffffce7ff 0x30000000000000400001 [] (expandW 845 0x753f32f095f39b72c7abb301477cc034f7d56eb25734f70f95d59f1ab0ec36d864c737aade552b71ea5cd7b0f9b2baee56c200636b48d15095eabe91457cdcb2e9eccb0356e7e83d81e4a16eb39a56a9e9cbb856f237cc575d6d309529d3689ae8333faab9594155be1a658e058bb4683ec726aa9c3d07119483426e1b380a0a7b9af25b2bb87c9cb4cfb5bd5464cdac8daa552d96bb654f615d1966b2abec19759804fdb07dcd1c6041ba4ccc1f7de3d5d4b9a58e399c5e418ddf218cb21465d2b321457f77719cac5f56468c74466a06bbf04c6a1acf28d4c66a0129a1f76dfdf2ae34cdc3adf6c1835510aa6e89cd6152f7eab7461eac881b196f9a7ae225f41acfed804f3580cdeb069ddba7a07676cae95bd552a7af255ddf281cab98adb8eac312419066e3760c2d1b9ed86b629012d8a9b5a64a409b2b4d4ed5530d27360a70748cd2a16acc3ef2bb325953cc52dbcecd719d3eb41aa0a9eaedc9735a85b336118091acbc61015e4f42aead77754f256b7dfabb0a58703512da862ccf9a2ef24267ed8434de6585c2b37befad934bae72c85f27a95777026b11a5dda8053db3e6e4ad5770c85fd86bf0c7ab03a5bb604ba756458c7d076ed044e300762abe52956af5c8f5615d3a6713f78e50455f2552b53db216dca988d6f7c8a25b34635fde1e3f63704b1bab604862e2313488db54308227512253b5488c22691632af9c0aace11a8da0a698c1ac4d72905736e3d9aaf95dc23056f5109ba302f180ccd5d4af5cd6a9577288d4519ad8c7241f7251eac0e1a832336ab5792dcbb84e598a7b832ea4add18e16a76f17b4b20cbd5d38d9aad87da16c69a74d15ba63d6b55e4ab05f3673709c34975162) (by decide +kernel)
set_option maxRecDepth 15000 in
def v199:=seal70 0x3ffffffffff7fef79cff7bce7ff 0x400030000000000000000003 [] (expandW 70 0x1d48d502f9a2f593384ee8d4aa893b60ee89413682473afa80c77532939352c9b34124c21168e09813738605f364cd17b09d462) (by decide +kernel)
set_option maxRecDepth 15000 in
def v200:=seal70 0x3f7bfffffff7fef71cff7bcc7ff 0x30000000400000000003 [] (expandW 60 0x3a91aa55f34768aacaea8d385288243b88d01d301d125846980bd53b9a438645abb79a26708d46296ec6c40784c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v201:=seal70 0x3f7bfffffff7fe731cff7bcc7ff 0x30000000000000004003 [] (expandW 223 0x1d4eed5477035d2eb882a8306505472b0d98bb2cc43bfb462d69bc7e9b8601b0d1fa7d52e324da18a1ccdef8cbc75923114c666a88f265e0b44eab16ce1198d5d5b463f6f436c9b80f8801a2d492c33a91bf45d8cc6a9ebda391da4ba0a68a977d850f3a17328f90b55e8b84ea317d6d0dd0cdab4c222d51c71e271134779bb0b26a615a1abe755a262e690d9c0b65e8b576a277933846b98a433798c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v202:=seal70 0x2f7bfffffff7fe731cff7bc07ff 0x30000001000000000003 [] (expandW 87 0x75c314b6307ae81537e6d551f266611926d0c50fc7e9f543a9442f9aaf45b2676386398bb54d0e56c26a615a3a93c45d56898b9a436405b2f45ab44edbce13235cc4337a8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v203:=seal70 0x2f7bfffffff7fc631cff7bc07ff 0x80030000000000000000003 [] (expandW 89 0x3a91aa0b955629db79a2319c2054ca9740d24a1b1f4faa1d4a215eb3570c5f276cedf76a9a1cad84d40d8168ea4f19755a262e690d9016cbd16a9d476c3e4c8d7315d4798c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v204:=seal70 0x2d6b7ffffff7fc631cff7bc07ff 0x30100000000000000003 [] (expandW 90 0xea268189760b86cf9a273c656988d40cea4a01757474bc2042d622689748b46ca50aaca33e4e6653c1731950e236c7168261eba56c218b54672285b34767b0a53bc995ae62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v205:=seal70 0x2d6b7fffdef7fc631cff7bc07ff 0x30040000000000000003 [] (expandW 99 0x3a8d26b91cab852c5a2f3b9526352e240ed4363209ba4f1e299071182e8a316cbd552ed87c991a995d10eba36226f472b75d561ba5cd15d3f550fa0ce45ab668bdb614be4632b5cc4da0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v206:=seal70 0x2f3bffffff3e8ef71cff7b8e7fd 0x830000000000000800001 [] (expandW 76 0x756508d0dc4b8735a85ba65d2a7a7480e3452c424892b2465376918313b5a1a63bb74c1c13a71b41d2334aa599adde70853965d3d93cc52bb6d9b78c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v207:=seal70 0x2f39ffffff3e8ee71cff738e7fd 0x830000000000010000001 [] (expandW 95 0x1d65176ec103a591b68bd8503b7b06466dd852b53bcccbb9568a56abcc4b5812e88cd58c6331a0313eab003d842036459a99e08d08cab0b3299d2b748752cd6a566aa96ec317c9d95764b7cc5253958c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v208:=seal70 0x3ffffffffffffef79cff7bce7fd 0x830000000000000000001 [(v206,none),(v206,some r70p4),(v207,none),(v207,some r70p4)] (expandW 1818 0xea6f14146a11a36f2f36e51924bc63001a75c9a0c6fe3e25ad5d10e3946d606bdfb60ad8c1d01cec2e90f60cb7abb0b4c51b5f94cab2cc37cc4f39252aed3a2a2897842826208125cb36306c2be6a64154d4562aee6853d6a40d53389e4da98a6ee8134a39562e8c5655d3a21aae1f3194d2ad1b5f574c8396311abbb0bc3ef0f2b428c586377e7907bc863059afab614bb6c097b47cfaa3171c68c695866e712663745c460bcafa22c09c6006a0ceb42501f0ba6a9b0d5f2d52852b962ae9e8d7316f730c7d1b54aa689cc35852840c6de84d32397553a285cdca970f93d5d196a35b09454ce6935ca72e2b9abb85a853d9b2a518091aca346b7a75bd38b1a18b6ad844d5d9aa155172ccbbe4f66154f6698c0bc65022ab5f2557529e851a44680bcf768b8185086895c799f199292c5cdcb351ae032abf30ce2d6064325a56057f1033f6b039f281d607aa4e96929b588747b4a95c567e8b94f68c4d0316b9a5d1526903c5e05f98e8797e4b8629d8f350d2ca7bf31483eb632fb0b13a0ce3e787d8dc62862526091301ca58eba52da24cd84b236c4d6d4a17567af61a3c5574a1f7a26ba74c973aadeaa6fae8cbee8146a542e1d9746f3d11abae5cf6c297b4df5b34722866131e5d3654848f214edf55c215dbef236d2798a4344b2830ab8b486ca4338484557730695c2152ccba745da57310c3426fd68d77f34dbe39a3f1cc4b1b29bb1a3b6a74a5ad604b9351019da6ab98aaa956abb51f92fb28eb229aa0858dac0175a4c235c879dedb1d606d4485d3a072b61365753a3044e5614be57628db6cc5bd8d05b1c6a2e5dd55748a669599aae85c2976598b2b584b19944b74c5ea5cc7aa1c4ca44d22cd7558fe8c88d4b170226b6c0b1524d4559560c52eb6fc7a6931a9409635b129b50fa3f30662a344c9dc697a5ecd8d6979f7249848b04b59a28132b33b7db0351b330699529d0b50aaa646c8b01845f9a08a377c3422f1feb2556922d3c09ff681ab7141b4a1f41dcc614a9ad5373f5c5668d1a4ab42d9657d441e177e61762b62d5184d95860304373b65c785d58192ec900d4e0b46b201831d14c51b95fee32a50d57316d2d9a865370ca128d577579adf9e036770a7d5d19f5cb9c4096048321d2842baf58b407126d2318b220f4c86b54b7e1a546289417b26ccd3f282f92f0dfac18ed9d00d812e2815e8d7e5eda8369255744e1b851ca2ab3141f6e8c5ee51f5812d623681af7541b59b834ea3342f9bb09d30c7ab31076d2ef526a75ac4be4a14ac0ef71207d9d60cde501ae1bea61a5661a47abaf31116ba336499d1a72dd829c16ca67045b9d69067335ad52b350550e1a7af3111aae8ccec25d3249378c23519abaae727b51ae1e664b634f17c3f0fd62e6627cce67332518398ac0250529469682d6ae6954b1662b3c6bbb08660666a20f5586b53aae54b331a526cf7ff49ecb5dc24f13cec9ff1eba151d51cd6a8cc6a1b74299171eaee12b95285349a9a52268ccbe626ad013d41698f74f697bed076b0339c660d383d0b849be4b462bafcc6d07a19c19ce5bd1e81b6e50b95b08bafa8206ce1e855d2ad6ae1881b145e9e2a8b8eb612e029e631609b465f77626983e9fab23409e670560371c0836819d6041a039df6e20aaa811a17cf328f5766713f6419ae47336e98ae580fc1bf2cc6a366d03c5bc0c74cdaad668a552dd97fdf4ce21eeaa6c552c16ba12d76094c0f16a788508a184e55834d6234067413db038a21d41d3c6759ad52958b765c272eecc53d8103d610632744cae2b675f693390ea2e99ad54b142f92b94f73765b09c349740ece2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v209:=seal70 0x3fbdef7ffc3ffef79cff7bce7fd 0x80040030000000000000000001 [] (expandW 80 0x3ae6c1188ef30f3a244a960c06d84b3ec317bd831c4ce6eb267f42f976f8f6671412656c25c0016d8c590f5aba18e087af530e1f866cdce660be4f73709c34bf5e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v210:=seal70 0x3ebdaf7ffc3ffef79cff7bce7fd 0x80000030000000000040000001 [] (expandW 435 0xeaca0f92ad48d9657300f8091a3d02ddd8c374328749fcfd74d627eb98ae4aee6a18cdb8154dd194bb8c9b92e6e92054b762e8dba63286a7205b15629de64dd566dd31cc5d587525945198b18664ac82c76cd059555f3970c5723199844b2d2d94696553ae9bcca299c236572045736d184dc9fca272ba605ae4218766d5f3cffa8c5bb5684bca18b21b7b318d957ce744d6623ac190de6f512beb886691b8e65c883da06aee3274d38161b216fbfaab81e672859a74aec337f95c4a1a8a818588d11b196811fa41759e4cc8b0a9ae72b315772823db425c6cda078bdec18e3b0aae1cd0b7916a9d9b7611a6cab316c0cd6e50b591b40d8e02d237620b7643632ac5f264ec23118b9d7ef5195d09647ee8c748a643aab8e9a5970b9c6fa1f684bed50d3152bcaaea268824a05016a2c74ba2999b2b9abe73709d21bf5e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v211:=seal70 0x3ebdaf7ffc3ff6f79cfb7bce7fd 0x80000030000000000000004001 [] (expandW 133 0x1d58419a838f6ac5f267f708d2068bb0a5c0cb01b1b5705340dd7e827622f90a66a9ce72fee1b8f6c8cf3175afb2978b6ac7403b26bc024596e8a705ab85cfed9f26463dd841f5d0960734f58c7d5e1a61f7a13db5234073ae426aac3a7d067596eb2e628532755f38463dfd798a433798c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v212:=seal70 0x3ebdaf7ff83ff6f694fb7b4a7fd 0x80000030000000000000000011 [] (expandW 711 0x1d4e3f41c5efb18db8b56d8c7252fa540244d52d5c31443f0406ec23adea62fdca16c0b421c72872a3a1f58c6aab5046ae0fc66cc746c118b1f0a89b201984d71ad5cb61f9cd478f6a34d41b65fa42d86527cf185b3e461f7185063211b40d5b682e9737436f92e18a7790b64691936fa4add1a76f2b2b869913489b1b56954556b152c6aa9ff4b2b97989889a319beefd90fe0be6c99aefc06baaa23a077444716a36887b67049098b88c226c8fbf45c2947bf19b32b98b2e95c6463ec2778552d3e023b0774a388981387126db885bc633b4b2e8c50dca1fb0a5ef618c34b7b687456d56071bb085b60d8d59333e46b9a31576745d63b4a58657425ed6db4a9e02d2e856e90262281b1a308d1a5968c5ad9f4685f2e6c99aa348faa5ad3689d13cb41019c2789681f47dfacf395a8fe72b310362715c8cad6aa58b84ef3d51aeaf58b29618d4f45c143a0339364d271a99c4b17f1c795662fac2b37cc6da0d3acc368c1681cd35c0966e38a65ad53bcc88c4f5f9856c2974bda0c321b18cc0e61ef407334cf5a0387d063496ce119ad50a462bac656f80b4926a469586d5709a07d3d70f2b2a299c274aaf9231259455604ba66848b48da46c65d84dbb1d303e9a70140e3896cb54650c462e207f7a85a8c64e89538ba20f53dc69a4cccae52c53365ad5c2705f234bf7e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v213:=seal70 0x3e3dac1ff83986f614f37b0a7ad 0x80000070000000000010000001 [] (expandW 68 0x75f304bc5b1d2c7b1eda6de4074d256b15c99ab96696138adcb0baea6674d593db1a8aae7e94ce92b5cae668b57095332b8ef3b098dd958c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v214:=seal70 0x3ebdaf7ff83ff6f694fb7b4a7ed 0x80000070000000000000000001 [(v213,none),(v213,some r70p4)] (expandW 677 0x3aca0af4e8c4d8bc993ba322d9e4760c626784931fb04b27d74abc84a202e5dd591a17cfb955aa58b35691ae6c991f7c4b6363c59cc6c7421161163c28a95ad59eaa1ac9b7de42c18b2a69c8656b75ea5853d890a6fdb01a12825535aa669ca846282f9f98a987fca9914ee126b63d412c1b039e9325cb15cb291b7277ef989773ec67d5c6b12d413dc8a94b5555a8d23364a968dc5ccc74db4734b4258b96672d6ac862b64ce13ae82282045a9a6a62264c1984aa9245a16097b7cc4b3afab828105ad558b348ae572d4e4b66613d414187eb90ca660b62e518972b92b57c8d550ec5e7699e1f63705b0a5fd604b7c6a230c60d865f042a74ec3c7b2b54c0f490549daa05a95b15993755dd3a012af6c18b354b30c572e1732ab17c9999c52198d4090f54154f01673606619a8cb3258b735aac8d584e0346b16c6c5ea454b55ae598a8d2c371c0459419ad9989437425b1063e2173f681d65b8548196c97a9d7d610c52b05a0d9d5b286935ab4ca2557463e858e6c18d61a740dab122423b0726284d95d4e900268c6a2b99acd5386a65690639f30c43f5ed230d06a44f6a1ea0c4e438cdc19eab2d01a4ae6632d70c8e2a58198468120ccb2e7d614b25d742588227ed05ee1c81a9c698612c85225014a02db4d55840a986cc348aacc522ee8c56ee8ba4f581b687450182041ca1c6d124a007846c8ca962b5ab84e2b462830adb193d813de88c23162d34c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v215:=seal70 0x3e3c2c1bf83f86f214fb790a7ed 0x800000b0000000000010000001 [] (expandW 64 0x751728d4b8972d58b87f7cb93371d22b36c46b4e1e07cf683e99a679ee95a412c0c64c9257395ad59bf62e12a66ef323a08a494db58c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v216:=seal70 0x3ebdaf7bf83ff6f694fb7b4a7ed 0x800000b0000000000000000001 [(v215,none),(v215,some r70p4)] (expandW 735 0xebd555fa566611a6387914ee268dce9cb98be2e2168e4ba1c81e2544fac537e843ee0aa46f82f9822209211348215c4a9b1231336b1680e1a0a90aa19cd6aac99fd070d25b1b1e2d8e8422c78f22a56b5663365584f6165069c86560e9605ba9ec48537ed80d0e621b2f70342f9058a92825c36df72f307b5dca4b14ae5c2739b23199aed8448b745cd34c66c5ca90b8d73292c5b26437e9a8d1c3b4b8ab6da449226b18caad62a5c270d2b264a9cc5c1b01f23d4cca47f18364580f5ce02158f0ae1b9ba135ce39b266c0a982a548e3aef9fbd5374bc5f4ec74dd1a32da505a4b172999acfeb5aa18f8add04467cd317d591a31ac14df7954ce2b7484dc6ab407f659b3df19b3fb8e55c71505886612aa4916c328c9ac8ddd505945327668ded1bce3d32f7a143226332aad4af9192e1b3fa048d5cc5e042233574ccac80661b838fe6b54acc34b09d701a35736d19ada58120ccb17845d63283a5901ba12fb591e631795b028d2cd2cc1aa44e0db45ec995d1a634b4b26247b60712e0ab20afd1a45766256c2c294b439b08b1b60dab1d092a62d26cac3481c009a31a7316ccd57f4e1b594e7cc7ef1a22ffac69fb40ac6a0d4ac09bd009c8719b834a065a074e529999ae1df0dc25620ad409c933a34d879150a60e94380aae8ce654b16e6b5709dfab314f666250dd096c418f885ce46da1d7330ad974a40cb6e6ae93650eb8caab038629582d06c19cd999ad51a5fa556627d027bd13a22962f34c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v217:=seal70 0x37bdef67fff9cef79cf77bce7bd 0x400070000000000000000001 [] (expandW 122 0x1d6194f266946bab7b80d9dc69dd75d53199739c655933da3408882a44e4eda2f6d3b94b34edd58d2839a0fb748e5cdd1ae6c990be4f6e62d15540f17b6d7410a36a25016596607b575048d32995b088b82f9b264f5cd17b09c46e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v218:=seal70 0x3739ef67fff9cef79cf77bce7bd 0x70000000000000040001 [] (expandW 66 0xeab413a64941a9a598bd418a93157297ce1a245a9991cc41969fdc4364da0ff66b029805a2958135c932a66a97c992ae68e15a446e62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v219:=seal70 0x17384e07ff118ef318f7798c7bd 0x70000800000001000001 [] (expandW 67 0x75ba3c831a9dca9cdc95b74655970417bd456208a6924408c8e10481280468089204e9c6d8748b335c15ad53d2a349e3ae62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v220:=seal70 0x17384e07ff118ed318f7698c7bd 0x70000800000020000001 [] (expandW 94 0x1d642a585c7374c424364bd746257e79db2e74c183a770748d2971b5d0967a18b198319d61579694e8eba680761d506badbb3644db0fadbabb98c1ac853d73355bbc991a4f1d338a25b5d978c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v221:=seal70 0x3739ef67fff98ef71cf77b8e7bd 0x70000800000000000001 [(v219,none),(v219,some r70p4),(v220,none),(v220,some r70p4)] (expandW 403 0x3ab028dd535ab7a4aea1e5ae0e964dee82ea0f5b431974866b5709d8855932fdfae7abc964ba48354668d06559339bf6c28ba94ab8b015712eba1ccbbc85aad4cd90d1b45e798988a8731b84caaeb217c992f28e3f3d45e6264a096c25b6b6ab6c151ba20a18220be669c6a3d1959530a4d4eb5897c922c44c5ee422d606cd9e816c6d4eb935c17cb5aa20515c275cc4d5b24d69292128a493197426b9c3ea841f5c34b09c068d311346756d6048332d5e431eac0e9667cd317d591a31b506d920ce35aa56fdf19b2e43bf1f54a588c064b84b42be38d0cfed03ac413a5306de9816a6875b03067366632d6a85f2549cab98bfb942d614bed0befa60dbf584431382749b11b38e6c99982f93d1a8c4fd833db911e88d574998ad4ea9319b2d6add45e2a17ce138f46902c44e88b12e62f74c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v222:=seal70 0x3739ce67fff00ad718f56b8c7bd 0x100000070010000000000000001 [] (expandW 74 0x3af98db5ba52cf676081b1d506d65c14f5ad52b152e5c271cc44b2592e965795eda7599e6792e762e22cd30610010e80e5b92b5ab142f93d2b84e022d897317b8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v223:=seal70 0x2739ef67fff80ef71cf77b8e7bd 0x70000000000000800001 [] (expandW 473 0x759866a2260a94f5cd9324709d29aaaaa1cab0928f74c686e2de65537f580d735834c1b09dfec3a6b74a9ccc64ec214f6cb522965f3179c650c2123f73442ccd4ae13244f7c8855210dbfd7574d1c84ed035ef6edebcc6910fd70c55d0c42b98c953d23e5e62d8b50bd0ce99d0d421b9a3a64b90e61d01875e1b4c1c45d46cb998abcd4299052a99c5d518e84d19759dc223b4a5f55a1db1a3ec67c81c3686368e2cc25d29bfb08e5ce6cd1782e138c91f27b7316de5e63369a2476d398c96d36d652d8f6da586f2959a44dead9406e2b85cd13db2452b50b309885c833f84f4ccb3476d4e94b2a53a62eaed475d933211886333ec0b74831ab8abd44e72d70d94a14bca62f5d1955cc118d18d37ada2c1cce4bae95a0ca6cbba68ce19c3e4ad1b294f48b50a7314aa7466f7d2dd337068c61715a2f61b2d529c14f48dcc5fb2694bd9ad6b18eab0d3ceb5a987c393374c568f9b2d70a57829c7a464b22c52dae0b0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v224:=seal70 0x2739ef67fff80ce71cf6738c7bd 0x70000000400000000005 [] (expandW 82 0x1d6814227b1475f9e0c0c06e2f3eb33c65d7464eedc9d226f5175380a610925603a20ad301e2263127123863998ad58a668e1f2446dae6296d4ba22547a4c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v225:=seal70 0x2739ef67fff80c631cf6738c7bd 0x70000000000000004005 [] (expandW 101 0x7523404503593217cd1788e13b69a8d5cc683b736c99490f88ef6d2e639b34708532f553bcc5d61a336ad711e3520ed0ef3a6935036831d49e3d75c6aba338e6cbc16ad138cc5c3e488db3cc4337a8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v226:=seal70 0x2739ef67fff80c631cf673807bd 0x80070000000000000000005 [] (expandW 73 0x1d44d52c8578e8a7d579a38760346ba85d03423d118ecd6072b613503682b49e22ebdb085d13463566a8572f1d862d1f231923b3cc574a547b8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v227:=seal70 0x25296f67fff80c631cf673807bd 0x70000000000000000205 [] (expandW 147 0x1d685aa35be52db628924b4846489794a741462eb418cf78d149924c9bd2196b4d5c95abe62859888c76d299c4c7b74c75ad319e2ec8cd8d8d8e77a631523a0e8a7654729c25c85ab9a2149a2b9ee76b7669d9eab762426923a63d390b45ad52b14ec266623e46da48452dbcbd0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v228:=seal70 0x37bdef7ffffffef79cff7bce7fd 0x70000000000000000001 [(v217,none),(v217,some r70p1),(v218,none),(v218,some r70p4),(v221,none),(v221,some r70p1),(v217,some r70p0),(v217,some r70p15),(v222,none),(v222,some r70p1),(v223,none),(v223,some r70p1),(v223,some r70p4),(v223,some r70p24),(v224,none),(v224,some r70p1),(v225,none),(v225,some r70p1),(v226,none),(v226,some r70p1),(v193,some r70p24),(v227,none),(v227,some r70p1)] (expandW 870 0xeb341f612484601e1a158a15c913b6025ff8e62ed970f037f484ffdea1ada29e90a556c64aaa568b9b3142b53273c311da5f317546433d291196f7749bbc328ece941432da0cb2ed20a346904d47280c3d87e73e9ae0e09f6024ac54e68effa29c1762312d32dd516955032e9cd22d1a49a3051bb9784e1871cdf5f297194853832d6309acd9d2ababc2ac99edfb29edd45ec277cc4901bb5d2af7650d712db2d82ba2f7cc561fa20bd4531890a6de099e3953a44d25dd59e5c21e59d85ea3f31328146b54ab7b8c7228091a888d6e296466d6c25ca0b535553136c15112e4364653d6b549be36e3088ada2e87bad7e0eba12e12d23ca6386b572d635793db264ab9b98bfb94babea4d5c63553aebabf7c05e39e2ceb9410363b12abac2cc3605bcbbc9eb5ca16ca5734df35ef0dea096e1d2d2b0c5d6819f33d77c75816ccee2efcd72a5ab14c95f3470ef9535d1916cc2982132bd522363da76281cce9bd26d4e0d077ac2cf635314b4e9ab82d53dcb17cb9330df493d8da0c163d5d874bad099cab0a01d908a8b764ae9d72eab172d96a5528578e398b61ae8c63e636d8eb0325a56057f1033fa09db20269c8188fadac236a27a07aca4b142e53dc27518aab331b483a2088876acf16cdc1a31f10adf2846f75875ba7b48a3d460ae6b452f9cb87d955419a6cc6cd6b40d8deb029f4d640706603356890f933ba9469d38b094306aeaaf450a7653da3116831614bdb6a4adac47a7ef9219c4bf7814b266846984787d8dcdee5c23369437c01fb40eb104e96a7529432d2b0c9490fae556b64cbd44ab998695f551338e89b34c7758737eea19612d0e8d605b058d581ccc4ea3473cd7555844110962b719d4cd4ad57364cd17a4311b989f592734961094f649176b01e88848c23162d74c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v229:=seal70 0x3ffffffffffffffffffffffffff 0x30000000000000000001 [(v197,none),(v197,some r70p16),(v197,some r70p4),(v197,some r70p0),(v198,none),(v198,some r70p1),(v198,some r70p4),(v198,some r70p24),(v199,none),(v199,some r70p1),(v200,none),(v200,some r70p1),(v201,none),(v201,some r70p1),(v202,none),(v202,some r70p1),(v203,none),(v203,some r70p1),(v204,none),(v204,some r70p1),(v205,none),(v205,some r70p1),(v208,none),(v208,some r70p1),(v208,some r70p16),(v208,some r70p20),(v209,none),(v209,some r70p16),(v210,none),(v210,some r70p4),(v211,none),(v211,some r70p16),(v211,some r70p4),(v211,some r70p0),(v212,none),(v214,none),(v216,none),(v228,none)] (expandW 2079 0x3aeec89b5d95373b226d4c981abb37fdfb178d599e1ccd4fda7555540dea27681ab7bd87162f52e9c2ae4a7191a6b24c365da4e9c2b84eecf1f49ec3f66ce8fec18fdcb9c76a957ddf6148d01276b4515584e33666edf80889d3a36c95ba1a52a16e42c2a95eac39aae52a606a737315d177dc5137282dc5b1876accc2366dd14e98cf42018a7848dad62f7b00ea9764e685b1105486321d1a94688631ec0f30e96686aae9ba11d2fabaeaf091ae98cbb05a5015312d968626b31716ea9913668d27384e6e89f4dd13b9aa3f44c6d345d6ac999071b9aeaabb788dbb2e6bb2857ffe4a458444864b88a80f1721501b19f61b7ef6153f4c0b630d3a1258a4ffb2a055b316b64e092f55932cdf754689db425b6831e50ba455bc0712cd0aaa58910b0cc9c7c211b462e700ce6acdba61a5cf2256ec4164411744b4b1b36c62c1b8d9a8634ec2f77ec0e7e0f7eba6cd231437d7ef40432df551f0a1b3b10762592eba31c54e97b93eba337195ca58b7199ace1386966febcc4758ec8f7b64536d95d5b2da4c92b2d956e6c97b1320efd86b9b2666fd8525258a55ad5f68ad2c533672b999ad52a34bd95b5f4535f65b92c5fdc27393db266f094c68eb38eb9dbee36887b916e4a41505f2e4f709dfab096b64d2051f5453296cb50b95cfe9d20efd4bc5b19d31cade957075515e26a6b942b93a41d54d6c974d73896cd58be6344c8d52da7a5b4ecea661b14458dd845ce56b4d595ce11bf6610d68577abef8c87b632ced364edd194b7c0a554be6cc11a0771a18a9bc4faa44718e538efa8ef77d1856650e3c632d4628e99c55c6369c70fc96c8306094474e203fd10faf993344a3643f5944aafecee5f6b70fb1b9060b0974589050970f9ab142d97b63961808a66350762f61e83b887b354341fe66acfe9450ca6a78ebd953a88a176349a87ca8e1968c6ae3d17eed7a5759190d774bebc325ae6e2b267f36a9a635cd06f7649520c0982d25d86c8dfbcd5b31bf1f71aa7e2f306df16f40fb067050e80e0a0549550a6a668c455c58dbb2ab3b005c9e34f9ed44740ce6d1d22adc616a9386ab2beb0b1d0ce84b8375681eee3d802c42a8e6d93701f4fa10d45cd1a66c0a5af83740bbea530a622ab8b16a8265b0d4bb796a6708d7314446b715bab67b354b74a62a4c24619ba87a91ed92c13a3b619650c4b15bd9d26ed0ca3b832abb4ba66625d35606729082f17ee29111ed836478550955142e15988fb066f6d702e4a85be688d369b39fb68332bdb2ad6e94b86c096243b40d481974355e1d062547d54f2b2ab58b4c60ebd185ab06b7f6a3d58332fdca82837d75bd147aba12f4e520090eebb0b560685347d49e54962f933470d1886b0b02e5318d5982ac1933e7fd958a199585e109cffaf6cc0819da679a15455c30742f218b16a19d458a592c964bbae27fd4a20da2e78de0867160295bfb064ba23b4b9b42180cab2650c43df6dbf5bfa074bcec3b6efaf695b2a98db17901dd2963bfb425b4faa2769a3b486e1ad54b160c5ad8bcbb9fab489a4975afc1d7425e455ba415434268cc655b2d62853297cd18bfb935c88aad68bc17cd9325acb7bcc081b0326a22c99a2f258ad6af4c698da166aa57a05b5998da50d8192cb7b687616ae90c4ec346d436455b345abc862fac18fa31c0e543a5553bc1b8f8487573a86109876ea15ba4090657559c4aa297cb53b099b989fb5a5040cb69a594690596c5fb91a2ec344d8ca49bdea07a8d09f5535c1c103ee826a4680f9c8a16abd676388c4b4a53df522ec8d501df6cb613bafa8aa2c7a8391ea644a5d446a02ccf11c8ebb54c461282ecb19bf894251aad6312c50be56db09d462aae8cba0148ab5269f259b12a2c959a4b74247124060c751744d0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v230:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x3 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v231:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x7 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v232:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x1003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v233:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x1005 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v234:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x2000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v235:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x2000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v236:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x2000000005 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v237:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x2000001001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v238:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v239:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000005 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v240:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x6000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v241:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x80000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v242:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x80000001001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v243:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x82000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v244:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x84000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v245:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000000000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v246:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000000000001001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v247:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000002000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v248:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000004000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v249:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x200000000000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v250:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x200000000000000005 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v251:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x200000002000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v252:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x200000080000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v253:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x300000000000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v254:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000000000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v255:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000002000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v256:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x8000000000000000003 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v257:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x8000000002000000001 [] (expandW 1 0x750) (by decide +kernel)
set_option maxRecDepth 15000 in
def v258:=seal71 0xfbff77be7ffcfbffe7febdfdad6dff87ff061 0x4400000000000400001 [] (expandW 130 0x1d67cbef9c6c4b88c412298d9675256f9c527742858fcf2e9f885c4c8c0a5a5fb9c4240548a8233b5488c20152c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v259:=seal71 0xebfd77bc7ffcebffe7f0bdf9ad69ff87ff061 0x800000004000000000000400001 [] (expandW 55 0xebc6518cca92b2841b5f12e9f3a71e143d3378581374f201dc1e92acbaaed436d6bcb54ab09ddc32a313d60c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v260:=seal71 0xebfd77bc6f78ebffe7c0bdf98d69ff87f8061 0x4000400000000400001 [] (expandW 119 0x3ad167021fcb3803b41b6c2b3fd996672083d31c72139aed3e742d820130338b97a49bc6096d636b16a8f080774ea871579e57691b04c83084983701db324bc99a3844afd2817e9441f29b52c115d3550b547232a81cfd5ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v261:=seal71 0xebfd77bc6f78ebffe7c0b5b98d69ff87f8061 0x2000000000004000000000000400001 [] (expandW 117 0xeb459c147996672083d31c72139aef9670076836d8566a69f3a16c1009819c5cbd24de304b6ceb1688f080774ea871578e57691b04c83084983701db324bc99a3844af9298e2abe298da9608ae9aa85aa3919540e7e92c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v262:=seal71 0xeb5d631c6f78ebffe7c0a5398d69ff87e0061 0x200000004000000000000400001 [] (expandW 64 0x1d44c53e747ee67a2fbb4e534653206cd9a63b04d22649caedc3c30b0e8a6a97c99a3864b6eacc440030620c12f53a10dcd82c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v263:=seal71 0xeb5d631c6b58ebffe7c0a5398d69ff87e0061 0x4000000000000400021 [] (expandW 105 0x1d68b3810ece00ed06db0d1fef194101d39491aed3e742d820130338b97a49bcad6d9d62d61e100ee9d50e2ae5caed23609906109306e03b66497933470895c252e5289cf52c11b030b547222a9a229ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v264:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000000000400001 [(v258,none),(v258,some r71p0),(v259,none),(v259,some r71p1),(v260,none),(v260,some r71p1),(v261,none),(v261,some r71p1),(v262,none),(v262,some r71p1),(v263,none),(v263,some r71p1)] (expandW 1669 0xeb349a1a5d53ea21fa97f7f64a477c97cbeeece144688e08d77490076636cdb8fc9b2967d2a1489542649550260b805aa38dad15409a1540d33444f9961dd88aba72dcb7542bfca5409c1945cc35f87d8d242386da4e530c51778e14382b3528a96fb75f44e1a310320db869ca62ac70c6a7ee1604dcf60da3d826c12ae0dc0761c09995e70cb95bab311cc7c26252cb0be8faef994a3e1ad38f8683d5f5543ec999f23ee389e4d318661ea60aa36f87476c78b1e822041f27aa33864fa21356d718c6a0ffb76986936fdbf64a7cd947c9913865ba217e8a453b52f1f92aae24fa42717eb1c57bed1a1fc670a4d0a25502c9acd922a2fc17cfc7309e5ecec2468319f9e653cbd9c9c32d68b29658a8ca526d2b5b7d692c032d8bf3ef94a2d44b7e961ea6663760ca362c694b3d42f5354be4cd15b0ca8c51594b12350e62753d1286b707a5127f5b9e3c38611c4a270997de657d6ca5c9b7f1ca98dfca8878582575255d3419fd6278f0b5e44b5c3bab654f5b24c3d2503e846da9c9d450fedc98fe35d9c9e6b2eba1236957978e36a0fe51f6ff02c56c3356258ac759b5c9aa191327d0efdd554c7ed5526f86183d294838366f528d4386cd95b34944bee1323d502e5ca35132d0a341604bd8aa4de9b3a1af75554bea51a865ddd55336b384362f22775ae1961890fc3cbfb5f1e5c9635f8b2c16e2345c421db3d0d8fe0763f4b8277f6802001b5acd1c14fdf383c9ab8cedc87de56fe6349dcef3e3fe59a7f1c6b3ebe6911f35eea647fb7e28b55d529520d02bacd2126ec923af94935cca7d6bcc360e8478605d86b74cac007a36d309569a559bcca4b470897d6b86279b5497204d133bb8472954f9d14785843601dd0a6143d136871573e57691e1e79134709962a501aef3a8e116271620c102ad414a27cfa690bf5222fddac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v265:=seal71 0xfffffffeffffe3dee73dffffc061def39e079 0x20000000100000020000000001 [] (expandW 65 0xeaf403ce8c39680310da0a6831d9837dd82ec70f4620842f440b26a8ded20a72b9330c8d3ea55acf10c40132eac17ddab44a02c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v266:=seal71 0xfffffffaffffc3dee73dffffc001def39e071 0x20000000100000000008000001 [] (expandW 132 0x3ad19f3a30e0f3a40f0b04ae0ca9da0348742ed9f4c087a2e8557d102c9a23ed1f8a1001152f4e8cc6091e53378b3b68de1a87110883658208818bcdaa20b00e92093493a8b99067d592f1eb38626f21bd500d2259d54888e4d5fa2e211900e55dac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v267:=seal71 0xdffbfffaffff03dee73dffffc001ce739c071 0x20002000100000000000000001 [] (expandW 123 0x3ad19f3a30e0f3a40f0654ed01a43a176cfa6043d1742abe88164d11f68cc508008a97a74663044d3378aee1bc350e221106cb041103179b5441601d241269941cc927d4ab71eb3862a5f55754034d8dc6c726afd17108c8072a92c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v268:=seal71 0xdffbfffaffff039ce73dfffe4001ce739c071 0x1000000020000000100000000000000001 [] (expandW 119 0x1d68cf9d30f079d207832a7680d21d0bb6653021e8ba155f440b2688fb45628400454bd3a3318226b78aea1bc350e221106d0608818cced510580749049a65073249f564bc7ace18a801d500d36d71b1c98bf31211900e559ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v269:=seal71 0xd7badefaffff0318c739fffe00018c639c071 0x100000000020000000100000000000000001 [] (expandW 144 0x1d693386bf16ea25f6d52c17ba3ef19a420d103a425c73d21402d89242315bb3a31a490614938d1cc0e7fdc7d408dca4729eb3c372887a6de0f3a3cc00e963d181768b026e12a907846d67086ec7062e3d5d2bfba4c049665c436ba20593487caad0934ca30e164be5f5ee6ee1ab65662) (by decide +kernel)
set_option maxRecDepth 15000 in
def v270:=seal71 0xd6badefaffff0318c739fffe00018c639c071 0x4000020000000100000000000000001 [] (expandW 64 0x3abd00f3a3cc80f212989c3f6d1610df0e0c42f440b26b0de0059b26021e8d0bceea55b8fb844d95988026824560beed5a252cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v271:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x20000000100000000000000001 [(v265,none),(v265,some r71p1),(v266,none),(v266,some r71p1),(v267,none),(v267,some r71p1),(v268,none),(v268,some r71p1),(v269,none),(v270,none),(v270,some r71p1)] (expandW 1798 0x751a553ca413f52b9a9129e6ccb877cb50674499d02cf9f615b4672e1609ba53ec32d49cb85ea47be8776294938a161d7c88cbf7959f776ad9e3d22341bb532119074f29f5ef75085b391c91ab07c56ef2ad6abd7392cbc355a14767278c6ca8ecaac9c9e326ce48dc3670c46dc352fd29c297ec5a2efc95f4baaabc15191b7bd1957ce8cf1b1a33cb792975426a9755d3e4d2b22addc2247caac87d54a547bd9957cd1604dd69e3a20c408783996cab75f79644e1a3124fc65185a344cb0d4586d4a1181c3def52ce723ea592f97ddde6113462e6c3df7c84741f32d48faef91174e9c0bc3770a92297cda941f4d417be5bcd5dded1b13c02c948362c945caed51548285df2c96cbee1329a9ae9fa763253e6c5bcbdcb385a165e483b896b7c935484af55dd8d1a5db36cdd000d9baf72ae6aa16d49b26af2f3ed9c33cbd4d4374ba5e97735ea79c3e847ee0b0f8335eca4af61abec340e823878f4a2049665c43782487f707311847375e4b547bf4f63352f15cf2f61b240bff02ce87383ce8c3810f406d161ebea29e8c7a20593486f34fbe5eb3cc38621efe2cb0d307197b3d0c2fd6d8ab67d8bdf97055b3f046c3cc9f5110efb112c5992eda4b37fc96fde00a34e700b77f881557846ade52815f9a04acbe81aa1fc76b19d1c9fdaf089fb6b0c71032f6ad24129916230811fb6a92a54475290f44e421204193473826801712aa97fc040902089026970e727375f44f22f7fc0ca00415c426e364593e0a269641bb119daceec2564923221557fe0a5c9c116b6fceb0bb082eff0430272591430cb201c46209083b128b9f0707f97844f80065f410658d2656b1bbb321af3e6d5384253d90c658987ea063f90ba7e2865281407fcff4a0a3bfc33239e146ed1476573a2334b3a6ba3744790cf7f9eb7f9a2be6441184898a361295dac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v272:=seal71 0xfffffffefffff3dee73cfffff061def39e07d 0x22000000000000000000000005 [] (expandW 131 0x1d67e86bcf9b6dc624830a48b2cc62d987edabba2a39a290f44e44b3ca8291f93400922a38be0204811268a54d9646eebe89e3797c0ca05bab885dc6c88c240501e2118895b1183ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v273:=seal71 0xfffffffaffffc3dee738ffffc061def39e07d 0x20000000000000020000000005 [] (expandW 134 0x75a33e7461c1e7481e16095c1953b40690e85db3e9810f45d0aafa20593447da431420022a5e9d198c123ca66ddc676acde1a87110883658208818bcdaa20b00ea1269274465cc833ea55b8f59c3137d0dea806912ceaa4447272fd17113a7c0e543ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v274:=seal71 0xdffbfffaffff03dee738ffffc001def39e07d 0x1000000020000000000000000000000005 [] (expandW 126 0x3ad19f3a61e0f3a40f0654ed01a43a176cca6043d1742abe88164d11f68e4508008a97a74663044d3378b0a2bea1c44220d960822062f36a882c03a849a49d11973249f52adc7ace18a801d500d36ceaa4447272fd17113a7c0e555ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v275:=seal71 0xd7fafffaffff03dee738ffffc001def39e07d 0x20002000000000000000000005 [] (expandW 124 0xeb459c187079d207832a7680d21d0bb67d3021e8ba155f440b2688fb46e28400454bd3a331822699bc58505f50e221106cb041103179b5441601d424d24e88cb9924fa956e3d670c5400ea8069f05322239397e8b889d3e072a92c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v276:=seal71 0xd7fadefaffff039cc738fffe0001dee39c07d 0x20000000000000000008000005 [] (expandW 114 0x75a2ce0c383ce903f1a7680d21d0b967d3021e8ba155f440b2688fb40820022a5e9d9318226b78b3b70de1a87110890b6884ecdaa20b00ea1269911873249f52adc7ace18a801d500d36d71b1c98bf31211900e559ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v277:=seal71 0xd6badefaffff0318c738fffe00018c639c07d 0x4000020000000000000000000000005 [] (expandW 65 0x3abd00f3a3cc80f212989c3f6d1610df0e0c42f440b26b0de0059b26021e8d0bceea55b8fb844d95988026824562beed14dea66cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v278:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x20000000000000000000000005 [(v272,none),(v272,some r71p2),(v273,none),(v273,some r71p1),(v274,none),(v274,some r71p1),(v275,none),(v275,some r71p1),(v276,none),(v276,some r71p1),(v277,none),(v277,some r71p1)] (expandW 1696 0x1d5ce0d26265803d48ad0c09ee64d67c8a85826becc9c9fa2a17c136597132d0920981284d3cd51731934aa71a413de351c3faf1856956bc7c6a6f1fd3b353cfd1566f1ddf9246b9db4a68fbe717b0664e97833d9e4cf87823852f0705be0b5fa6a524ba8f4824516c492118add9d13d2227ae2873039ade2ba870d1fbec336beae2cc50315b7b5953cff1aac7a302ed94aa5b7a907846d67086ec7062e3d84fabfba4d50f8da313c7caad0934ae5284fa7e261b86cacc573e434cc88dab678f488d06ed4c84641d96cadd52aa10b663546db2bfaaaa3572786ab428ec6a8d592bee3550d50af0d9c311b72976f52cd7685fa52c49fa5f2b1604f9b687aa4afa270b0550a148dbde14abe70a78d8c29e5a51e8daa3d574f48d4cf3ba2709c55334faa1ca8f7952af9a2c09b8f3c74418810f07373ceebebdc1365d9493f1942d5097d6871a2c36a508c0e39494b3ab2964be5f7778270d1898d001e6cb33f7c00812493b7227856bb235ebd23567bd2278658246f1c3235672716f2970c81f8d8e469163162d26a250a5bcd5dd8d1bebc108e8b257b9570b422b8e54814b25b2fb85aaa9a222e84d82de5ee59aeab28a41db52d6f92f9c4a0f83351095ec35798681d0470f1e944092ccb886f0490fee0e62308e6ebc96a877e9ec66b911e5ec366c57fc0b3a1ce0f3a30e043d01b45c7af514f463d102c9a4379a7d7bccf558621ef9269895eabbada34bb66d9ba001b375eab5bf42da9719e5e7db3870294d436b7d2f4bcad29e70faf59e61e0b0d92b34919f86ebff5f8edf820244f358ddaa599ff6e283115ad5e382bd6df1d674c005bf8021972591690cb0d3104841d8946ce4183fca6026c9c0dda3aa85be34995ac3ac241d4d05bab885dc6ca11f4454f4206ec4676b0c724bbbb321af3e6d5384253d90c658987ea063f90ba7e28652814f7f9fe9516ff0cc8e795e35a29b0573a2334b0bb5d1ba23c8603c691b7f9a0be6441184896a3781dac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v279:=seal71 0xfffffffaffffc3dee738ffffd0e1def39e079 0x20002000000000080000000001 [] (expandW 135 0x1d68cf9d187079d2078582570654ed01a43a176cfa6043d1742abe88164d11f6914508008a97a74663048f299b7719dab3786a1c44220d960822062f36a882c03a84903a4e88c99c833ea55b8f59c3137d0dea80690eea6444727afd129113a7c0e543ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v280:=seal71 0xfffffffaffffc39ce738ffffc0e1def39e079 0x1000000020000000000000080000000001 [] (expandW 132 0x1d68cf9d30f079d2078584370654ed01a43a176cca6043d1742abe88164d11f68fc508008a97a74663048f2b6ee33b68de1a87110883658208818bcdaa20b00ea1269274465cc833eac978f59c31501eaea80690eea6444727afd129113a7c0e55dac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v281:=seal71 0xd7fafffaffffc39ce738ffffc0e1def39e079 0x200000000000000a0000000001 [] (expandW 126 0xeb459c187079d207832a7680d21d0bb67d3021e8ba155f440b2688fb47628400454bd3a331824795b7719db46f0d43888441b2c10440c5e6d51058075093493a232e6493eac978f59c315003aa01a4488464447272fd17113a7c0e555ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v282:=seal71 0xd7fadefaffff0318c738fffe0081dee39c079 0x20000000000000080008000001 [] (expandW 112 0x3ad167061c1e7481f8d3b40690e85cb3e9810f45d0aafa20593447da041001152f4ec98c1135bc59db86f0d4388c50b6884acdaa20b00ea1269911873249f52adc7ace18a801d500d36216a8e4c5f98908c8072a12c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v283:=seal71 0xd7badefaffff0318c738fffe00818c639c079 0x100000000020000000000000080000000001 [] (expandW 147 0x3ad2670d7e061afb83a5c3f745bc17ba3ef19a420d103a425c73d21402d89242315bb3a31a490614938d1cc0e403c7d4747e52794f59e1f9443d36f079d1e60074b1e8c0bb4581370d5483c236b384376383171eb095fdd26024b32e21b5d102c9a43e556849a64460a164be5f5ee6ee1ab65662) (by decide +kernel)
set_option maxRecDepth 15000 in
def v284:=seal71 0xd6badefaffff0318c738fffe00818c639c071 0x4000020000000000000080000000001 [] (expandW 64 0x3abd00f3a3cc80f212989c3f6d1610df0e0c42f440b26b0de0059b26021e8d0bceea55b8fb844d95988026824560beed5a252cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v285:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x20000000000000080000000001 [(v279,none),(v279,some r71p1),(v280,none),(v280,some r71p1),(v281,none),(v281,some r71p1),(v282,none),(v282,some r71p1),(v283,none),(v284,none),(v284,some r71p1)] (expandW 1770 0x1d46954f2904e2f06974d96003d22b43021f99358822a1609a433272228a85e24c69d4c2b424827b3509009aa1e633a95ccec94cc88dab678f488d06ed4c84641d8b257d7add4216cfa3889e1dde558d544e71c9a938b2eb4aac9c78fa738dbf2452ed6a59a11e37ddd1211e3fc2268c496d18d59c1ab0d5b4615e1aad0a3bb463564bf15568e2bc3670c46dbb42fd8f18e057912fa60e34586d4a1181c422f52ce18d497cacfbbbc123d5736d0f5495f44e1ff2a10e91b7b8e957cc74f1b11d3cb7928f7eaa3d574efe533cee89c3ba55263ea1b2a3dca4abe68b026c8cf1d1062043c1cdcf2f6ebef04d9c346249e4d4312bcb79abbb1a37d78211d164af7a14d08ab5c8212a592d97dc27154d1117426c16f2f1e31b95f66a79b0cafdf0022c924c9c89e1293c6f1591ab395913c25a78f89791ab39791a8550fcd4899160962d0c08ab0d5c61a07411c3c7a51024b32e21bc1243fb83988c239baf25e55e654f7b935797b0d9129ff8167439c1e7461c087a0368b019f514f463d102c9a4379a7d7bcf2ce1c310f7c959891993544af55ddcd1a5db36cdd000d9baf5506fa16c97cda9719e5e7db384c37a9a86d6fa5e9705dea79c3ebd6798782c3a4a0c326abf58819339c816fc8919339c9c5bca524287e94400ac4a7c70452626217ee98483b24b5bf8baffd003ef96b1bb0032c3487565ecc3ad4ffb0850ae4b0eb047cfed0414ffb586384197b71892094c8b518c08fdb50752a02a9487a2722561541187c9a00a73512eff808120448017aa6180ddd7d13c06dff032816eae21771b2453f4c54f1082ead88c1d67761865900e23104841d8945cf8383fcbc226cf8b2facd52d311b2656b22d990d79f36a9c2129ec8632c4c3f5031fc85d3f1432940a7bfcff4a8b7f866473caf1ad1476573a2334b0bb5d1ba23c867b8d23dfcaea6441184898a361295dac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v286:=seal71 0xfffff7bc7ffcebffe7fabdfdad7dff83ff061 0x800000000000004000000010000000001 [] (expandW 138 0x75a43ce8a39017486e6f750454f4d4d8ea2cf329b6acce00ed06db0ecd4d3e742d821e54c0ce2e5e19378c13c78c6d62d2cf0fbab6b83ea87157fe57691b24184249362610a00199c8379c344c896125006fc42f29b52c9d520d028b547232a81cfc3ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v287:=seal71 0xebfd77bc7ffcebffe7f8bdf9ad79ff83fb061 0x2000000000004000000010000000001 [] (expandW 130 0xeb459c14785843737bfcb03d35363a8b3cca6dab33803b41b6c3b3534f9d0b60a39530338b97864de304f1e31b58b4b3c2186eb03ea87157ae57691b2418424c1b8200ecc8379a267089602532c558c531b52c9d520d028b547232a81cfcdac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v288:=seal71 0xebfd631c6f78ebffe7c0ad798d79ff83f8061 0x4000400010000000001 [] (expandW 113 0xeb459c087f2ce00ed06db0acff78b3904074e390acd769f3a16c1009819c5cbd24de56b6b1b58b4478403ba75438abb72bb48d826418424c1b80ed9925e4cd1c22578940bc4a237f2c11b030b547232a81cfd9ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v289:=seal71 0xeb5d631c6f78ebffe7c0a5398d79ff83e0061 0x4000000010000000021 [] (expandW 107 0x75a2ce043b3803b41b6c347fbc59c8203a729a35da7ce85b04026067172f493795adb3ac5ac3c201dd3aa1c55cf95da46c1320c21260dc076cc92f2668e112b94a5d2511bf9608d8185aa391154d1162c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v290:=seal71 0xeb5d631c6f78ebffe7c0a5398d79ff83e0001 0x200000004000000010000000001 [] (expandW 64 0x1d44c53e747ee67a2fbb4e534653206cd9a63b04d22649caedc3c30b0e8a6a968e1f2664b6eacc440030620c12f53a10dcd82c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v291:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000010000000001 [(v286,none),(v286,some r71p1),(v287,none),(v287,some r71p1),(v288,none),(v288,some r71p1),(v289,none),(v289,some r71p1),(v290,none),(v290,some r71p1)] (expandW 1945 0x1d65221fa97f62934d0a12bf0a3f235f77462a23447046bba4803b31b7f855455e6a2a59ca2e61afc3ec69211c36d27298628bbc70a1c15984725bedd7d13868c40c836e1a7f0aab1fd0a7ecb62a7b06d1ec136095706e03b0e04d4cf2155915bab311cfa4f09c92a784c1700b4f71d854953c350a784c4a455baacae9cb72dd3df51329e1383c9557127d68dbf2c2fad103f93e884d5b478ccf95c8a68f2dfaaf2270cb7442fd68aa8b532b25f2d123f33452f9c2b3454b49a630cd16a252be9b0d1d1db1e2c7a088107c6b452f25576a9a76b8c635a22a55bb9a349b7edfb253e6ca6509c3113ea144ed8c5fc50b236f2098a963f017277d67173f00c93beb393865ad1192cb15064b2f1664c1692c03ca516a25bf4b0f446bdafda946c3caf52ce6fbea6a7d5515b0a7547db49d519f29d53ea77ea3025be3509ef8d59ba231ba5c1f1a6e1843497c994ea9f53aa61f8ca31aa55a42777089037fe25aa3571ee0d59bc2c09ba7900ee0f4a63e36d69aa5f2256446aa3140eb8e17fd303133991f2f670a30d0c4de6c7cbd9db1e1f8ce0d2625975b28e0edfa250d6e0ee7a41d2a7486a6dc30b9c1f1e1e2512670bef32beb65201dbf38d4c618d443c2c12b606ae9ce3526b83e3c2d463561ddc429eb648a7a4bc7a108b7aadae4c817a1fdc59dfb630af6803a1501cd66d26a8644c9f43bf000f463c35ba26f86183d294838366cab178acd4386cd95b34944be991efc0b9728d44cb770d36f502c09601dd137a6ce86bd3e74a5caba0aaed432ec287a336b384362f225aeee1961890fa3cbfc7844c3afda7c2cb83c676e430c04fed5020cb6831f4099548efe320c5fb6b147df38d8882dc47af1ecc416f8dc49dc415c7f688aa4eb58d424f32480c204bfb418e3f1d637618b7c8c412298da8c7047e5658fd2669f885c4cd0aa1f7ee71090060a8233b5488c20152c3aecc86bcf9b1121161b61a2e210eb98ca320fc3a7c7ef934fe00cdd7d2a65356ea7eaa2029e94c8031bf016d668ebbcea384589c5883040a8140e071a9706d222fddac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v292:=seal71 0xfffff7bf7ffcfbffe7febdfdad69ff83ff061 0x100000000004400000000000000001 [] (expandW 131 0x1d67e86bcf9b12e231048a636598c5b30fd22c7e7574fc42e2646052cafdce212029c54476a91184023ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v293:=seal71 0xfffff7bf7ffcebffe7f2bdf9ad69ff83ff061 0x800100000000004000000000000000001 [] (expandW 136 0x3ad266d51c54f4d4d8ea2cf336e1e74c6c80ba55a7ce85adab33803b41b6c3b3e307faa9819c5cbc326f18278f18dac5a59e1023b581f5438abf72bb48d84e83084983705000dcc8379a2670896125006fc42f29b52c9d520d028b547232a81cfc3ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v294:=seal71 0xfbff77bf7ffcebffe7f2bdf9ad69ff83fe061 0x100000000004000400000000000001 [] (expandW 133 0xeb459c147202e90dcdeeaf729e9a9b1d459e6536d599c01da0db61d9a9a7ce85b07baa9819c5cbc326f18278f18dac5a59e1023b581f5438abe72bb48d84e830849837053639906f344ce112c14a0e7fc42729b52c11120250b547232a81cfddac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v295:=seal71 0xebfd77bd6f78ebffe7c0a5398d69ff83f8061 0x2100000000004000000000000000001 [] (expandW 115 0x1d68b3863732cce4101d38e43b35da7ce85be59c01da0db6159f1820130338b97a49bc6096d9d62d11e100ee9d50e2aefcaed23609906109306e03b66497933470895ea53145574531b52c11b030b547232a81cfc5ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v296:=seal71 0xebfd631d6f78ebffe7c0a5398d69ff83e0061 0x100000000004000000000000000021 [] (expandW 109 0x3ad167051f8b3904074e5346bbe59c01da0db6159a9a7ce85b04026067172f493795adb3ac5ac3c201dd3aa1c55d395da46c1320c21260dc076cc92a3e4ce112ba4a05d2511bf9608d8185aa391154d11e2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v297:=seal71 0xeb5d631d6f78ebffe7c0a5398d69ff83e0001 0x100200000004000000000000000001 [] (expandW 64 0x3a898a7ce933ccf45f769ca68cdb206cd9a63b04d22649caedc3c30b0e8a6a968e1f2664b6eacc440030620c12f53a10dcd82c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v298:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000000004000000000000000001 [(v292,none),(v292,some r71p0),(v293,none),(v293,some r71p1),(v294,none),(v294,some r71p1),(v295,none),(v295,some r71p1),(v296,none),(v296,some r71p1),(v297,none),(v297,some r71p1)] (expandW 1820 0x1d66910e34bfba0814ca78df777089911a29e0a75dd2401d98dbb8aa0c2bc8614b3c30486e84be72a01e0db4ce6ab98915794f8a7da3100764931a5b8ac502e161d38410d4d9c61435ba064135d0ca5412ac4294761c0cd4ce14a0053eeeacc473f09f57592bd45e65c929784c1700b2f1df69c62f098968ab74195d396e5b9782b89c94f1d16a249ca9f494c56bd525c327d1090929e307fd2dd25293a267c89c32dd10a08a453b52f1da02bf5b94f2fc39cc56b3f391a1d262b59c9c32d68f49f80c7e9576913a2443e646bccd1e22368b532b25f31123f33452f9c2b44547dcba6a22a1345abea5461a3a3b6dc5b743f8a83e35a296b4a8194d5cbae422c551f26774186c7733cce4a7cd98ca138774a2abf59a94c85a896fd2c3d7786ed4a520e0e0c97a9670088a1eaa8ad84baa8ad177e33e4baa7dc22606344f786aeed41f1b03e34d60637c992ea9f4baa61f8ca44354ab484eee1699f52e3571ef0d5ddc2c23ba7900ee0f4aa3e36de354be44ac98d546281d318d8c99338667e71e3b7f673c6937901dbfb3c9423f1a4e09e2950966d492c31badc707423a250d6e0f4800f46d9d3c7870c23894499c2fbecafae9286351380d5c042b67463ac6a51e1610d8077429850f44d2af11abb50f0b46e558774dca9eba137e94ce78f7ea0fda485626b2cb39dac856c6d2cb39db4b1f8cde4eff6b36be9a861912fa96585a234fa64c92906c4a270becb82b650668121bc33bd8b73dcfc4e02160889d44f15d00516e30662af8aec1c10174243513e7765870c54f9d10fa08ab9d6de1ae1d1b6c69e5c2236d07222b8b4737d59c2a8db179577172f48c8f609a1076b0382405893383705361a0ab429ab350c837912d7770cb0c5041609ba0028081380cb905887c9557127d0c7df385eb77d0a24ee284efdaa12126d1726b0eb00b24f3a480c01abff01015c965d748b7c16e2345c421db39014ff29809c43559cfb6803601b5ac6a12cfc6d3030ad0fdc4240140ded52a8a80f6b1bb248ebb321af3e6dc5719db90c658907e2b3e3f839a7f1c6a7a941f4ad6f9a07a98424753dc516a88a57051a074b34aef3a8696271620c102ad414a071a9706d222fddac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v299:=seal71 0xfffffffff7bde3def038def7c0f1def43c071 0x80000000000000000080000020001 [] (expandW 118 0xeb32435e7cdb9b0ab9f5b53afdb2b4fdaebee87d4886ba5880b04a88e00a505ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v300:=seal71 0xfbff7fff77bde3def038def7c0f1def43c071 0x200000000000000000080000020001 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc1b1f6454d74b4c55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v301:=seal71 0xebfd7ffd77bde3def038def7c0f1def43c071 0x40080000020001 [] (expandW 112 0x75a128e69fd9d29fb4d69f8343ec0a9ae962500c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v302:=seal71 0xebfd7ffd77bde3def038ce73c0f1def43c071 0x800000080000020001 [] (expandW 109 0x3ad094134fec882ba59532ce7eaa0ae8d24cb39da4b960c8fae2a6a8928062042943cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v303:=seal71 0xebfd7ffd77bde3def000ce73c0f1def43c071 0x40000000000000080000020001 [] (expandW 106 0x1d6849d9f06182493282145673310feba9268695f4cbd9f66926468cd4cbd9d9ab96084941449250e8832842c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v304:=seal71 0xeb7d6f7d6739e3def000ce73c0f1def43c071 0x80000024001 [] (expandW 100 0x75a125e64c2621df3afaf1d757c8695f4cb59ebe86d198be23467265acece5f0cf418a216894286a892806204741cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v305:=seal71 0xeb7d6f7d6739e3def000ce73c0f1def420071 0x10000000000000080000020001 [] (expandW 97 0x3ad09293e23378b5f4c43be75f5e3aeaf90d2be86dcd22ec086d19abe23467a1b77116d05f0cf418a2813139112494a4a2380745cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v306:=seal71 0xeb5d6b5d6318e3def000ce73c0f1def420071 0x20080000020001 [] (expandW 91 0x75a123a7dcd83c92a92902b42ce1ab569290d2b886dcd42eba86c99694468cd436ee42d9cbe19e488a989c886a8929e2a380741cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v307:=seal71 0xeb5d6b5d6318e3def000c631c0f1def420071 0x80000020011 [] (expandW 88 0x3ad09173ee6c1de95491815a14f0d5aae94856cd9f5cd02eb686c99294464133ebb80b66af86791e2a627221aa24a68a8e05142c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v308:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x80000020001 [(v299,none),(v299,some r71p3),(v299,some r71p4),(v300,none),(v300,some r71p3),(v300,some r71p4),(v301,none),(v301,some r71p3),(v301,some r71p4),(v302,none),(v302,some r71p3),(v302,some r71p4),(v303,none),(v303,some r71p3),(v303,some r71p4),(v304,none),(v304,some r71p3),(v304,some r71p4),(v305,none),(v305,some r71p3),(v305,some r71p4),(v306,none),(v306,some r71p3),(v306,some r71p4),(v307,none),(v307,some r71p3),(v307,some r71p4)] (expandW 419 0x1d44c9ae32e319426caaba327d7a556a0ab029846a327a79a00db3dea89242315bb4d63834e850dbb048268d051d0738e32196b3647cd05434326060bdcd4ba29ba73104f857cf736690509aa3243e29d206bff1c8c887ba5fde192f67490a1941832d9ae52ad97ddd86f8280c051f0e671c39049265042891c304d5b233edf94736a29541954df5184cc04013c1e30d9883b15159a46d459aa30979f70c4d3f22964f2b97055a7f13ed261d6940e0647dcd2fac693d7295d7d49ab14bf5a935e4817124364b47a49e6120324a471de75c48cead063034e288e122208afc74886aea8d37544515fb93546b280ab2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v309:=seal71 0xfffffffff7bde3def039def7c071def43c071 0x200000000000100000000000020001 [] (expandW 118 0xeb32435e7ca7893b4a75fb5569f8413b2ab22a6ba5a62a80c40852862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v310:=seal71 0xeffdfffdf7bde3def039def7c071def43c071 0x80000000000100000000000020001 [] (expandW 115 0x1d69aea79c6dcd854c6593cc9dd6c4a7ed85a7e140e87d4886ba5880b04a88e00a519ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v311:=seal71 0xebfd7ffd77bde3def039d6b5c071def43c071 0x10000000100000000000020001 [] (expandW 109 0xeb42504f88cdd28e21fd9d45735a1099cfd851589aa84ce76aae58501b1f44415880c94470052862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v312:=seal71 0xebfd7ffd739ce3def039d6b5c071def43c071 0x100040000000020001 [] (expandW 106 0x3ad093b3efd7bef81b12e39ac684f67b1ae3e9a0b8c4d1427b3b4572c181f56c574b120c40852822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v313:=seal71 0xebfd7ffd739ce3def039c631c071def43c071 0x40000000100000000000020001 [] (expandW 103 0x1d6849a9f06182493282145672d196eefbe06b686ad5d426b3d7571f4ca4364cc426b3b317c33ccc5f02123ba962118832882c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v314:=seal71 0xebdd7bdd6318e3def039c631c071def43c071 0x100000000000020011 [] (expandW 97 0xeb424a4fb9b0989f526605674786ad5f4356b0a1345d850d933d0d934509a2da2be19e8314404c4e4435d2c4a78a8e00b622c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v315:=seal71 0xeb5d6b5d6318e3def039c631c071def43c001 0x100000000000024001 [] (expandW 91 0x3ad091d3261490815a1470d5aac86ad9706a185d650d931d0d90341b0616ca5f0cf418bee950d74b120c40a8acc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v316:=seal71 0xeb5d6b5d6318e3def039c631c071def420001 0x900000000000020001 [] (expandW 88 0xeb4245cc98523605684bc356a9a1ab644f8482eae86c98a86c8127dc416c95f0cf418bec950d512418815102c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v317:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000000000020001 [(v309,none),(v309,some r71p3),(v309,some r71p4),(v310,none),(v310,some r71p3),(v310,some r71p4),(v308,some r71p5),(v308,some r71p6),(v308,some r71p7),(v311,none),(v311,some r71p3),(v311,some r71p4),(v312,none),(v312,some r71p3),(v312,some r71p4),(v313,none),(v313,some r71p3),(v313,some r71p4),(v314,none),(v314,some r71p3),(v314,some r71p4),(v315,none),(v315,some r71p3),(v315,some r71p4),(v316,none),(v316,some r71p3),(v316,some r71p4)] (expandW 425 0x1d44cbebe327ad8caeb4d921a3282f4b6907d305308d464f4f3101b6cbd51248462b769ac706970a1b76093a22a050b639c7130cb39a606a8150a0c98182ff352e8a6e9cc4024648d55076660509aa3183e69cc0abf89c8c9aba5cc325357259565f7765be0a030147c399c70e412499410a2470c1356c8cfb9e52cdab65550655b7d4613301004f07ac36620eca456691b5166a8c25e7dc3114fc8a32ca0972e1cb4ffc73a4c3a1940f0647ded26ad697e819359a4438d2fee525efa9556293eb52abc93ce2406c948f4902c24864968e3bceb8919d5a0c6069c511c2444675e3d7535eecb644515fb93546b280ab2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v318:=seal71 0xfbff7fff77bde3def038def7c071def43c075 0x200000000000000000000000020005 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc1b1f6454d74b4c55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v319:=seal71 0xebfd7ffd77bde3def038def7c071def43c075 0x800000000000020005 [] (expandW 112 0xeb4251cd3fb3a53f69ad3f0687d815354662a80c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v320:=seal71 0xebfd7ffd77bde3def000def7c071def43c075 0x40000000020005 [] (expandW 109 0xeb42504d3fb2249a1b2ae59cfb949322d25cb39da4b960c8fae2a6a8928062042943cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v321:=seal71 0xebfd7ffd77bde3def000ce73c071def43c075 0x40000000000000000000020005 [] (expandW 106 0x1d6849d9f06182493282145673310feba9268695f4cbd9f66926468cd4cbd9d9ab96084941449250e8832842c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v322:=seal71 0xebfd7ffd6739e3def000ce73c071def43c075 0x24005 [] (expandW 103 0x3ad09351efe1503fafaf90d2c2996b3d850da3397c468d04cb59da0be19e682f8216894286a892806204745cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v323:=seal71 0xeb7d6f7d6739e3def000c631c071def420075 0x10000000000000000000020005 [] (expandW 94 0x1d684919f119bc42fa561df3ae2f1d697c856d09f5cd42ebc86d196be2320b9f5dc85b3d7c33d0628a04c4e4449253c54700e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v324:=seal71 0xeb5d6b5d6318e3def000c631c071def420075 0x20015 [] (expandW 88 0x3ad09173ee6c1de95491815a14f0d5aae94856cd9f5cd02eb686c99294464133ebb80b66af86791e2a627221aa24a68a8e05142c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v325:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x20005 [(v317,some r71p5),(v317,some r71p6),(v317,some r71p7),(v318,none),(v318,some r71p3),(v318,some r71p4),(v319,none),(v319,some r71p3),(v319,some r71p4),(v320,none),(v320,some r71p3),(v320,some r71p4),(v321,none),(v321,some r71p3),(v321,some r71p4),(v322,none),(v322,some r71p3),(v322,some r71p4),(v308,some r71p5),(v308,some r71p6),(v308,some r71p7),(v323,none),(v323,some r71p3),(v323,some r71p4),(v324,none),(v324,some r71p3),(v324,some r71p4)] (expandW 417 0xea264d719718ca280aa829846a327a79980db75ea89242315bb4d63834d850dbac8e33a3671c6032d66c0f990a86464c0c1839a9745374d31c6f716690509aa3243e29d206bff1d36443d197f6f497b232aaee93ee19556b94ab65f7761be0a030147c399c70e412499410a2470c1356c8cfb7e51cda8a55065537d4613301004f078c36620ec9c56691b5166a8c25e7dc3134fc8a59412e5c3969fc4e7490a1941832db6930eb4a070323ee6935634bf6526bd4beb149eb6a575f240b8921b25a3d24f30901925238ef3ae24675683181a71447091119d78c94886bdf8cdd511417ee4c51ac00b2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v326:=seal71 0xfbff7fff77bde3def0b8def7c0f1def41c071 0x200000000008000000080000000001 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc1b1f6454d74b4c55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v327:=seal71 0xebfd7ffd77bde3def0b8def7c0f1def41c071 0x40000008000000080000000001 [] (expandW 112 0xeb4251cf830c12499410a2b39f887f634a7ecf5a7e0849414415a52a8e88328c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v328:=seal71 0xebfd7ffd6739e3def0b8def7c0f1def41c071 0x8000040080000000001 [] (expandW 109 0xeb425047bf9d40fecaaef9cf654368d2577ce7692e5842d92850d74b128062042943cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v329:=seal71 0xebfd7ffd6739e3def0b8ce73c0f1def41c071 0x8800000080000000001 [] (expandW 106 0x3ad093b1efe4503fb12e3a58d32f67b1a1b4682e3a34532f6768ae5842d52850d512500c40852822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v330:=seal71 0xebfd7ffd6739e3def080ce73c0f1def41c071 0x10000008000000080000000001 [] (expandW 103 0x1d6849a9f06182493282145672d04eea81fd6d7c8695d4cb59eba86d194be23466265acecc5f0cf3317c08483449250e8832882c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v331:=seal71 0xeb7d6f7d6318e3def080ce73c0f1def41c071 0x8000000080000004001 [] (expandW 97 0x3ad092932612b0ef9cde1ab56d290d2ba9968baea1b265a511a33532d16cd5f0cf418a23f0950d512500c408e842c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v332:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x8000000080000000001 [(v271,some r71p8),(v271,some r71p9),(v271,some r71p10),(v326,none),(v326,some r71p3),(v326,some r71p4),(v327,none),(v327,some r71p3),(v327,some r71p4),(v328,none),(v328,some r71p3),(v328,some r71p4),(v329,none),(v329,some r71p3),(v329,some r71p4),(v330,none),(v330,some r71p3),(v330,some r71p4),(v331,none),(v331,some r71p3),(v331,some r71p4),(v285,some r71p8),(v285,some r71p9),(v285,some r71p10),(v278,some r71p8),(v278,some r71p9),(v278,some r71p10)] (expandW 417 0x3a89935c65c6328a02aa0a611a8c9e9e66036dd7aa24908c56ed358e0d361436eb238ce8d9c7180cb59b03e642a1919303060e6a5d14dd34c71bdc59a41426a8c90f8a7481affc74d9557464faf4aa91921ba5070cb66b94ab65f7761be0a030147c399c70e412499410a2470c1356c8cfb7e51cda8a55065537d4613301004f078c36620ec9c56691b5166a8c25e7dc3134fc8a59412e5c3969fc4e74887432fee0c97bda5f5ad27ac0caeb9a4d58d2fd949af5261c5281da91f7c902e2486c968f493cc24064948e3bce81348914c98463034e288e7222c86c12910297e36440471b3146c2528a6c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v333:=seal71 0xfffffffff7bde3def038def7c079def41c075 0x80000000000000000008000000005 [] (expandW 118 0xeb32435e7cdb9b0ab9f5b53afdb2b4fdaebee87d4886ba5880b04a88e00a505ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v334:=seal71 0xfbff7fff77bde3def038def7c079def41c075 0x800000008000000005 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc184682b02a6a8cc55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v335:=seal71 0xfbff7fff77bde3def000def7c079def41c075 0x200000000000000000008000000005 [] (expandW 112 0x3acb17df38a28274456fe7927759524d0d9972ce7dd2499169ae59ced35cb0687d815354662a80c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v336:=seal71 0xebfd7ffd77bde3def000def7c079def41c075 0x40000000000000008000000005 [] (expandW 109 0xeb42504f830c12499410a2b39c887f6049343615cb39f6a926459cb9673b3972c10928289329547441941cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v337:=seal71 0xebfd7ffd6739e3def000def7c079def41c075 0x10000000000000008000000005 [] (expandW 106 0x75a12767c466e94104f3a81fd957c86ccb97b3d990da34d7c45a8b97b3b5172c2813139112480b04a88e00a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v338:=seal71 0xebfd7ffd6318e3def000def7c079def41c075 0x40008000000005 [] (expandW 103 0xeb424d4fb4a69fb4b581290d8572d67b0a1b267a511682e5aced05f0cf3417c11f94a86a8928062042945cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v339:=seal71 0xebfd7ffd6318e3def000ce73c079def41c075 0x8000004005 [] (expandW 100 0x1d684979f67cd3f696aea521a57d32d175f4364cd4a23467a65a2d9ebe19e67af823f0950d512500c408e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v340:=seal71 0xeb5d6b5d6318e3def000ce73c079def400075 0x20008000000005 [] (expandW 91 0x75a123a7dcd83c92a92902b42ce1ab569290d2b886dcd42eba86c99694468cd436ee42d9cbe19e488a989c886a8929e2a380741cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v341:=seal71 0xeb5d6b5d6318e3def000c631c079def400075 0x8000000015 [] (expandW 88 0x3ad09173ee6c1de95491815a14f0d5aae94856cd9f5cd02eb686c99294464133ebb80b66af86791e2a627221aa24a68a8e05142c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v342:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x8000000005 [(v333,none),(v333,some r71p3),(v333,some r71p4),(v334,none),(v334,some r71p3),(v334,some r71p4),(v335,none),(v335,some r71p3),(v335,some r71p4),(v336,none),(v336,some r71p3),(v336,some r71p4),(v337,none),(v337,some r71p3),(v337,some r71p4),(v338,none),(v338,some r71p3),(v338,some r71p4),(v339,none),(v339,some r71p3),(v339,some r71p4),(v340,none),(v340,some r71p3),(v340,some r71p4),(v341,none),(v341,some r71p3),(v341,some r71p4)] (expandW 419 0x3a89935c65c63284d9557464faf4aab014d05308d464f4f2b01b67bd51248462b769ac7068b0a1b760904d080a3a0e71c1c32d6638f880a82064c0c17b9a9745374e6209f0af9ee6cc00a13546007c53800d7fe3b5ca55b2fbbb0df050180a3e1cce38720924ca0851238609ab6467dbf28e6d452a832a9bea309980802783c61b31076722b348da8b354612f3ee189a7e452ca2d72e2eb4fe272324374a0e196c749ab432fd8326bb48875a5fd8192f7349871a503ca47df52058a486d4b47e4beb893d6c95d7493cc24064948e3bceb8919d5a0c6069c511c24444b89d2372a95f8d91014946cc51ac00b2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v343:=seal71 0xfffffffff7bde3def038def7c0f9def41c071 0x80000000000000000088000000001 [] (expandW 118 0xeb32435e7cdb9b0ab9f5b53afdb2b4fdaebee87d4886ba5880b04a88e00a505ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v344:=seal71 0xfbff7fff77bde3def038def7c0f9def41c071 0x200000000000000000088000000001 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc1b1f6454d74b4c55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v345:=seal71 0xebfd7ffd77bde3def038def7c0f9def41c071 0x800000088000000001 [] (expandW 112 0xeb4251cd3fb3a53f69ad3f0687d815354662a80c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v346:=seal71 0xebfd7ffd77bde3def000def7c0f9def41c071 0x40000000000000088000000001 [] (expandW 109 0xeb42504f830c12499410a2b39c887f6049343615cb39f6a926459cb9673b3972c10928289329547441941cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v347:=seal71 0xebfd7ffd6739e3def000def7c0f9def41c071 0x40088000000001 [] (expandW 106 0x3ad093b1efe4503fb12f90d8d72f67b1a1b4682f88b4572f6768ae5842d52850d512500c40852822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v348:=seal71 0xebfd7ffd6739e3def000ce73c0f9def41c071 0x10000000000000088000000001 [] (expandW 103 0x1d6849a9f119ba4ec13c8a07f625f21a59132d67b221b468af88d1a6996b3b4d7c33cd35f050262722249294944700528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v349:=seal71 0xebfd7ffd6318e3def000ce73c0f9def41c071 0x88000004001 [] (expandW 100 0x1d684979f67cd3f696aea521a57d32d175f4364cd4a23467a65a2d9ebe19e67af823f0950d512500c408e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v350:=seal71 0xeb5d6b5d6318e3def000ce73c0f9def400071 0x20088000000001 [] (expandW 91 0x75a123a7dcd83c92a92902b42ce1ab569290d2b886dcd42eba86c99694468cd436ee42d9cbe19e488a989c886a8929e2a380741cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v351:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x88000000001 [(v343,none),(v343,some r71p3),(v343,some r71p4),(v344,none),(v344,some r71p3),(v344,some r71p4),(v345,none),(v345,some r71p3),(v345,some r71p4),(v346,none),(v346,some r71p3),(v346,some r71p4),(v347,none),(v347,some r71p3),(v347,some r71p4),(v348,none),(v348,some r71p3),(v348,some r71p4),(v349,none),(v349,some r71p3),(v349,some r71p4),(v350,none),(v350,some r71p3),(v350,some r71p4),(v342,some r71p5),(v342,some r71p6),(v342,some r71p7)] (expandW 419 0x1d44c9ae32e319426caaba327d7a55580a6829846a327a79580db3dea89242315bb4d638345850dbb0482684051d0738e0e196b31c7c405410326060bdcd4ba29ba73104f857cf736600509aa3003e29c006bff1dae52ad97ddd86f8280c051f0e671c39049265042891c304d5b233edf94736a29541954df5184cc04013c1e30d9883b39159a46d459aa30979f70c4d3f2296516b97175a7f1391921ba5070cb63a443a197f7064bded26ad697e819359a4c38d281e523efa97d6293d6d4aebe4817124364b47a49e6120324a471de75c48cead063034e288e122208cfe3a44345abba6a64405351b3546b280ab2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v352:=seal71 0xfffffffffbdee3bde878ef7a0e71bdef81071 0x200000000004000000000000001001 [] (expandW 118 0x1d66486bcf94f15c676e43189241ff0ce3f4f9a7e4677cd4a93eebbfa04285a3aa8e862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v353:=seal71 0xe7fcfffcfbdee3bde878ef7a0e71bdef81071 0x4000000200000001001 [] (expandW 112 0xeb4251e7473ee33b751c65d09be49efc43ff79e9f996b4536288c234a73eea042881015a3aa8e8a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v354:=seal71 0xe7fcfffcfbdee3bde878ef7a0071bdef81071 0x40000004000000000000001001 [] (expandW 109 0x75a128f366d43a082680eed0b39c8274253927b10efedb338ce70f877f6109c67393865ad1488a23087103ab754115a32aa89cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v355:=seal71 0xe7fcfffceb5ae3bde878ef7a0001bdef81071 0x20000004000000000000001001 [] (expandW 103 0x75a128f366d43a082680eed0b396827423b927a506869c65bdab06ace1706806465f10e83567270ae2a8c1888c21c477fa14c6555182c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v356:=seal71 0xe7fcfffce318e3bde878ef7a0001bdef81071 0x4800000000000001001 [] (expandW 100 0x75a128f3979f719dba5e32e847f24f4e0d5b5609bdaf06a2c360d907c13e22306a2c9c2e8aa30622308d0c41a040604263aa8e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v357:=seal71 0xe73ce73ce318e3bde840ef7a0001ad6b81071 0x4000000000000801001 [] (expandW 88 0x75a128f38b9f719db90fde280940c893439306ad97147071e09b668160b0685cf9e00e202db80b270a22a8b26ff8681018109211802c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v358:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000000000001001 [(v352,none),(v352,some r71p3),(v352,some r71p4),(v298,some r71p11),(v298,some r71p12),(v298,some r71p13),(v353,none),(v353,some r71p3),(v353,some r71p4),(v354,none),(v354,some r71p3),(v354,some r71p4),(v291,some r71p11),(v291,some r71p12),(v291,some r71p13),(v355,none),(v355,some r71p3),(v355,some r71p4),(v356,none),(v356,some r71p3),(v356,some r71p4),(v264,some r71p11),(v264,some r71p12),(v264,some r71p13),(v357,none),(v357,some r71p3),(v357,some r71p4)] (expandW 419 0xea2643bc645ac649a9b2eda32cd7a54580a6829846a327a79587cb2bd43005529271da6b1c1a2c286dd823d1b4da0e71c1c32ce638f880a82064e683078ceb68a6e9843e924b3fb6600e5b4e0035fc4ed728d4cdee986fa814a5247c399c70e41a650eed0470ce2d4ccaf6fcad9b5146bc68ded37d46133a354f1e0f186cd8cadddb846d419e2d6546f70c553f228678e9a3245ae3a3ce856853d2ea2ce8433526819d9a53a535e3233474e18827232faee93d7865759d2a1d0c807832def69595a4640caa7349871a503ca47df52698a415a979e4be7128364947a4816124324b471d6ba231e304487118c0d38a2382fc7ef3532202e28d825220531596ca028a6c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v359:=seal71 0xfffffffffbdee3bde87aef7a0e71bdef80071 0x200000000004200000000000000001 [] (expandW 118 0x1d66486bcf94f15c676e43189241ff0ce3f4f9a7e4677cd4a93eebbfa04285a3aa8e862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v360:=seal71 0xeffdfffdfbdee3bde87aef7a0e01bdef80071 0x20000004200000000000000001 [] (expandW 112 0x75a33d4f38da874104d01dda1673d1963932776ccbbf36d41a73884bbf04460d39c9c32d68a4c51184e2c152b7544172dff51c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v361:=seal71 0xeffdfffdf39ce3bde87aef7a0e01ad6b80071 0x4200000200000000001 [] (expandW 106 0xeb4f753ce2722b8cedd392df1a993bb5e7181d88cb8c2b66967109c7d08c65c1016dc59c9c32d68a5c5119d73572554a042881092061822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v362:=seal71 0xe7fcfffcf39ce3bde87aef7a0001ad6b80071 0x40000004200000000000000001 [] (expandW 100 0x1d684a3cd9b50e8209a03bb42ce4e09d08be49e7ce303a104de09b669161338fa0a827c405b71164e15455183111843886ff4292026ecc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v363:=seal71 0xe73ce73ce318e3bde87aef7a0001ad6b80071 0x4200000000000800001 [] (expandW 91 0x1d684a3ce3a7dc676e43fa8a02503e24d0e641ab674137826d9a8583c1b209827c405b72164e14c551655ff0d02144084908c2cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v364:=seal71 0xe73ce73ce318e3bde87aef7a00018c6380071 0x4a00000000000000001 [] (expandW 88 0xeb4251e7173ee33b721fbc501281912687260d5b2e09bcb6cd02c160d903c13e32db80b270a22a8b26ff8681018109211802c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v365:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4200000000000000001 [(v359,none),(v359,some r71p3),(v359,some r71p4),(v291,some r71p11),(v291,some r71p12),(v291,some r71p13),(v360,none),(v360,some r71p3),(v360,some r71p4),(v264,some r71p11),(v264,some r71p12),(v264,some r71p13),(v361,none),(v361,some r71p3),(v361,some r71p4),(v298,some r71p11),(v298,some r71p12),(v298,some r71p13),(v362,none),(v362,some r71p3),(v362,some r71p4),(v363,none),(v363,some r71p3),(v363,some r71p4),(v364,none),(v364,some r71p3),(v364,some r71p4)] (expandW 425 0xea265f5f193d6c6575a6c8768c8b5e926b63e7429846a327a79647cb7bd43055529271da6b1c1a38286dd8202821259b41ce3850659cca034b0a82c64e683078ceb68a6e9cc01054916dcd986396d386157f13b5c96519bdd32df50294a48f87338e1c836ca1dda08e19c5a9995ee795b36ad94d78d1bdb6fa8c26746a9e3c1eb0d9b595bbb708da833c5aca8dee18aa7e4518678e9a3245ae3a3ce856853d2ea2ce8433526819d9a53a535e3233474e1882723261ee940f8647d9d2f9a1941c1928fb49a6b482819799a5da34b3652a3d4a87148076a5bdf2566246592a9d240b0921925a38eb5d118f18224388c6069c511cce26d32202ea8d82522045b2c8ca028a6c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v366:=seal71 0xfffffffff7bde3def0b9def7c071def41c071 0x200000000008100000000000000001 [] (expandW 118 0xeb32435e7ca7893b4a75fb5569f8413b2ab22a6ba5a62a80c40852862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v367:=seal71 0xebfd7ffd77bde3def0b9d6b5c071def41c071 0x10000008100000000000000001 [] (expandW 109 0x1d684a09f06182493282145673910fec0a2b9ac284ce7e8a8ac4ce42673b3972c109092882b1030c41941cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v368:=seal71 0xebfd7ffd739ce3def0b9d6b5c071def41c071 0x8100040000000000001 [] (expandW 106 0x3ad093b3efd7bef81b12e39ac684f67b1ae3e9a0b8c4d1427b3b4572c181f56c574b120c40852822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v369:=seal71 0xebfd7ffd739ce3def0b9c631c071def41c001 0x40000008100000000000000001 [] (expandW 100 0x1d684979f061824932821456727196befbe06b086ad9b06a145d6d71f4c843640f06c145b2d7c33ccb5f02121ba96211883b6cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v370:=seal71 0xeb5d6b5d6318e3def0b9c631c071def41c001 0x8100000000000004001 [] (expandW 91 0x3ad091d3261490815a1470d5aac86ad9706a185d650d931d0d90341b0616ca5f0cf418bee950d74b120c40a8acc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v371:=seal71 0xeb5d6b5d6318e3def0b9c631c071def400001 0x8900000000000000001 [] (expandW 88 0xeb4245cc98523605684bc356a9a1ab644f8482eae86c98a86c8127dc416c95f0cf418bec950d512418815102c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v372:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x8100000000000000001 [(v366,none),(v366,some r71p3),(v366,some r71p4),(v271,some r71p8),(v271,some r71p9),(v271,some r71p10),(v285,some r71p8),(v285,some r71p9),(v285,some r71p10),(v367,none),(v367,some r71p3),(v367,some r71p4),(v368,none),(v368,some r71p3),(v368,some r71p4),(v278,some r71p8),(v278,some r71p9),(v278,some r71p10),(v369,none),(v369,some r71p3),(v369,some r71p4),(v370,none),(v370,some r71p3),(v370,some r71p4),(v371,none),(v371,some r71p3),(v371,some r71p4)] (expandW 425 0x3a8997d7c64f5b195d69b24346505e96cd8f9d0a611a8c9e9e59036d97aa24908c56ed358e0d1c1436ec127444b0a16c738e1419673280d2c2a0b1930305fe6a5d14dd3988048c91aaa0ecc30a135460c7cd386157f13b5c965597ddd96f8280c051f0e671c39049265042891c304d5b233ee794b36ad95541956df5184cc04013c1eb0d9883b3b159a46d459aa30979f70c453f228cb28b5cb8bad3ff1c8c987ba503e191f6749a432e41946d26ad697e819359a4438d2fee525efa9556293eb52abc93ce2406c948f4902c24864968e3bce81348914c98463034e288e7222c86c4ba852ff30846440471b3146c2528a6c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v373:=seal71 0xfffffffff7bdebdef038def7c071def41c075 0x80000800000000000000000000005 [] (expandW 118 0xeb32435e7cdb9b0ab9f5b53afdb2b4fdaebee87d4886ba5880b04a88e00a505ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v374:=seal71 0xfbff7fff77bdebdef038def7c071def41c075 0x800000800000000000000005 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc184682b02a6a8cc55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v375:=seal71 0xfbff7fff77bdebdef000def7c071def41c075 0x200000800000000000000000000005 [] (expandW 112 0x3acb17df38a28274456fe7927759524d0d9972ce7dd2499169ae59ced35cb0687d815354662a80c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v376:=seal71 0xebfd7ffd77bdebdef000def7c071def41c075 0x800000000040000000000005 [] (expandW 109 0xeb42504d3fb2249a1b2ae59cfb949322d25cb39da4b960c8fae2a6a8928062042943cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v377:=seal71 0xebfd7ffd77bdebdef000ce73c071def41c075 0x800000000020000000000005 [] (expandW 106 0x3ad093b3ee6c28621fd9524d0d2ce997b3eed24c8d1aa997b3b5572c281b8fa910d5125445470052862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v378:=seal71 0xebfd7ffd77bdebdef000c631c071def41c075 0x800000000000000000004005 [] (expandW 103 0x75a126a69fd7924d0ad61426b3ed524c8c9a084d67682f8679a0be05c7d5153544906204745cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v379:=seal71 0xebfd7ffd77bdebdef000c631c071def400075 0x40800000000000000000000005 [] (expandW 100 0xeb424bcf830c12499410a2b393887f5749342b66cfae6917af493232079f5dc45b2d7c33ccb5f02125051249aff6cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v380:=seal71 0xeb5d6b5d6318ebdef000c631c071def400075 0x800000000000000000000015 [] (expandW 88 0x3ad09173ee6c1de95491815a14f0d5aae94856cd9f5cd02eb686c99294464133ebb80b66af86791e2a627221aa24a68a8e05142c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v381:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x800000000000000000000005 [(v373,none),(v373,some r71p3),(v373,some r71p4),(v374,none),(v374,some r71p3),(v374,some r71p4),(v375,none),(v375,some r71p3),(v375,some r71p4),(v376,none),(v376,some r71p3),(v376,some r71p4),(v377,none),(v377,some r71p3),(v377,some r71p4),(v378,none),(v378,some r71p3),(v378,some r71p4),(v379,none),(v379,some r71p3),(v379,some r71p4),(v365,some r71p14),(v365,some r71p15),(v365,some r71p16),(v380,none),(v380,some r71p3),(v380,some r71p4)] (expandW 425 0x3a89935c65c63284d910f465fdbd25edb1f3a14c235193d3cb206db2f54492118adda6b1c1a382865342c719d0738e14196b3280d2c2a0b1930305fe6a5d14c65a1071bdcd9861426a8c18f8a70c2affc76b92cab2fbbb2df050180a3e1cce38720924ca0851238609ab6467dcf28e6d5b2aa832adbea309980802783d61b31076762b348da8b354612f3ee189a7e43196516b97175a7f1391930f74a07c323ece92143283065b6d2aad693e819559a4d58d2fd949af52058a486d4b47e4beb893d6c95d7493cc24064948e3bceb8919d5a0c6069c4eea888253f8e910d03f8ddd51014946cc51ac00b2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v382:=seal71 0xfbff7fff77bde3def0b8def7c071def41c075 0x200000000008000000000000000005 [] (expandW 115 0x1d65ebef9c52c13a3ab7f9c93bad094fda8b4fc1b1f6454d74b4c55018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v383:=seal71 0xebfd7ffd77bde3def0b8def7c071def41c075 0x8800000000000000005 [] (expandW 112 0xeb4251cd3fb3a53f69ad3f0687d815354662a80c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v384:=seal71 0xebfd7ffd77bde3def080def7c071def41c075 0x40000008000000000000000005 [] (expandW 109 0xeb42504f830c12499410a2b39c887f6049343615cb39f6a926459cb9673b3972c10928289329547441941cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v385:=seal71 0xebfd7ffd6739e3def080def7c071def41c075 0x8000000000000004005 [] (expandW 106 0xeb424ec7bf9140fec4be43635cbd9ec686d1a0be22d15cbd9da2b9610b54a1435465aa80c408e822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v386:=seal71 0xebfd7ffd6739e3def080d6b5c071def400075 0x10000008000000000000000005 [] (expandW 100 0x75a125e7c1860924ca085159c9c13b4a07f585f2109b367d7348bada1b4642f888081e7d77116cb5f0cf32d7c084834492061d756cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v387:=seal71 0xeb7d6f7d6318e3def080d6b5c071def400075 0x8000040000000000005 [] (expandW 94 0x1d68491993092877ce570d5ab0948426cd9f5cd42eb686c992944404113ebb90b662f867a0c511f74a86a8920c408e882c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v388:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x8000000000000000005 [(v271,some r71p8),(v271,some r71p9),(v271,some r71p10),(v382,none),(v382,some r71p3),(v382,some r71p4),(v383,none),(v383,some r71p3),(v383,some r71p4),(v384,none),(v384,some r71p3),(v384,some r71p4),(v385,none),(v385,some r71p3),(v385,some r71p4),(v285,some r71p8),(v285,some r71p9),(v285,some r71p10),(v386,none),(v386,some r71p3),(v386,some r71p4),(v387,none),(v387,some r71p3),(v387,some r71p4),(v278,some r71p8),(v278,some r71p9),(v278,some r71p10)] (expandW 417 0x751326b8cb8c650f854214c235193d3cba06dbaf54492118adda6b1c1a48286dd40719d1b38e1e196b33c7c805420326060c1cd4ba29ba650e37b8b324284d51891f14e4835ff8e9b26ae8cbf5e9356b94ab65f7761be0a030147c399c70e412499410a2470c1356c8cfb7e51cda8a55065537d4613301004f078c36620ece456691b5166a8c25e7dc3134fc8a5945ae5c5d69fc4e46443dd2fef0c97b3a555a193ec1955da4856941032da6930e34a07948fbea5f58a4f5b52baf9205c490d92d1e92798480c9291c779d026912299308c6069c511ce44590d82522052ff308464405151b2d46f00a6c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v389:=seal71 0xfffffffff7bdebdef038def7c0f1def41c071 0x80000800000000000080000000001 [] (expandW 118 0xeb32435e7cdb9b0ab9f5b53afdb2b4fdaebee87d4886ba5880b04a88e00a505ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v390:=seal71 0xfbff7fff77bdebdef038def7c0f1def41c071 0x800000000040080000000001 [] (expandW 115 0xeb2f5f7ce29609d1d5bfce49dd684a7ed45a7e0c2341581535d2c4a018810a509ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v391:=seal71 0xfbff7fff77bdebdef038ce73c0f1def41c071 0x200000800000000000080000000001 [] (expandW 112 0x75962fbe714504e88adfcf24eeb2a0ae9664cb39fac82ba34d32ce769ae58343ec0a9ae962500c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v392:=seal71 0xebfd7ffd77bdebdef038ce73c0f1def41c071 0x800000800000080000000001 [] (expandW 109 0x3ad094134fec882ba59532ce7eaa0ae8d24cb39da4b960c8fae2a6a8928062042943cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v393:=seal71 0xebfd7ffd77bdebdef000ce73c0f1def41c071 0x800000000020080000000001 [] (expandW 106 0x3ad093b3ee6c28621fd9524d0d2ce997b3eed24c8d1aa997b3b5572c281b8fa910d5125445470052862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v394:=seal71 0xebfd7ffd77bdebdef000c631c0f1def41c071 0x40800000000000080000000001 [] (expandW 103 0x75a126a7c1860924ca085159cb443fad249a15aba84d67d8a4991933109acecc5f0cf3317c0849414492118832882c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v395:=seal71 0xebfd7ffd6739ebdef000c631c0f1def41c071 0x800000000000080000004001 [] (expandW 100 0x75a125e3dfbca07f5c5f215abe84d175f4368cc5f11933d09a2d9ebe19e67af8216694286a8920c408e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v396:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x800000000000080000000001 [(v389,none),(v389,some r71p3),(v389,some r71p4),(v390,none),(v390,some r71p3),(v390,some r71p4),(v391,none),(v391,some r71p3),(v391,some r71p4),(v392,none),(v392,some r71p3),(v392,some r71p4),(v393,none),(v393,some r71p3),(v393,some r71p4),(v394,none),(v394,some r71p3),(v394,some r71p4),(v395,none),(v395,some r71p3),(v395,some r71p4),(v365,some r71p14),(v365,some r71p15),(v365,some r71p16),(v381,some r71p5),(v381,some r71p6),(v381,some r71p7)] (expandW 423 0x3a89935c65c6328887d205308d464f4f3001b73bd51248462b769ac706950a1b7531c6746ce389065acd203530a84c64c0c1879a9745374cd1c6f716660509aa3183e29cc0abff1d36443d197f6f497b6b92cab2fbbb2df050180a3e1cce38720924ca0851238609ab6467dcf28e6d5b2aa832adbea309980802783d61b31076762b348da8b354612f3ee189a7e43196516b97175a7f1391921ba5070cb63a4c3a1940f0647ded2aad693e819559a5f58d27ae52bafa902c52436a5a3f24d5c4bf5926b493cc24064948e3bceb8919d5a0c6069c4eea88822bf1d221a971364405351b3546b280ab2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v397:=seal71 0xf7fefffefbdee3bde878ef7a0e75bdef80071 0x4800000004000000001 [] (expandW 115 0xeb4b753ce2962b8cedc87474cb023893bb8221ffc4f4fccb5a29d144612014e7dd4080c0850b47551d09ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v398:=seal71 0xf7fefffefbdee3bde840ef7a0e75bdef80071 0x40000004000000004000000001 [] (expandW 112 0x3ad11ea79c6d43a082680eed0b3a026580e449ddb312676d4e59ce21126f08ce59ce4e196b4526288c24012075044dd4b465551c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v399:=seal71 0xf7fefffeeb5ae3bde840ef7a0e75bdef80071 0x4000000204000000001 [] (expandW 109 0x75a5ba9e713f15c676e43a0a6580ec49ddb50686dcf8edc9cbd9c4a0d0139f3c29397b393865ad14c8a230900b14ae9b54080ad1d54743cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v400:=seal71 0xf7fefffeeb5ae3bde840ef7a0075bdef80071 0x200000000004000000004000000001 [] (expandW 106 0x1d696ea79c4e45719db90e7c99603512776bc1a1b13e3839b6d4e359c420d0119f3c01b09ce359c9c32d68a5c51184696295d36a81015a3aa8e822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v401:=seal71 0xe7fcfffceb5ae3bde840ef7a0075bdef80071 0x20000004000000004000000001 [] (expandW 103 0x3ad09479b36a1d041340776859cb413a11dc93d283434e7c70736d59c6b385c1a0193e780360e9c6b39385715460c44610e20deea22b46555182c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v402:=seal71 0xe7fcfffce318e3bde840ef7a0075bdef80071 0x4000000004000800001 [] (expandW 100 0x3ad09479cbcfb8cedd2f197423f927a706adab1470736d79c68b0d8344e7cf006c2338d164e174551831118468620cdaa04056250e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v403:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000004000000001 [(v298,some r71p11),(v298,some r71p12),(v298,some r71p13),(v397,none),(v397,some r71p3),(v397,some r71p4),(v398,none),(v398,some r71p3),(v398,some r71p4),(v399,none),(v399,some r71p3),(v399,some r71p4),(v400,none),(v400,some r71p3),(v400,some r71p4),(v401,none),(v401,some r71p3),(v401,some r71p4),(v402,none),(v402,some r71p3),(v402,some r71p4),(v291,some r71p11),(v291,some r71p12),(v291,some r71p13),(v264,some r71p11),(v264,some r71p12),(v264,some r71p13)] (expandW 417 0x75132ede32cd632a2b053014c235193d3ca83e5cdea183aa94938ed358e0d121436ec10efd4da3671c1832f6630f870a81c64e683078ceb68a6e9823ead2e9a96600e5d4e0035f84ed728d4cdee986fa814a5247c399c70e41a650eed0470ce2d4ccaf6fca39b5146bc68ded37d46133a354f1e0f186cd8cadddb846d419e2d6546f70c4d3f228678e9a324a2e3a3ce856853d2ea2ce8553526819d9a582535e3233474e18a274d959a3232f4aa64643b748b70c934e950e86403c196f7b4816b490c0cb479a4d31a41652f3d498714a076a47df25f5c49eb64aeba4be61283249471d6ba231e304487118c0d38a2382fc7ef3532202e28de522045b2c8ca028a6c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v404:=seal71 0xfffffffff7bde3def039def7c079def41c071 0x200000000000100000008000000001 [] (expandW 118 0xeb32435e7ca7893b4a75fb5569f8413b2ab22a6ba5a62a80c40852862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v405:=seal71 0xeffdfffdf39ce3def039def7c079def41c071 0x80000000000100000008000000001 [] (expandW 112 0xeb4d753ce36e6c29a32c9264eeef7181b523be73da971f4d7477ce76bae58501d1f4435d2c4058254470052812c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v406:=seal71 0xebfd7ffd739ce3def039def7c079def41c071 0x40000000100000008000000001 [] (expandW 109 0xeb42504f830c12499410a2b39c8cba77df0361477ce7b0ae3e99c8ef9cece5cb0424f752d29547441941cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v407:=seal71 0xebfd7ffd6318e3def039d6b5c079def41c071 0x100040008000000001 [] (expandW 103 0x1d6849a9f694d3f696b02e39ac284d67b0a1b267ae3134109aced05f0cf3417c11f94a86ba589062042945cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v408:=seal71 0xebfd7ffd6318e3def039c631c079def41c001 0x100000008000004001 [] (expandW 97 0xeb424a4fb3269fb4b5690d5b3e0d430baea1b265a1b20a8360c2d9cbe19e672f823ee950d74b120c40a89cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v409:=seal71 0xeb5d6b5d6318e3def039c631c079def400001 0x900000008000000001 [] (expandW 88 0xeb4245cc98523605684bc356a9a1ab644f8482eae86c98a86c8127dc416c95f0cf418bec950d512418815102c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v410:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x100000008000000001 [(v404,none),(v404,some r71p3),(v404,some r71p4),(v403,some r71p14),(v403,some r71p15),(v403,some r71p16),(v405,none),(v405,some r71p3),(v405,some r71p4),(v406,none),(v406,some r71p3),(v406,some r71p4),(v351,some r71p5),(v351,some r71p6),(v351,some r71p7),(v407,none),(v407,some r71p3),(v407,some r71p4),(v342,some r71p5),(v342,some r71p6),(v342,some r71p7),(v408,none),(v408,some r71p3),(v408,some r71p4),(v409,none),(v409,some r71p3),(v409,some r71p4)] (expandW 423 0x1d44cbebe327ad8caeb647cd85308d464f4f2b81b73bd51248462b769ac7068c0a1b76093a2248fb671c2432ce6481a505414326060c3cd4ba29ba73100910c7cb30c284d51831f34e1855fc4ed7259565f7765be0a030147c399c70e412499410a2470c1356c8cfb9e52cdab65550655b7d4613301004f07ac36620ed3456691b5166a8c25e7dc3114fc8a32ca5172e40b4ffc74d921a3282f4b62326ae9730ca0e9356865fb064d769556b49f40caacd261c6940f291f7d49e62901b5291f9221e25fdb24bdd240b0921925a38ef3ae24675683181a7144709110afc6c8deaa57e364405351b3546b280ab2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v411:=seal71 0xfffffffff7bdebdef039def7c071def41c071 0x200000800000100000000000000001 [] (expandW 118 0xeb32435e7ca7893b4a75fb5569f8413b2ab22a6ba5a62a80c40852862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v412:=seal71 0xeffdfffdf7bdebdef039d6b5c071def41c071 0x800000100040000000000001 [] (expandW 112 0x3ad3dd4f38a2877c8264eeb2a8ae6b321339faca2b134d099ced35cb08274555c54d74b120c408528a2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v413:=seal71 0xeffdfffdf7bdebdef039c631c071def41c071 0x80000800000100000000000000001 [] (expandW 109 0x75a6ba9e71b736147196433277599056b5a109ecfd8415c9ac84f676b2e5850381f5221ae96254454700528e2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v414:=seal71 0xebfd7ffd739cebdef039c631c071def41c001 0x800000100000000000004001 [] (expandW 100 0xeb424bcfbefefbe06b886ada306a145d7d71f4cc43641706c145b3d7c33ccf5f02c3eab8ae9624188151c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v415:=seal71 0xebfd7ffd739cebdef039c631c071def400001 0x40800000100000000000000001 [] (expandW 97 0x3ad09293e0c30492650428ace4232d1df7c0d550d5b2a7c2617595c7d3190d902cfb8c2d94be19e652f810935d4b108c56acc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v416:=seal71 0xeb5d6b5d6318ebdef039c631c071def400001 0x800000900000000000000001 [] (expandW 88 0xeb4245cc98523605684bc356a9a1ab644f8482eae86c98a86c8127dc416c95f0cf418bec950d512418815102c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v417:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x800000100000000000000001 [(v411,none),(v411,some r71p3),(v411,some r71p4),(v396,some r71p5),(v396,some r71p6),(v396,some r71p7),(v412,none),(v412,some r71p3),(v412,some r71p4),(v413,none),(v413,some r71p3),(v413,some r71p4),(v381,some r71p5),(v381,some r71p6),(v381,some r71p7),(v365,some r71p14),(v365,some r71p15),(v365,some r71p16),(v414,none),(v414,some r71p3),(v414,some r71p4),(v415,none),(v415,some r71p3),(v415,some r71p4),(v416,none),(v416,some r71p3),(v416,some r71p4)] (expandW 429 0x1d44cbebe327ad8caeb700d7829846a327a79680dbc5ea89242315bb4d638347850dbb049d11307db38e181967330719a15068c9818317352e8a6e9cc4024461f2cda775551861f34e3075fc4ed729beb2fbbb4df050180a3e1cce38720924ca0851238609ab6467ddf2966d637d541958df5184cc04013c1f30d9883b4f159a46d459aa30979f70c453f21948b2945cb902d3ff1d364c3d1940ef48fb2324374a0e196c74887432fee0c97bda4d2d2e01944d2798d20394a47ea4d58a5fad49af2555c49f592ab4902c24864968e3bceb8919d5a0c6069c46ea888d0bc7aea681ecb64405351b3546b280ab2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v418:=seal71 0xe31c6b5c6318e3ffff40f7b800018c639a061 0x4000000000104000000000000002001 [] (expandW 59 0xebc62161d3a2c2aa1201c531387153b058973a4c4475cecd21883dba342f265aa5c32a2b6959889b41882448a636e4cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v419:=seal71 0xeb5d6b5c6f7bebffffc0f7b9af69ffebfa061 0x104000000000000002001 [(v418,none),(v418,some r71p1)] (expandW 832 0x3a84aa72482726f3ff3404be566accaa2aca26d01048ed57270365868f424dfc71e32af7f077eb7e1dfc09a5d2b35fc4572c2d08b68485d302dbf046625e5ed897e5b1a89ac08d5f3c8bf4b2a89ca01abe7db3e3cca77e0e851a9a4598790d3b2bcb532b5ee9971911aa3089ccbc9a07358e0d338b53297cdead2a316cfa6ab54978def958cd68d96e08474e2956bdadf9a6d72191e78e96b05354ba234d5c76445d38f95b4e193420a1574ff8f9ff1dfed0aacbff42ff37fd2bff9ffa57f0628c4eab146c7f2bd14615d0e28c4ff451b1fcb48a30ac07a102e6348919db90ed69540d9856861ae8a1f181234f1a31b0b0a3158f8d0929c4b28d85ea5fb0ad0628389305010e7c0616129aa2fa2a30a6b0f56822173060c5bc307de18f4026774a7b710d8dbedf070cf9e37beca624488125950aa4cb2b404cd343077b0b0aa318f45aa63ae76690d824ccedd064e354bc74c90c5b1122849a4b4aa4c33735d430917512735544c72cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v420:=seal71 0xeb5d6b5c6f7aebffffc0f7b9af69ffebf8061 0x104000800000000000001 [] (expandW 60 0x756b90c86ba78c8cd1bdf3ba270b4048d31cdf1b3a35d2678f9ddbd9742d1f479be893a82e3c35e2668e9f2270cb75a985060c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v421:=seal71 0xeb5d6b5c6f7aebffffc0e739af69ffebf8061 0x104000000000000008001 [] (expandW 80 0x756a3e61d3ecc267c70d068355c744edc3e7e9c5a0744ade4d03069ad1d2278e133e776f6473112f47d1e6fa29b6d7eea0b14ade3ba6bc4cd1d3e44e196eb530a4cdad9b0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v422:=seal71 0xe31c6b5c6318e3ffff40e73820018c6380061 0x4000000000104000002000000000001 [] (expandW 59 0xebc62161d3a2c2aa1201c531387153b058973a4c4475cecd21883dba342f265aa5c32a2b6959889b41882448a636e4cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v423:=seal71 0xeb5d6b5c6f7aebffffc0e739af69ffebe0061 0x104000002000000000001 [(v422,none),(v422,some r71p1)] (expandW 795 0x1d4255392413fb94959bea3eebbe97c999615a8f424d1832fc99c230c9caf6b7e1d1809b5d29708c3272d38502a2da053fea385bc349b404120fcae7bfd2a3856e85e790d320346e95a5c6446a8c22732f2681cd63834ce2d4ca5f37b25a8c5b3e9aad57ba8ce1f35a365b8211d38a5bdad1ad36b90c8f7535c2964b74469ab8ec88ba71f3a70c96684168485d1dae4d8f179705e2fcb3d51af2db3533bf5fa50146f196dc99e12c9fa6d16610f2a7fc7cdf82bed0f36fdfbcff36fc2bff9df857f06b46b9555e183edfa0fe57b7e49d0eb46b95fb0b0ab7e83f969bf24c075a30c0bb2237416f863d0099dd17290d8db6df070cf9e37b6ca624488187a84cb2b442c21b046e97a318f45aa63ae76690d824ccedd064e354bc74c90c56ea4253db82619a129e0d224676e4383a552a6056861ae8c3c604491575c502c28c1038d0b3b1a89e2816217ec2b418a0e24c140c2bf0185888f52e454614d61edcd750ce5d4493444c74cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v424:=seal71 0xeb5d6b5c6f7aebffffc0e7398f69ffebe0001 0x200000104000000000000000001 [] (expandW 190 0x3ad067057f3b0258b60c6ed80cf04c805368757a70035384cb0ed0fe7f23707d026c19707dd40e455d70dd0805af932974eed1bdc2b49ae3338b0ad4620d4af526acc1bdec12be4411ade35a2020add2603e4a6460c44610646624c28602d2d4cf9a3c52e1bd96e8959a7989b5bc95c44f2cf498e161468b08eebb04dcae5daca2e383cf1d4209af1a2674a5c3e6f44c966b75e6201d23c60c1f668cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v425:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x104000000000000000001 [(v372,some r71p17),(v332,some r71p17),(v388,some r71p17),(v419,none),(v420,none),(v420,some r71p1),(v421,none),(v421,some r71p1),(v423,none),(v424,none),(v424,some r71p1)] (expandW 1865 0xea3488794bfbe78cbc3d14ae796fb54ba5a7de09ae78cbc37a279e72ccf9bd6b7782e7528a29216a507926ae25fad4404f499777ba4538ac8df518d548e62032b0ec45b6c009c5b49ac70171c2a04aa3c5ae1334df5b0dad1f531ad72ed0355dab5b340e3b083a5b710d40773365d19571bd4be7a4a96cea8cd6bc9b0c5ed925a5c37ee0d30aa4be5f7765caf79ab3b863e2bb46bf0c1578584771517ea0aa8eebd12ae6263b6d8daf636be8b1251a25f9563f4d154252f9f0fdbad0112cf8374c813c41949b14133f8091aebf27013c74eee1f2645a2b1bba84b018aaf74d4efa98d8c964bebd8e8b1d16d3dc38463a20d6ddc60d4989c59a9976fb0e9e3bafb202225e8efdf5f6ddb7458d169e22a26a211625cc4ade380b533c52f97f7cfb2dd02239d250304a5655eb5e225f52e9561ac6afa406d16bc5289d37b85f5594538b9299144cf1c579ddbdc2d2bbe57c8a8d5f7c26f74e1dd686178f1a46b5a294cbedea309db6c6c7c735237c978de93952134f1a7e833e68b58d3f619219568fa3b18b4f9a99a3dd561924afaa27edf90e2bf1abb78fd7fc637898cfa4fa217d7258aa6be7a4ab744e1e9f1a89b7ec24f198c54b74427ac2c86fc0869e3236ba0f3c6461e42bbdd2d07949b9e12a11234a7b708c4ce1fedc8dfb74a84e17dd31bf7aec7483a256ba5f635555b434a37628c89c37bbb733e26dfba7ce9e4cdeeeb5c13ef4d744d4de5495994fb7a8c358d19506c4bc56812a46f987e9aa42b8d52ade74ee89e32c2311a25bcd8c94f9b3cf15b4bd9fba140ed728c97169846b27bde0cfa79d1027031bf62519b894c48967aea6d896f8f1e2bb0d5c1e33bc60cca2c369883bc60093368dace5eae3e155db47c23084ade4d0301a8b532d5ee9e261542c10f5d10269c7ea37de9cc09a1bbb728eae18194b04487218dc6b4530ad326a8c4d790c6619508d3b7e799d99e11db90cb62c71d32143223d74679ef51197166d460ca2b477e9efc4a5a521f4123a0676688df4608b0a559a47568044cceb6e199220538370018a318f494b3810545aa5f2656c32a311f7ced535c3296f7b54fbdbf75e4b0c3a19e37a25f45be05b504eb9c6be7489c3c7765d51a25a2c960405b1ae9e37e5521090c81c7827ee38678f663883fc5303ff58e7e0c931594d975ac3fbe71b11cd3f29cf2a59b23b7fb2a4eed1323ff5a650fccb0eb0955365351452897d6ba4d86b5eabbeb5e8ca8384b45ae912faadf3ce92eb9147c89bd334ff88d4cf1dd599e6776513d5e6899bd13bb85ae84066865910586d868b88438d047f3f3e3f0d9e9fda15340386895d5cf80d8d0aa0303468a55d285d5d419668f68435e7cd89711882420ec4a0e632a4c3f4031fc45d3f1448280f04d8140f2bf32191d6b95cd7e4ea6b9f4118b5963764948fbbce9e624382280402129aa3594053cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v426:=seal71 0xebfc7ffc6fffebffffc0f739ef49ff7bfe071 0x4000040000004000000000000000001 [] (expandW 95 0xeb289dda00deb7a815b839730e9014a3ba532386c053c70c18703bf2d27cd9794e139891614b8355b97a18fe607b98e063811d11be02e857744d5d4eda03a2f1d4249aa533464f95accb0a97ae62) (by decide +kernel)
set_option maxRecDepth 15000 in
def v427:=seal71 0xebdc7bfc6f7bebffffc0e739cf49ff7bf0041 0x104000000000004000000000000000001 [] (expandW 215 0xeb411c35fa78f457ee614b5824c625b689703150dc192fcdf1ad0366e007a756faf014307448060b60e0ca8b5c3244bca78c96623a75b58cc1ecf2773ba2bfc54f755c70e4759c21b8bb3420c9891d17bcf15d89a8c70ab2954b5793aa7d13878ca6714c9dd097064bd3b0c7408588d1a61a3eee1492e8356c7b0eafa06da6016b28b6c9b195acaa2a44d993d85f667177614b45812c50494591db4c6e3806f0b07ede3a8cde572ed03a226bc68a53326c89c2a64faf4ce2) (by decide +kernel)
set_option maxRecDepth 15000 in
def v428:=seal71 0xeb5c6bdc6f7bebffffc0e739cf49ff7be0001 0xc000000000004000000000000000001 [] (expandW 967 0x75131c6b69ed9b61d5eeb37dc83c92b3633afdd1eb6c1abec28d19f73f494d1c326c9cc40e42c584feed930876b8c6696a6502a13bb2708cc27ea5a500ed8c6b38476473e66d3cab49341ad44f133e54d1903869ed1db836ee99fdb778daf112654c9bbc79e7e63858476dd53f63141991a78b513232a777cc9a3840bd2ffb5fdc6a19c11b66d72fc87a68c28f1ae913d1551929c3bb26e624b0d4bf12b8c6996be68e9961b227754cc4698e8a36d31476c6bedf51521e50be60c1acb2a8e8210df097c5768c7ccb2a8331c50ad6d670ab55bc701b4d19e3e74c84d9ddc2b31415d69cbb78c96dae4304f1d3bb864d11ae9c097b3063ed7a740c1724d72f418d7f302b0b0b25b8491dc4d00d5ceaa4a810262db514669e2664cb995bb646235760f4a58c2dd0975054760638e9556c1c8e729a31ceab833d2810ba124674f1f2254d9949ddd98b87fecefe6734b91027768cb0e0d2be60d5c2c2adcc34f27561d8353042e3c6a68f1fdb308201dd21cfddb06c9353347c89c32dda3171c31f30635d233b741bef16dd0c7976d3ab69f6e23556e1b1a1c166b489e2a7cc9aea86ba75e3b8ce6d4c0437425c1e2316cef1c363e9ddc676a1bd6a4a6440fab4226430b68733c23d392caa09ae93367ccb59533cbb1a94c5388cc49846d7298fae25323063b97a933c751aa9cf6d53535d3c54c912a055360c41e510527a52c29cdb0969b3b701f4e5323426cf78e103e2ce2e5e84d9ec30c1f6de3a0c9d7b95654cdd2917482c67b03a5c7604b3d1da49f1da424188c347fb9090d8192fd3275043ae2468b91cd531274f51f0e4b6e9adc73a28a9492e97571d321186386f075c26d048931528e99e9319d3e65654ee918a9684a09ba981a43d6d771424e638e85eea0dc4eee296461358e0d31af1a267489b3270f95327b75e62866e8c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v429:=seal71 0xeb5c6b5c6f5aebffffc0e739cf49ff7be0001 0x4004000000004000000000000000001 [] (expandW 173 0x3ae9876c192dd1e27787893cb89a55149244309bb34ae1e8d7972f01b2b78e103a471978ab6fb0aca44d97d798baa30b0508cef1931f1ada5ee33848f3385b71cdd15b0353d11b6b899ceabcb5c3664254a5aefc4d8ba2acc2925c331bd3b4b9c9ddd347b1c3dbaec15be2bb446c88ba74f0c2678ea725c5a994b474c9c3e54cac8959f7e6207246b63a276f4c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v430:=seal71 0xfffffffffffffffffffffffffffffffffffff 0x4000000000004000000000000000001 [(v332,some r71p18),(v332,some r71p19),(v271,some r71p20),(v426,none),(v426,some r71p21),(v388,some r71p18),(v388,some r71p19),(v425,some r71p22),(v425,some r71p23),(v427,none),(v427,some r71p21),(v428,none),(v425,some r71p24),(v425,some r71p25),(v429,none)] (expandW 2593 0x1d76910eb4bfb0325ee6944f33be8fd846751da1cdefe5a9b2266f7dbed518ed0832f6dea18a73b741f5700509bade380e91a782a119aa349916bffbc1f340e3bf1dc360e514ca653073df13c4cfa0683aefff7b1fb83c62777a808aab33b15d36cdb36d8b1eac00b5e0610e9d62d4dc165c9dd18527d8408c441210b40b18898e35b4f6d922b744d6beacde41e49d9b19edea5a9f5b60d56df74588a3aaaeeaa4d959881c858041ffbb64c21d2e2990e54a68e193ba26446820a1e5ff9670ab4384566de9d0363774a79ad3e4fca94e1a3bb27662912378c4bd0e5b5e2c59d823fdda3d8b7c4f189d993b0357ea6532207d5c61b88469c95477ef84835c347d654e1dda317cc267641b6c31d9956d86b73d87563d826d6d56f1d06d715571642b0d9dd598a5be309a3bc230723c2c23bf6c228f60bbc92418906d91df7eb6c166804e5ea35213e74e86f55123172290a09443ba6337660eba367d4bb86c6c64f163147f067a11e4dd394c1b19ec1e858355e7e12a68eee15d252b72ed860d6349ae5917de64ba92b765e7d585898ec5e7bab1309665c5a112ef509872acd7cd5c3d189d087c86101b06bb030c19fcce1946043edd93854a45295f8eebc86e9e8a9d9587a1736263e618db4e33494fc46bb95351b7069b3a3a7e43c30b02734f1532474857ddd1801da0db61c353f302d0582bb834d66d697fc86c4b06e0390c3a7d467089686ac3465040b5a671ea29a78f9138775a235558d537a84f1f387778216f9c37d86f788ff184c6d65431c7dd898dba52e84fd07aba77e8dedd95548705d0efc468ce9f2a43aa635c89dae3117bb043831a39526b4877d92dba6b66d8757b0ebd260de1ec30dc35f607416932a7cd94310dc19d8c99dfb1bf31c4c42c2966d818fad831f9821f242524c2122959b44ba0c6572ed23a22c082e3a64a9dd43156d00cc11249e9883917ba8363d19e3c4ba6a1f6c1f1c94e172aa4a1a4e2de31b4c5ba4e35456d2aa076f8f4549f681f1ce31ba3ab644eaa41fd752bb9a21b2e4e2a21a908d239ca4d3f50f15229e5e94d56f3a64b03b7c8bb0131b1b969289c331256d1c4e1ba44309b8604a1ab8e1a739c63a35aa5c2b1a3e5a410d407c633b498f8c88eb9d9ac3487c7761903e6a4b9d549f2a0c2b59a9730d7aa0fa0d7d95933a44f1a30e511a2badd18efb091fb430d6f1adc3b6d9c4cd1065355c29f59caba7d3b3d8e66391ea0a15454431fa6a957a7d644cf54fa044d5a7cfaba859af9925314678a9c3351a333bc40e379344b78d6a1c4f6d84c446e8286c29cfef1b55929691bc0d4273e368052b7a779712804641cbc5762c7d463d1a83d2d72ed43e1175762962451904d571fd6ca5a58581aa3895bc771915ab6bf5c5565c56edb5e325e8e8df3cc551f3a64aabf37aa0db51ba64f16a651ea79b28d948aa5b557133a68d95327a42da2503b247dd05aaa7aa611a19ecf26713cb9989f1e98eb43149511cdd1ab7d3875633d1b466c7cd5b520fa9679d18befd644ac611b7330fd4b014125ce1350437b4cc6f4ed2e78aaae246081a36445d3a7ee526cbb6947dca925e2664f9136567dc325373130fc6267025c1b6e8c73bc6847ce813636f9d595389710ea0530ecc0f2ccf2e0b8f4258d653b631d8e047b1494c97715b1ec3ab8ea8914c3563ba01c3099e3a9c19289e364cbed791a2db5467d74972234d16b65489c2fb3d57360c64609df760da10b5f746675659d1c30a0a92d1d386c8952fab31790a729865579bc7e6dc6e6f1866ab8e99d3c6f5b434990d6499b3454bcae46936485d1ad1965dd63d46be30ae1a89fed6f8fe8f2668b5d3bbc44e146e3746af99435237dbb85195fb2eb8c893c74b5a2f5932a64311ad1f476301aa549f723461aa426bc63091a34c286c6f26d18f36c3bb3ec11b9d7ee8d58298524e38716db032ce72ba3226cc9f70a94b46224c648dd7c25834d95a470d0ee98dc700de8c0fb1ec23b9ec15b2301af8156c708b24a26cbef133854c9662e395b4c602e219df85846343fa3a78998c6a0328d4c6be74ee89e3845be25e1e2c27e74f113bb8459486ca65359364cd147aba234c392c96c7cd15f389344cd9794c842d1e9279849f492aa81fa9c3ebafdbb3eaa91e64a9c2b1778c80f3032a4029c0ee202cc0e62290fe32b0d4b3e712ad27ce13028eb686e30cf1d34648b5c7479d0ad0a7a5d459d0866a4d033b34a74a6bc6899d32c3169f65723826899ddc3cca0e65539b8c3995438aba8ab9bef2268e132e74a036a9d4459d3c5e522c4aa077436d9f3a6370b0ab4a1e89bca3577719da47879278bd674a9c3148f53e7505ee37402cd29d8b8d94055cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v431:=seal71 0xfbff6f797fe4c2f7d8f0fffbed71fff7da071 0x400000004000000c000000000000000001 [] (expandW 123 0x1d66e940b6599d21caecb649b5532a81d426c1f98095489b12e23d9f8e568684442163037116c0d8f54a8274d35d2b8029488cb88652967020acd178cc1f345344efaf88bb4a0a28a98166beecaae2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v432:=seal71 0xdbfb6f797fe4c2f7d0f0fffbed71fff75a071 0x1000004000000c000000000000000001 [] (expandW 115 0x1d68445d2cfcc0b491049406ab6274053899b89836fcc8b9c60338e80487aa0af4da9da95d0152a81915c0113a274465c5a05d80b0271eb344cc18b6a11a83296aa4de9ee88ecc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v433:=seal71 0xdbfb4e797fe4c2f7d0f0fff3ed71fff75a071 0x4000000c000400000000000001 [] (expandW 112 0xeb44587f6cf9d0b48464533554a46571ad4672980b108d1291d3ea326e95460012814ea3a7d04168804429718464462d7cd80b06b255132d64a65e4511a0249a44e4aa8886ac0a8072ae2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v434:=seal71 0xdbfb4e797fe4c2f7d0f0f7b3ed71fff75a071 0x4000400c000000000000000001 [] (expandW 110 0x1d68445d2cfcc0b491049463d5b13a024fe3a7aa5c686a991138ff2f1d0084f5425e9da95120225509d70044eab65c5ad9d80b00f8a7ac99831342a7612ba950934dd3dd1142c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v435:=seal71 0xdbfb4e797fe4c273d0f0f7b1ed71fff75a071 0x4400000c000000000000000001 [] (expandW 107 0xeb4222e967e605a4912504b89d01f765b033fcc645413019f52062ba873d3c52a24084aa13ae489d56cb8b4b3b01604e3d6689983e28a6a846a92290d0934dd705576553cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v436:=seal71 0xdafb4e797fe40273d0f0f7b1ec71fff71a071 0x4000000c001000000000000001 [] (expandW 62 0x1d68c22c3fbf98637549d119d7a80b567c4094043e41976b1d288c64f5a1f4d10b65f5a1b01604e9eb354c8c862e2d5ad4638c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v437:=seal71 0xdadb4e797fe40273d0f0d6b1ec71fff71a071 0x200004000000c000000000000000001 [] (expandW 56 0x75e52944cbc3411ac2331ad84bbb8cc71c85ab5fe60cb82c3c7120ed81366c82d10b655b2e2d51c8555eb344c8d862) (by decide +kernel)
set_option maxRecDepth 15000 in
def v438:=seal71 0xdadb4a597fe40273d0f0d6b1ec71fff71a071 0x4000000c000000000000100001 [] (expandW 62 0xeb4611608bf98637549d119d7a80b567c4094043e41976b1d288c64f5a1f4d10b65f5a1b01604e9eb354c8c862e2d5ad4638c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v439:=seal71 0xdadb4a597fe40273d0f0d6b1ec71fff41a071 0x4000100c000000000000000001 [] (expandW 62 0x3ad18f9810f1d32753052b68ff516164094238832ed64a51188b707d3442d97d686c05813a7acd518ca1889fbc600928c74c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v440:=seal71 0xdadb4a597fe40252d0f0d6b1ec71fff41a071 0x4000000c000000000000000021 [] (expandW 93 0x3ad1161fdb3e742d06476aa5210b8d6a070160688c06e254ad2a8c00e53a829f4105a216cb8c64462d5cd80b067a55118cc1889c4970191282a886aa0a941c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v441:=seal71 0xfbff7fff7fffe3fff8f8ffffef71ffffde071 0x4000000c000000000000000001 [(v431,none),(v431,some r71p1),(v432,none),(v432,some r71p1),(v433,none),(v433,some r71p1),(v434,none),(v434,some r71p1),(v435,none),(v435,some r71p1),(v436,none),(v436,some r71p1),(v437,none),(v437,some r71p1),(v438,none),(v438,some r71p1),(v439,none),(v439,some r71p1),(v440,none),(v440,some r71p1)] (expandW 947 0x756ab6ff8154f405687d0f7d0c2fe0f7e0c2ece72f8d182bf7212f1d142c8ba4d61970e97b6864adc193db488ad229c0cbc7e0277e8235b31b9f3003e0c2b639123eacd1c6aeb9101d2c0b82d10b65f5a1c94bd74e89d466c1b1a4c0d1b0c4b39a5d58d2199822b0345df38d07bf18e0cb7987bd718c6b56c99a2f354689cdca52ea0b17b971019fcf51ab65a99685737889c99410a386b1e3fb9839345b078ee68e4d16d1b7e59a44da365750153446ba8a2cc3294f7d487bc0f1cead4d089ff5b1fa6e089acfc11303d1f85e11359fc207fce0677f35954528eda91b7c9557127db06e7fd5c50fce70638143f39c9c7aad9b87cbdae2aa6038ac4b12b64ba7a4927a0f1d6ceac0751f1ff0dc46d296113605444e9ba0132a288c465a0f2e718103193c7ae3f7ddfa7e5aa10c308b4535d40a4a640503860d4b416b2e0942c92c3932e88c1e6c0d80d38a38066aa851050f4f75b6cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v442:=seal71 0xfbff6f7a6f60c273c0f0fff9ed61fff39a061 0x20000400000c000000000000000001 [] (expandW 111 0x75a01016cb3f30439fe250168ca54301682b1244d89711ecfc72743422210b1684f116c0d814e13a27192aba5488cb8b50ba22c082b345e33062e108d100e284443424d302cd7dd9549ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v443:=seal71 0xfbff6f7a6f600273c0f0fff9ec61fff39a061 0x1020000000000c000000000000000001 [] (expandW 108 0x75a01016cb3f30424f2dabb5012521802e21589104d89711e57b7c6f8a3584642192d3d60c6d4e74ae89c6136913a9119716b67a22c082a2f5933062e754235c6844de9ee88acc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v444:=seal71 0xfbff4e7a6f600273c0f0fff9ec61fff39a061 0x400020000000000c000000000000000001 [] (expandW 105 0x3ad09226c4b88f67e39d21a1110858cd614e49a64194a4465c5a79a5f6aa05c5964128732180b0d9b1c43aa986e22d81d08c004f51b2660f8a29aa11a1110d0934c0b35f76553cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v445:=seal71 0xdbfb4e7a6f600273c0f0fff9ec61fff31a061 0x20000000000c000400000000000001 [] (expandW 103 0xeb467ce8f3b1a102e4deabe94b742a2d05605ad8464462d51889280a541834251ed4848287b0b5f5831a932d81d0017420aad132db5f012440024b88c44a17550b547242fd00e555ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v446:=seal71 0xdbfb4e7a6f600273c0f0f7b1ec61fff31a061 0x20000000100c000000000000000001 [] (expandW 61 0x3ad18f983ce0b04ac9b3a66d01f561d435a6709ab65da0627a768d35265b03a22c0927aad918ca188080576507a28dcd02c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v447:=seal71 0xdbfb4e7a6f600252c0f0f7b1ec61fff31a061 0x20000000000c001000000000000001 [] (expandW 65 0x1d68c4a0816c1b6ff30a30587f7546a28750e2821d3378c9eb035809b364d63f252bb6aa2a4cbeb83a22fe229eb354c8c862e2d5ad9b0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v448:=seal71 0xdadb4e7a6f600252c0f0d6b1ec61fff31a061 0x20000000000c000000000000100001 [] (expandW 65 0xeb4625040b60db705822fe6147546a28750e2821d3378c9eb035809b364d63f252bb6aa2a4cbeb83a22fe229eb354c8c862e2d5ad9b0c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v449:=seal71 0xdadb4e7a6f600252c0f0d6b1ec61fff01a061 0x20000000000c000000000000000021 [] (expandW 92 0x75a33e7479d8d081726ac405ba1516d9605ad8c88c5a2310cf94a830689bd4212084ecd7d60c6a4cb6074005d082ab44632a1144cea024ba92910285aa39197e941e2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v450:=seal71 0xfbff7fff6f7be3fff8f8ffffef71ffffde071 0x20000000000c000000000000000001 [(v441,some r71p12),(v441,some r71p13),(v442,none),(v442,some r71p1),(v443,none),(v443,some r71p1),(v444,none),(v444,some r71p1),(v445,none),(v445,some r71p1),(v446,none),(v446,some r71p1),(v447,none),(v447,some r71p1),(v448,none),(v448,some r71p1),(v449,none),(v449,some r71p1)] (expandW 689 0x751a1743ba12c75e92cede413d35b8c0eb296cda34d6b7cd50c41da42ffb8c29c68dd39481b1aeeb7419fe60ddd4e1e5fa356d9e815db4e094aaa899431337d0566f19e39d2690cb9064f6d223c00efd046b66373e60bd8446e6c181d0db1da4431268e6b1e0caa4cbeb83e13a8cd83a091868d86259b5c86473fea2f35469dba312dea698bdcb88aefa9ea356cb532d0ae6b4bab03219cd2f6c692b671c5fcc811385a079624889c2d22f7fa50b2f0b12b94aabea4fb40255cd446232d06f1e3026490afa88bdf4583190bdf45938f55b3210ac5311323732e14a16d4b0f92e9e2493d4517f75c42b59ee3c776442b59f2307e3685974587ac94f7490f6128ec9236e9abef9c6dc58d2d0adfe8a4ee0c9c78a577ce7c521b47babbe73bdd32e2508630c525d4eb15d0501a272964d661132ea8c61183cdb13ab06be20b0aa85daa109052822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v451:=seal71 0xebfd6f786f60c2f7c0f8fff9ed61fff3da061 0x400000000000000c800000000000000001 [] (expandW 112 0x1d68485d3fbcecbb61b40590c1f9fa35489b12e23d9f8e508684442163037116c0d8f24a8274d325c014a4465c5a4582ce041593345e83171c502c54c97c14515302cd7dd9549ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v452:=seal71 0xcbf96f786f60c2f7c0f8fff9ed61fff35a061 0x1000000000000c800000000000000001 [] (expandW 103 0x1d68445d3fbf98169223b5309b11e27a4c33fd49aa1bf978e947a8a1702f4ea4a85757184eb8022744e88cb8b573b22cd132f418b6a11a83296aa4de9ee88ecc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v453:=seal71 0xcbf94e786f60c2f7c0f8fff1ed61fff35a061 0xc800400000000000001 [] (expandW 100 0x75a22c096cf9d0b484ebb50d115f6d42f2ae175445c553a211a0a5028b4ef4105a58429718464462d3cd91568996da1b22001234048c44a17550b547242fd00e555ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v454:=seal71 0xcbf94e786f60c2f7c0f8f7b1ed61fff35a061 0x400000c800000000000000001 [] (expandW 98 0xeb4222e9fdfcc0b49226c4b88f5bb2d809fe1424e3e65528f914b69e9da951227184eb8022755b2e2d2cec8b345e33062135423422210a18a9bae0aaecaa22c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v455:=seal71 0xcad94a586f600273c0f8d6b1ec61fff01a061 0xc800000000000000021 [] (expandW 82 0xeb4253e6c2d0e8a62a06bed9fc94f65c53fc57c14d00a8b16f4105a932e319118b473632ad118cc18a92a0125c460a510285aa39197e94162c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v456:=seal71 0xebfd7ffd6f7be3fff8f8ffffef71ffffde071 0xc800000000000000001 [(v451,none),(v451,some r71p1),(v452,none),(v452,some r71p1),(v453,none),(v453,some r71p1),(v454,none),(v454,some r71p1),(v441,some r71p12),(v441,some r71p13),(v455,none),(v455,some r71p1)] (expandW 971 0xea342e87742584e1db851d7a4c1eb7c3d1be01ad06154792a83bf72821abdb1a2a70635dd6e833fcc39bdd39481f9d980e31b1906f42b355ea3dd54cd8f9468d4adcd2686973c289e95fa9e972707d2baffe2a84fe5563c6ecb6cc3da47cedd2017f55ea464dea47d43d2117f65ea464c8f03dbe8235b31b9f3003e0c2b61b63b4a2be9304fa965a0c846c9eb0e89d46687554763f0d86259d1823025c1819136f4d3acb39c10c22efb0e4b66d3a2e8d63421fa3aa6d1ac25dbc67574611604bf986375412a86fc28b567c4094238832eda43be7ae0fa3f7d706c13d66a99190c5c66745b378c19b5c6339ff5179aa344e6e52974c5ee5c4417d544994d4cb42b98755074ad0231088b28205bb390dc655ab66e1b185df9a975544baac59a8b0aed02c29e8c0f545a04d981c1a074fbca1d23e9a932ad976e1b21eab64632862a015d941905360acd02cf1e42378b1a5058feeb0fd35c44e17711b7647e16844e17a17bed064596d2cf330ca51df5236c529eda90f7c9557127d68e9ff4e103fd9c18bc40ff6778bdfea03cb22c4ad92e9e9249e94f9d3623119683c69c74f8a4ce0e9c78c577ce7c621b47cabbe73be532e2508630c50622881d05033aac2f32e0942c92c3132e88c1e6c0d80d38a304be20b02a9890508482945cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v457:=seal71 0xebfd7ffd6b5ae3bde8c0ef7a0e71bdef82071 0x10000000000c000000000000002001 [] (expandW 106 0x3ad093b3ee6c28621feec1a1bd3e3b7e72f671583405a7cf0bce5ece4e196b453e288c230dd4c881018e4c54b4855536862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v458:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a0e71bdef82071 0xc000000010000002001 [] (expandW 103 0x75a12174db9b09f826cc772cedc8343767c76f4e5ece290680acf9e169cbd9c9c32d68a745118462c40644080c7004e7bfea6d09ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v459:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a0e01bdef82071 0xc000000200000002001 [] (expandW 100 0x1d68485d2622b8cedd31196c8f72ced583435a7c769c54db106ace1d06807cf9e0c8a822306ace4e196b4526288c21c40ea040604263aa8e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v460:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a0001bdef82071 0xc000000000000402001 [] (expandW 97 0x1d68485d36e6c26609b25dcb3b5a0d0d79f1c1c7b6a0d458841a0233e780388a41a8b270c62a8c1888c231697544080c70049019b43cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v461:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a0001ad6b82071 0x2000000c000000000000002001 [] (expandW 94 0x75a12174d829ba4ac1363bb9676941a1a73e3838f04db350b0d83403a7cf0071016dc859385f15460c446118b13904f570049019b45cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v462:=seal71 0xe33c673c6318e3bde8c0ef7a0001ad6b82071 0xc000000000000802001 [] (expandW 85 0xeb4242e91315c676e43f58a02309dcb839106ad95147071e09b668160906854f9e00e202db80b2709e2a8c188834080c084908c4cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v463:=seal71 0xebfd7ffd6b5ae3bde8c0ef7a2e71bdef80071 0x10000000000c000002000000000001 [] (expandW 106 0x3ad093b3ee6c28621feec1a1bd3e3b7e72f671583405a7cf0bce5ece4e196b453e288c230dd4c881018e4c54b4855536862c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v464:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a2e71bdef80071 0xc000002010000000001 [] (expandW 103 0x75a12174db9b09f826cc772cedc8343767c76f4e5ece290680acf9e169cbd9c9c32d68a745118462c40644080c7004e7bfea6d09ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v465:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a2e01bdef80071 0xc000002200000000001 [] (expandW 100 0x1d68485d2622b8cedd31196c8f72ced583435a7c769c54db106ace1d06807cf9e0c8a822306ace4e196b4526288c21c40ea040604263aa8e8c2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v466:=seal71 0xe3fc7ffc6b5ae3bde8c0ef7a2001bdef80071 0x2000000c000002000000000001 [] (expandW 97 0x1d68485d360a6e93104d91ee59dab0686b4f8e0e3db306a2c3e0d0109f3c01c44e0d459386115460c446118b13908f57004c855536822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v467:=seal71 0xe3fc7ffc6318e3bde8c0ef7a2001bdef80071 0xc000002000000400001 [] (expandW 94 0xeb4242e9b73612d04d8fee59da706adab147071ed8836161d068a4f9e00e22706c2c9c308aa30622308c589c881018e00920336822c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v468:=seal71 0xe3fc7ffc6318e3bde8c0ef7a2001ad6b80071 0xc000002000000800001 [] (expandW 91 0xeb4242e91f15c676e8f8cb623b9676641ab67451c1c7826d9a058441a1d3e7803880b6e02c9c2b8aa30622308710681018109211882c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v469:=seal71 0xebfd7ffd6f7be3fbd8c0f7bdcf71ffffdc071 0x840000000000c000000000000000001 [] (expandW 124 0x3ad02174b3f304244de5384a4c0ca033ae41589104d89711e5765cc97c9d1ac84325a1ec192ca23004489118d12843d9716b67a22c08213c74eec18a51fe8a333a984a325455573219c9981460d0dac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v470:=seal71 0xebf97ff96f7be3fbd8c0f7bdcf71ffffdc071 0x800000200000c000000000000000001 [] (expandW 118 0x3ad088ba59f981692209b12e66521f7e3a03fe60129464343a0d08d9f075c3de85d500224488c06255087b2e2d6cec858138278e9dd8314a3fd146275317a95455573219c9981460d15ac) (by decide +kernel)
set_option maxRecDepth 15000 in
def v471:=seal71 0xcaf95ef96f7b037ad0c0d6b5ce71fffe1c071 0x4800000000000c000000000000000001 [] (expandW 85 0x75e3106dba01cce5e0790c47594c481f264ee9481345ed355a8c46245831d1862f25d4d93cce22cef80b504094751a4b1b5b340da628f4e11844ac89aaf69a3c5a8cb31340c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v472:=seal71 0xebfd7ffd6f7be3fff8c0f7bdcf71ffffdc071 0x800000000000c000000000000000001 [(v441,some r71p11),(v441,some r71p12),(v469,none),(v469,some r71p21),(v470,none),(v470,some r71p21),(v471,none),(v471,some r71p21)] (expandW 1239 0x3ad374ad096d93ea4ee07b18e88db9ea158a22d95f6d0b1539572252b8f4d2c5285b83a71027d546a3a43bf563500f00d4edfe55256db55ac3b0654665312cba822ae75b79341c6e5db07c109b3543a7c37133b315254a4a1af6a995aaa8c1678e344182cf05a4230c70c09b6751039376b66818b8a3d39cb00d431156898d698d3b0daedd9425d966841931236988106bb7d5a3b220c10eca83257cc39b56e5da07269c76910c49238622c1a862972764f440340a233233ca7f43159ee3c5f3c1bff6de820dbf6ef9dbff2802a0300fefde14966d48a77a3b788b6064b2989a79fe5a6840e8ce6005b7cb983071c2e8daa335a315184b7265ba5368b0bde2edd33780b4ee1198918e1cce3870ea3480898d271426c99450cb3151b5467574013478bd046b8f6a1a18416e43de756d69154ed5048c2089b6115184a9fa26445d15f8306321d7d3dd0969cf238dea55218aed6122b8f2659ee31a38e612ab1c2846504a46bf51d3c691a927e432dea3ec268b045f3aefb5cefb768f3be23c81bc781f122df45e7aefb59ef9ed39efaecf0d33bb9ee5ff86876b38357ce13e597aa89a3ba6719433c6fb489e36775ee75bfdda2c1abff72f82776ad9d2f711a8c495f606ee991345ef61359c0e68b0a1d75bbf677b30cd96f9a195eaa2246dd3346256cb1f097ace9dde286bfef9841f53872e8b039ace143cbb6805a7ba7298399a1357774b43571a31536d7201cfd64cb5ab45ed652bf357f016a0ae3e5f32acf328cf42b98cd7190278dfbed3bbd51a241f5fc0568a2f7486589a3574f16f2ba174f2ee3f9f0d439f71ee8d8623d9f1df10adcac08d6ba3c6d7478e7be451964f2adff1fe60dd9e92bc9e97dd1ed0dc359afa4894ce561e43192d6fe5d9ebf808a4cfac9d411486a9232aabdbad0a3b819a6469dda2f35aad51a51c01b59e244256e38519568e96aba5f4b8b4c642f921ee25ddb25874918e1236c92e6e4cba) (by decide +kernel)
set_option maxRecDepth 15000 in
def v473:=seal71 0xe37c6f786f60c2f7c0c0f7bdc201fff398061 0x400c000040200000000001 [] (expandW 91 0xeb459c2872489b12e23d2fcb580a0d610940a216dea0904e89c613ae0089178b50b612174245932f5183173a202454c57d4226904f1080e7ea2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v474:=seal71 0xe37c6f786f60c273c0c0f7bdc201fff398061 0x1000000000000c000040200000000001 [] (expandW 89 0xeb459c28724bb5309b11e8c8266ff2df57ef6bc7477a54b9a7a82413a27184eb92245e2d02d8485d09164cbd460c5cea846a0ca844de9ee88ecc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v475:=seal71 0xe37c4e786f60c273c0c0f7bdc201fff398061 0x400000c000040200000000001 [] (expandW 87 0xeb459c2872489b12e23d2fcb5bf28d610940a216dea091227184eb92245e2d7cd8485d09164cbd460c5cea846844434226904f1080e7e22c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v476:=seal71 0xe37c4e786f600273c0c0f7bdc201fff398061 0x400000000000000c000040200000000001 [] (expandW 89 0xeb4242e943f7f1b2aeea09244d89711e4fc707cafd110853606e22d81b208ce5320c92f168e60b386c55932f518316d42342221a1134827884073f5cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v477:=seal71 0xe33c67386720c2f7c0c0f7bdc001ce7b98061 0x800000000000000c000040000000800001 [] (expandW 86 0x1d68485d2cf6a230c25dd411a0dc478027d110484a44421ba38cc6d81b2d94c8e11615211b6a67059c322aab5933effba09101cbe02214e30b44ac2c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v478:=seal71 0xa33467386720c2f7c0c0f7bdc001ce7b98061 0x40c000040000000800001 [] (expandW 80 0x1d68b38591a0dc478167cae369ea256a792fa88737ad65308ce11623540a236d02d90b999aaab5933affba09101abe9d257185a251cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v479:=seal71 0xa33467386720c2f700c0f7bdc001ce7b98061 0x100000000c000040000000800001 [] (expandW 78 0x3ad1670b2340d7118442013e571b8f512b53b57d41b8dbd3b29846708b11aa0536d7cd90b949aaab59326ff8693266d0a71894102c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v480:=seal71 0xa33467384620c2f700c0f7bdc001ce7b98061 0x80000000000c000040000000800001 [] (expandW 76 0x3ad1670b2341b88f00cf95f8d6212b53b97d4439bd4b2984673623540a6da79b2172f3555935665ff753301a953a4ae30b44a82c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v481:=seal71 0xeb7d6f7d6f7be3fff8c0f7bdcf71ffffdc071 0xc000040000000000001 [(v473,none),(v473,some r71p1),(v474,none),(v474,some r71p1),(v475,none),(v475,some r71p1),(v476,none),(v476,some r71p1),(v477,none),(v477,some r71p1),(v478,none),(v478,some r71p1),(v479,none),(v479,some r71p1),(v480,none),(v480,some r71p1)] (expandW 1679 0x3ab7997f3ade65fd6ca20aee1661b1aa661acdf167def9966a18cb37c2db4c65e80cfa9753634908918c953f46d367d3542d8a0d19abc8625d26f8c665780d4c047f451ab98dc8ed2120c431a382d04b81d431047d86cc30085ee2f555b326a646c314cfaecb7c9b2e16be7c9fd064e3ed2b1d6970e06483cd296c690b72922fa911c1a2f930ae9be3134cc735514e460e76cbac8f116c0c085a246235d87341f549d571d346259c18e8c0a723506dc1f0f860dd9187369ae5e031ac90ba1931c33502a836382cd5f12b8f24f9e95ee9598b664b313b32bd32312cf275aa882874967c6f556ba64312cd97578b57a434a145b2130dff6c84c37f9b013e336655788d7a1e1a643caaa0df5eb42efa877f9f35ab2b3c461709bfc5556b2e230bbe230600ed032a0cb50655ed506fa5b7d211d1ad1ab22b8a10a160ca9f91463533eeab3a5e1d8a6aea9117433668c8ea2842c30604fca53d952ff124d54552a5cbf7258ef8238ffdb7a2fd93b98438fd5b330460b3db836359c00f9d6da32f4615b178816c1c86e2d7360ddbe100396b3af3df7b91c51be61e3b27c5751b7f2a29ebcf7c8b50c51b6b0f1df6b2b1c360aea3780578f5ee5fbd5ef3fa266bdc6469aefca08d30d46f8b361180679545ad329a06756f4098d3f555d26f25fa0ccfd736b65312436d2cd88b0232cd533446438c7c336820a86b56c99a2f354689297423f12721eab65a99a2d0ae7ae934ada4c29cb7fd046ae14a16d4b0f929ee243db25d3d249384a3b248dba32e88c1e6c0d80d388834092b4d699e7a6a19ecabdb2673468eaae67a211b38d57af46934269f5c8659e3a5e6b54697446a3b25842e8d6af17b4baaf50b80c0a71f9f4e2267a7165ffcce3f553889f138b2fe0de82302ec5e7ae3d41c319d1971233bc5a027d54ac70101f0faa33578caf50c5c6425086ea45526597a11610d8395b8890e1a9a3125094c4b4b41e6e9d38e0219daa31a6b678cb4a18a0ad44880eab95261970c2ff766b30d09613261630ef9de178eecbe42135e109acf784368e55f110139d09acee75f0cf418a251951540a42d0dc4a7eaa41408acbf612d61edcd75b12e299c29474c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v482:=seal71 0xe31c63186720c2f7c0c0e739c201ce739c061 0x800000000000000c000000200000004001 [] (expandW 81 0x1d68485d2cf6a230c25dd41b88f471b0484a44421431c6636c0d92ca64708b0a908db53382ce151555ac99b7fc34880d5f05bfcb44a42c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v483:=seal71 0xa31463186720c2f7c0c0e739c201ce739c061 0x40c000000200000004001 [] (expandW 75 0x1d68b3859b88f2bb2e9ea256a782fa8858f56ca6119c22c46a81446da05b2172f35556b2665ff0d220317d46dd4b44a82c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v484:=seal71 0xa31463186720c2f700c0e739c201ce739c061 0x80000000000c000000200000004001 [] (expandW 73 0x75a2ce166e23caecba7a895a9dcbea2163d4b29846708b11aa0536d7cd90b969aaab5932eff889018bea36ea5a256cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v485:=seal71 0xa31463006720c2f700c0e739c201ce739c061 0x100000000c000000200000004001 [] (expandW 71 0x3ad1670b37118442aecba7a895a9d4bea0dccde9194c2488b11aa0536d3cd90b929aaab5931eff88b266d7754a08cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v486:=seal71 0xe31c63186720c2f7c0c0e739c001ce7b9c061 0x800000000000000c000000000000804001 [] (expandW 81 0x1d68485d2cf6a230c25dd41b88f471b0484a44421431c6636c0d92ca64708b0a908db53382ce151555ac99b7fc34880d5f05bfcb44a42c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v487:=seal71 0xa31463186720c2f7c0c0e739c001ce7b9c061 0x40c000000000000804001 [] (expandW 75 0x1d68b3859b88f2bb2e9ea256a782fa8858f56ca6119c22c46a81446da05b2172f35556b2665ff0d220317d46dd4b44a82c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v488:=seal71 0xa31463186720c2f700c0e739c001ce7b9c061 0x100000000c000000000000804001 [] (expandW 73 0x75a2ce166e2308855d978f512b53b17d41b99bd3329846708b11aa0536d7cd90b939aaab59322ff8693266d7754a0ccc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v489:=seal71 0xa31463184620c2f700c0e739c001ce7b9c061 0x80000000000c000000000000804001 [] (expandW 71 0x75a2ce166e23caf6fac4256a762fa8858f4eca6119cd88d5029b69e6c85cacd555ac9957fc4580c4aa36ea5a252cc) (by decide +kernel)
set_option maxRecDepth 15000 in
def v490:=seal71 0xeb5d6b5d6f7be3fff8c0e739cf71ffffdc071 0xc000000000000004001 [(v482,none),(v482,some r71p1),(v483,none),(v483,some r71p1),(v484,none),(v484,some r71p1),(v485,none),(v485,some r71p1),(v486,none),(v486,some r71p1),(v487,none),(v487,some r71p1),(v488,none),(v488,some r71p1),(v489,none),(v489,some r71p1)] (expandW 1469 0x750b2a3fbc951ffd11580353f6960a18ca18a67132c7f064e3ed2b1d6970e06483cd296c690b72922fa132f7e9be3137c20bf9df082feb621a98da7e8a35739726b0bad9b8f0e0b412e0744c34dbc336f89ca192a90cd4ce18a679461361a1cbd46c359be2cd98600cb3546326ca16daa32f6509b1a48450fc2a86340d54db4b3642c09eff35790c44d875657ae934adae519093e823570a5c3b5241f9271e2563b252dd242d849164911c1a3d1183cd81b01a712b9424ad35a6799ebc6f5ed99ea77de95e8cd08767a89bd55acf5e5f1aad5e96918422da4eb6d0a720d065e4dc301f8aed31b9ea35db6aeb8da3b484830cf3541b9c172aa62416f0c0bdfd55dd55d5cb398556cb50f2b4f192cc4b3831d1814ecefb2723506dc1f0f860dd91873731f943f19cb0a49c799ab8d506c7059c70024e504b716b56c997af65a5662d98a9facf1aa35e9f44d8d34a6440c6bc307d2303293801999be0189ab266a8f7ebda3153d4ca1f51fd578d91b4c9e572ab980d60e555535cbc0717a70584adb4062e55802861f2a8c44c3a3007681950668b52b8aaa0df4b6fa423a35a3541957a2142c1953f228c6b44c9dc5597820a6aea9117433668f193da442c30604e126d7fda126d7f9bd3504ffacbc673468eaae67a211b38d5bdad534269f5c8671b3a5ad578697446a3b25842e8d6af1d233d21082d090ba103c9b091f2e09237dfc8a1b2f8b0f4a1f9fcaf4a1e4fe650fcfe5a4a1e4e0e840a9e4c281930ad0a9ce3e8af90ac77550d85f550da5097c464f5190d85d197c33d06282b9aa81485a28c5147515d05020da2ae12cc2f41183e89af1ea0a19ed1971233bc5a021d54ac701703aa33578de8755c6425094edc95d32cbd08b0aa17bc44850f8d189284a625a5a0f374e9c701340c69ad9e3a6486282b51233ac14ae9866e6bad89714ce3a04c) (by decide +kernel)
set_option maxRecDepth 15000 in
def v491:=seal71 0xfffffffffffffffffffffffffffffffffffff 0xc000000000000000001 [(v271,some r71p8),(v271,some r71p9),(v271,some r71p10),(v441,none),(v441,some r71p3),(v441,some r71p4),(v450,none),(v450,some r71p3),(v450,some r71p4),(v456,none),(v456,some r71p3),(v456,some r71p4),(v457,none),(v457,some r71p3),(v457,some r71p4),(v458,none),(v458,some r71p3),(v458,some r71p4),(v459,none),(v459,some r71p3),(v459,some r71p4),(v460,none),(v460,some r71p3),(v460,some r71p4),(v461,none),(v461,some r71p3),(v461,some r71p4),(v462,none),(v462,some r71p3),(v462,some r71p4),(v463,none),(v463,some r71p3),(v463,some r71p4),(v464,none),(v464,some r71p3),(v464,some r71p4),(v465,none),(v465,some r71p3),(v465,some r71p4),(v466,none),(v466,some r71p3),(v466,some r71p4),(v467,none),(v467,some r71p3),(v467,some r71p4),(v468,none),(v468,some r71p3),(v468,some r71p4),(v285,some r71p8),(v285,some r71p9),(v285,some r71p10),(v472,none),(v472,some r71p4),(v472,some r71p3),(v481,none),(v481,some r71p3),(v481,some r71p4),(v430,some r71p26),(v430,some r71p27),(v430,some r71p28),(v490,none),(v490,some r71p3),(v490,some r71p4),(v425,some r71p29),(v425,some r71p30),(v425,some r71p31),(v278,some r71p8),(v278,some r71p9),(v278,some r71p10)] (expandW 862 0x1d56b93535cb835ca3ab910ed5cbfbaae4bd9572433394119cb6fd92cdf6453decbc7cae4d5a572fd6b26b564732b269f2ca274b2aae2c9f7a72abce517e281359f49a5f8004e8c01cb69c00cbfeb3e3fe32bace2fd60aeb226d390e85916f99269ecbb5ccb36cca899950f53900e5396f7a64d3dd9055d9799d959532323b2a9f6cbe6db283add9247f076cf1e16459321d2d916e6c93561f3014c235193d2eb507cb10634aa524e2b4d638344850dbb043bf3368d9c7060cb398c068e1503849cd060f19d6d14dd3047d245b716600e5b4e0035fc4ed7219466f74c37d40a50c74399c70e41a650eed0470ce2d4ccaf6fcad9b54ca6bc68ded37d46093ca9e381e30d9b195bbb708da833c5aca8dee18aa7e4518678e9a325321be3c2c1bba14f4f3459d0f66a4d033b34c34a6bc4cca8e9c3104e26543f1900ec65bda6cbb68cb35e95123269dd20b865e4e9594323306553da5f35a506064a3b16bae386830f951128d72a0567db41c7edae62d34beb1a4f5ca575f52058a486d4b47e49878940ec91f7493cc24064948f3bceb89d746034e2241211a0ea5755d13546b280aa2c) (by decide +kernel)
def blocks21 : List (RealBlock 2 true static21) := [v0]
def blocks30 : List (RealBlock 3 false static30) := [v1]
def blocks31 : List (RealBlock 3 true static31) := [v2]
def blocks40 : List (RealBlock 4 false static40) := [v3]
def blocks41 : List (RealBlock 4 true static41) := [v4]
def blocks50 : List (RealBlock 5 false static50) := [v5]
def blocks51 : List (RealBlock 5 true static51) := [v6]
def blocks60 : List (RealBlock 6 false static60) := [v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31]
def orbit60:=words6 100 (expandW 600 0x75d74993d8fcf1c71f27c8e32792ff3dc71f27f8e3e7e4c9fa7f3ee3cc76ffe7e4c9ee7f7bcd805f1f8cf1c64f25fcfb8e3e4f3dc7af9327b1fd6e4efa1593f4ea3ed1901bebe86d93f8feebe6c2efa325b6751f78ea1abcb)
def blocks61 : List (RealBlock 6 true static61) := [v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83]
def orbit61:=words6 400 (expandW 2400 0x3aabd2efe6c07e533217b1c4e5b8f9f93adc5ff4cf8c9ecb29f7601bbd71f26374bbfaccf27ae939613e7e4eb657fff19667db0d3deb8e93e8856a7349cb09fb3df3b9f1d6f2fcdb8ffe71c7c9d689a3cd77f038935ef1cb09fb7dfe78dade5f85565def36017c7c9ea30afeaf1eba4e584f9f93ad95fb604c5af1c7499228ff8afdfe7e4eb717fec15d8cfbf7d657f579b3fabcffd5e7ff7dc9af42ba9b3e175bd72c15e561b8036e7d692ff9f15990fde88b5b3e16df51f8f6ce4d7a15d987e8537ae3f1cb09be8af4b31c4eb717e4e62b56e1fa3ae1e44c0c856e78d2abd7afc72c07e0d82f456dcfad95fce02b8f936c057fa751f6b5960df5f436f9ec7f5a2bf0f3dfbea1fd5eec137e97a27b5fb61b7f44d6f8d377ea584eebe6c2efa325b6751f7a3ade5f90eb0dc1db73c86d8af4f5e3a817a29ee791db1abcb)
def blocks70 : List (RealBlock 7 false static70) := [v87,v88,v89,v94,v99,v100,v101,v106,v109,v110,v111,v116,v123,v124,v131,v132,v141,v142,v149,v158,v167,v168,v181,v182,v195,v229]
def orbit70:=words6 225 (expandW 1350 0x7596138be17b2766dc64fc9f3f4fefaf193d9797f3677df1f8c8671cd5e327f1d6f193f8f9e4bf16acb07cec287c7c993ce38ebc75bc66d9327f1f3f4fefaf18b5e38e93a6a26967266d9327f1f3f4fe31b2d3bebf0e3f1f276578cfcf193f8eb78c9fc7cf25f855e38c7c71d261542b3339327e4f9fa7ec6726e8f8f3cfaff9e7ff960ac1ef85ec97ebb2edb85ed4ff3d97ffb0bd807a3a7ef0b820dc7e36f3c66c260cff36f25e6c274bef9b7a9f8fc7cfd3f447c7aecbbde6f885f1f8e318980be75119e622b27ce4dcaf9e4bfe8e4e3e4cf027401fafa27dd1d29febd34eb27fdfe7e9ffb7dfcf057499f36773f474c3ceb9f68d9fa7097da3a25fd7dd1d40df5e24dbe799fbd5d3f)
def blocks71 : List (RealBlock 7 true static71) := [v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v240,v241,v242,v243,v244,v245,v246,v247,v248,v249,v250,v251,v252,v253,v254,v255,v256,v257,v264,v271,v278,v285,v291,v298,v308,v317,v325,v332,v342,v351,v358,v365,v372,v381,v388,v396,v403,v410,v417,v425,v430,v491]
def orbit71:=words6 729 (expandW 4374 0x3aafaffcffbea4e7d6ff0f2cbe3899f997c3c99f0f0985d61badedd1af78eb42bd3c375b3be8da57e34bfc7cf1300dc375b1b7ae8530dd6fedeb8f9336dff9ffa9bf27ae933f1df8b35ebd616d8afb06f471f8d7bc75a27b78afb16f1c4cda57f2bbedf15f6f3aecb75c578265eb8e367015e8ef499fb8f3d15df7ddbc1bd1b0a6678dec7135ef1823fddbc5bf55b933695fcb71caefe3f66594fbbe21bf3f8eb44f2f7fcffeaac9d68de7a130f6c17db4fa327a4d7a15d6857ad82fb23fd1b26feae996e417db7b7ae81b82f076b7ae3a4e4c857cf5930fefdb7b4fa3e4ae327f1a5949af42ba6f7edbc8ff6d099b26fcb1f1d5d32ccfb7c74f7ae3e4f3193081f8d1ab475bc7c34f7d7a15d68568ff14dabafc79f5c66d6bf5ee4eaeb8e3e4d7a27b15f3fd966939f09afcf8c1ef85ec97cb71af5976dc2f6a7efa07f5a9336b5fd5c65fec2f601e8e9fbc2e08371f27ad42b5f9e4c19fe6de4be8d66634fc274bef9b7a9f5e89d6a4d7a8575a34dad7fb644f9e09def37c42f8f93ab21580be75119af44d4e7f7e84f9c9b95d6f1af44eb7ef9b26fd718577b38e3a4c51857401fafa27daf44e94ff5e9a75fb05683363fadfbe6d2bf3f01f9257df299ccffcb9bdffcb9fff973fff2e7ffe7b273ec9826f14699bd67e0aeccbe35f6f5d3d797e6badeb5e856fa3b8c03b9f47dc77981b73cdb97f5b15f0f217cb1aa2ccbd529f2fcd6df51f8e3664e7d9302dcc9d337ae3f19fb8e87acf9d7dbd61e13a9b3fc6eb7ad7bc741986e700faecbcac37e20db9e6cebf0f915b2a99e3fbd316b67f8db7f544fbae4c0b7eece2ddebd7e3caa07f9bc3f74755987c494deb8fc6bde3a21e2bdd1d4fa2b89b31c4cda57fe640fd8adc3e25d7db2279e7274f3ed9c8fbd75bc742df8dd1d4e7889aaf593f8e1cd1fa5e0bdd1d40d82e255b73cd937f48c0fe3e4dd1e4e933e6cee7d7a274c3ceba3abf4e12fb2c2744bfafba3a81bebc49b75ba7e6dabfff11fe780fe954375a07ea7dc74ddc5782e7a655eef8a6fd1fb8e9a782f075be99b5fb7c76fe99adf113bbf4bde3059f7cdad7f433c779a3a8eb0df8bb6e7b0db15c4faf1d40b8953dcf7ab93)
end PEqualNP.Outside.L_lib_30706_aux

namespace PEqualNP.Outside.L_lib_30706_aux

theorem small21 {S : Finset ℕ} (h : Candidate (buildEngine 2 true) S)
    (hr : Realized 2 true S) (h0 : 0∈S) : False :=
  finishSmall tableEq21 v0 rfl rfl h hr h0

theorem small30 {S : Finset ℕ} (h : Candidate (buildEngine 3 false) S)
    (hr : Realized 3 false S) (h0 : 0∈S) : False :=
  finishSmall tableEq30 v1 rfl rfl h hr h0

theorem small31 {S : Finset ℕ} (h : Candidate (buildEngine 3 true) S)
    (hr : Realized 3 true S) (h0 : 0∈S) : False :=
  finishSmall tableEq31 v2 rfl rfl h hr h0

theorem small40 {S : Finset ℕ} (h : Candidate (buildEngine 4 false) S)
    (hr : Realized 4 false S) (h0 : 0∈S) : False :=
  finishSmall tableEq40 v3 rfl rfl h hr h0

theorem small41 {S : Finset ℕ} (h : Candidate (buildEngine 4 true) S)
    (hr : Realized 4 true S) (h0 : 0∈S) : False :=
  finishSmall tableEq41 v4 rfl rfl h hr h0

theorem small50 {S : Finset ℕ} (h : Candidate (buildEngine 5 false) S)
    (hr : Realized 5 false S) (h0 : 0∈S) : False :=
  finishSmall tableEq50 v5 rfl rfl h hr h0

theorem small51 {S : Finset ℕ} (h : Candidate (buildEngine 5 true) S)
    (hr : Realized 5 true S) (h0 : 0∈S) : False :=
  finishSmall tableEq51 v6 rfl rfl h hr h0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem orbitEq60 : orbitCheck 6 false (blocks60.map RealBlock.lower) orbit60=true :=
  by decide +kernel

theorem upperEq60 : (blocks60.all fun b=>b.upper==2^static60.cols-1)=true :=
  by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem orbitEq61 : orbitCheck 6 true (blocks61.map RealBlock.lower) orbit61=true :=
  by decide +kernel

theorem upperEq61 : (blocks61.all fun b=>b.upper==2^static61.cols-1)=true :=
  by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem orbitEq70 : orbitCheck 7 false (blocks70.map RealBlock.lower) orbit70=true :=
  by decide +kernel

theorem upperEq70 : (blocks70.all fun b=>b.upper==2^static70.cols-1)=true :=
  by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem orbitEq71 : orbitCheck 7 true (blocks71.map RealBlock.lower) orbit71=true :=
  by decide +kernel

theorem upperEq71 : (blocks71.all fun b=>b.upper==2^static71.cols-1)=true :=
  by decide +kernel

end PEqualNP.Outside.L_lib_30706_aux

open PEqualNP.Outside.L_lib_30706_aux in
theorem PEqualNP.Outside.L_lib_30706 : ¬ (∃ (n m : ℕ) (Cl : List (List ℕ)) (GA : List ℕ) (Q : List (List (List ℕ))),
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let val : ℕ → ℕ → Bool := fun A l => (A.testBit (l / 2) != (l % 2 == 1))
  let nae : ℕ → ℕ → Prop := fun A c => ¬ (val A (lit c 0) = val A (lit c 1) ∧ val A (lit c 1) = val A (lit c 2))
  let pn : ℕ → ℕ → ℕ := fun a t => ((Q.getD a []).getD t []).getD 0 0
  let pu : ℕ → ℕ → ℕ → ℕ := fun a t q => ((Q.getD a []).getD t []).getD (q + 1) 0
  let tm : ℕ → ℕ → ℕ → ℕ := fun a t l => if l % 2 = 0 then pu a t (l / 2) else 2 * pn a t - pu a t (l / 2)
  (n ≤ 7 ∧ (n ≤ 6 ∨ 8 ≤ m)) ∧
  (Cl.length = m ∧ ∀ c : ℕ, c < m → ∀ p : ℕ, p < 3 → lit c p / 2 < n) ∧
  (∀ A : ℕ, A < 2 ^ n → ∃ c : ℕ, c < m ∧ ¬ nae A c) ∧
  (∀ c : ℕ, c < m → ∀ c' : ℕ, c' < m → c' ≠ c → nae (GA.getD c 0) c') ∧
  (∀ a : ℕ, a < n →
     0 < (Q.getD a []).length ∧
     (∀ t : ℕ, t < (Q.getD a []).length →
        1 ≤ pn a t ∧ (∀ q : ℕ, q < n + m → pu a t q ≤ 2 * pn a t) ∧ pu a t a = 2 * pn a t ∧
        (∀ c : ℕ, c < m → tm a t (lit c 0) + tm a t (lit c 1) + tm a t (lit c 2) = pu a t (n + c) + 2 * pn a t)) ∧
     (∀ q : ℕ, q < n + m →
        (∀ t : ℕ, t < (Q.getD a []).length → pu a t q = 2 * pn a t) ∨
        (∀ t : ℕ, t < (Q.getD a []).length → pu a t q = 0) ∨
        ((∃ t : ℕ, t < (Q.getD a []).length ∧ pu a t q = 2 * pn a t) ∧ (∃ t : ℕ, t < (Q.getD a []).length ∧ pu a t q = 0))))) := by
  rintro ⟨n,m,Cl,GA,Q,hN,hC,hu,hm,hp⟩
  have raw := rawCounter n m Cl GA Q hC.2 hu hm hp
  obtain ⟨r,C,c₀,hC',h2,h0,hcl⟩ := normal_form raw
  have hm8 : n = 7 → 8 ≤ m := by intro he; rcases hN.2 with h | h <;> omega
  have h7 : n ≤ 7 := hN.1
  have hpos : 0 < n := by omega
  interval_cases n <;> cases r
  · have h3 := width_if_distinct c₀ h0
    omega
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos true c₀ h0 hcl hm8
    exact small21 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos false c₀ h0 hcl hm8
    exact small30 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos true c₀ h0 hcl hm8
    exact small31 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos false c₀ h0 hcl hm8
    exact small40 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos true c₀ h0 hcl hm8
    exact small41 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos false c₀ h0 hcl hm8
    exact small50 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · obtain ⟨S,hS,hs0,_,he⟩ := normal_candidate hC' hpos true c₀ h0 hcl hm8
    exact small51 hS ⟨m,C,c₀,hC',hpos,h0,hcl,hm8,he⟩ hs0
  · exact finishOrbit tableEq60 blocks60 orbit60 upperEq60 orbitEq60 hpos hC' c₀ h0 hcl hm8
  · exact finishOrbit tableEq61 blocks61 orbit61 upperEq61 orbitEq61 hpos hC' c₀ h0 hcl hm8
  · exact finishOrbit tableEq70 blocks70 orbit70 upperEq70 orbitEq70 hpos hC' c₀ h0 hcl hm8
  · exact finishOrbit tableEq71 blocks71 orbit71 upperEq71 orbitEq71 hpos hC' c₀ h0 hcl hm8