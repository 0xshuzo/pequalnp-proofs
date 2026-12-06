import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25606_aux

open Finset Function

section Decode

variable {J X : Type} [Fintype J] [DecidableEq J] [Nonempty X]

noncomputable def diff (a b : J → Nat) : Finset J := univ.filter (fun j => a j≠b j)
noncomputable def gaps (y : J → Option Nat) : Finset J := univ.filter (fun j => y j=none)
noncomputable def wrong (a : J → Nat) (y : J → Option Nat) : Finset J :=
  univ.filter (fun j => y j≠none ∧ y j≠some (a j))

theorem compatible_le (a b : J → Nat) (y : J → Option Nat) :
    (diff a b).card ≤ (gaps y).card+(wrong a y).card+(wrong b y).card := by
  classical
  have h : diff a b ⊆ (gaps y ∪ wrong a y) ∪ wrong b y := by
    intro i hi
    have e : a i ≠ b i := (mem_filter.mp hi).2
    by_cases h₁ : y i=none
    · simp [gaps,h₁]
    · by_cases h₂ : y i=some (a i)
      · have h₃ : y i≠some (b i) := fun h => e (Option.some.inj (h₂.symm.trans h))
        simp [wrong,h₁,h₃]
      · simp [wrong,h₁,h₂]
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

theorem collision (a b : J → Nat) (e u : Nat) (h : (diff a b).card ≤ 2*e+u) :
    ∃ y : J → Option Nat, (gaps y).card ≤ u ∧ (wrong a y).card ≤ e ∧ (wrong b y).card ≤ e := by
  classical
  let D := diff a b
  obtain ⟨U,hU,cU⟩ := exists_subset_card_eq (s := D) (n := min D.card u) (min_le_left _ _)
  let T := D \ U
  have cT : T.card ≤ 2*e := by
    unfold T
    rw [card_sdiff_of_subset hU,cU]
    change D.card ≤ 2*e+u at h
    omega
  obtain ⟨V,hV,cV⟩ := exists_subset_card_eq (s := T) (n := min T.card e) (min_le_left _ _)
  let y (j : J) := if j∈U then none else if j∈V then some (a j) else some (b j)
  have gu : gaps y ⊆ U := by
    intro i hi
    by_contra hn
    have hs := (mem_filter.mp hi).2
    by_cases H : i∈V <;> simp [y,hn,H] at hs
  have aT : wrong a y ⊆ T \ V := by
    intro i hi
    have C := (mem_filter.mp hi).2
    have nU : i∉U := fun h => C.1 (by simp [y,h])
    have nV : i∉V := fun h => C.2 (by simp [y,nU,h])
    have ne : a i≠b i := fun h => C.2 (by simp [y,nU,nV,h])
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,nU⟩,nV⟩
  have bV : wrong b y ⊆ V := by
    intro i hi
    have C := (mem_filter.mp hi).2
    have nU : i∉U := fun h => C.1 (by simp [y,h])
    by_contra he
    exact C.2 (by simp [y,nU,he])
  refine ⟨y,(card_le_card gu).trans (cU.trans_le (min_le_right _ _)),
    (card_le_card aT).trans ?_,(card_le_card bV).trans (cV.trans_le (min_le_right _ _))⟩
  rw [card_sdiff_of_subset hV,cV]
  omega

theorem decoder (ok : X → Prop) (a : X → J → Nat) (e u : Nat) :
    (∃ d : (J → Option Nat) → X, ∀ x, ok x → ∀ y,
      (gaps y).card ≤ u → (wrong (a x) y).card ≤ e → d y=x) ↔
    ∀ x, ok x → ∀ x', ok x' → x≠x' → 2*e+u < (diff (a x) (a x')).card := by
  classical
  constructor
  · rintro ⟨d,hd⟩ x hx x' hx' hne
    by_contra! h
    obtain ⟨y,h₀,h₁,h₂⟩ := collision (a x) (a x') e u h
    exact hne ((hd x hx y h₀ h₁).symm.trans (hd x' hx' y h₀ h₂))
  · intro h
    let d (y : J → Option Nat) := if hy : ∃ x, ok x ∧ (wrong (a x) y).card≤e then
      Classical.choose hy else Classical.choice ‹Nonempty X›
    refine ⟨d,?_⟩
    intro x hx y hu he
    have sy : ∃ x, ok x ∧ (wrong (a x) y).card ≤ e := ⟨x,hx,he⟩
    unfold d
    rw [dif_pos sy]
    by_contra hn
    have dy := Classical.choose_spec sy
    have a₀ := compatible_le (a (Classical.choose sy)) (a x) y
    have a₁ := h _ dy.1 x hx hn
    omega

end Decode

variable {m : Nat}
abbrev Id (m : Nat) := Fin m
abbrev Perm (m : Nat) := Equiv.Perm (Id m)
abbrev Hidden (m : Nat) := Perm m × (Id m → Bool)
abbrev Probe (m : Nat) := (Id m → Fin 4) × (Id m → Fin 4)

def fits (a : Fin 4) (v : Bool) : Prop := a=3 ∨ a=(if v then 1 else 2)
instance (a : Fin 4) (v : Bool) : Decidable (fits a v) := inferInstanceAs (Decidable (_ ∨ _))
def live (a : Fin 4) : Prop := a=1 ∨ a=2
instance (a : Fin 4) : Decidable (live a) := inferInstanceAs (Decidable (_ ∨ _))
def flip (f v : Bool) := if f then !v else v
def good (a : Fin 4) := a≠0
def active (a : Id m → Fin 4) : Finset (Id m) := univ.filter (fun i => a i≠3)
def width (p : Probe m) := (active p.1).card+(active p.2).card
def allowed (H : Finset (Id m × Id m)) (x : Hidden m) : Prop :=
  ∀ i, x.2 i=true → (i,x.1 i)∈H

def opts (x : Hidden m) (p : Probe m) (i : Id m) : Finset Bool :=
  univ.filter fun v => fits (p.1 i) v ∧ fits (p.2 (x.1 i)) (flip (x.2 i) v)

noncomputable def ans (x : Hidden m) (p : Probe m) : Nat :=
  (Fintype.piFinset (opts x p)).card

def key (x : Hidden m) (i j : Id m) : Option Bool :=
  if x.1 i=j then some (x.2 i) else none

theorem good_iff (a : Fin 4) : good a ↔ a=3 ∨ live a := by
  unfold good live
  revert a
  decide
theorem live_ne (a : Fin 4) : live a → a≠3 := by revert a; decide
theorem fit_legal (a : Fin 4) (v : Bool) : fits a v → good a := by
  unfold good
  revert a v
  decide
theorem valid_choose (a : Fin 4) : live a → ∃! v, fits a v := by
  rintro (rfl|rfl)
  · refine ⟨true,by decide,?_⟩
    intro b
    cases b <;> decide
  · refine ⟨false,by decide,?_⟩
    intro b
    cases b <;> decide
theorem flip_invol (f : Bool) : Involutive (flip f) := by intro v; cases f <;> cases v <;> rfl

theorem card_wild : Fintype.card Bool=2 := by decide

theorem opts_none (x : Hidden m) (p : Probe m) (i : Id m)
    (h₁ : p.1 i=3) (h₂ : p.2 (x.1 i)=3) : (opts x p i).card=2 := by
  simp [opts,h₁,h₂,fits]

theorem opts_left (x : Hidden m) (p : Probe m) (i : Id m)
    (h₁ : live (p.1 i)) (h₂ : p.2 (x.1 i)=3) : (opts x p i).card=1 := by
  obtain ⟨v,hv,uniq⟩ := valid_choose _ h₁
  have h : opts x p i={v} := by
    ext w
    simp only [opts,mem_filter,mem_univ,true_and,mem_singleton]
    have all : fits 3 (flip (x.2 i) w) := .inl rfl
    exact ⟨fun e => uniq w e.1,fun e => ⟨e.symm ▸ hv,by simpa only [h₂] using all⟩⟩
  simp [h]

theorem opts_right (x : Hidden m) (p : Probe m) (i : Id m)
    (h₁ : p.1 i=3) (h₂ : live (p.2 (x.1 i))) : (opts x p i).card=1 := by
  obtain ⟨v,hv,uniq⟩ := valid_choose _ h₂
  have h : opts x p i={flip (x.2 i) v} := by
    ext w
    simp only [opts,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨fun e => (flip_invol (x.2 i)).injective ((uniq _ e.2).trans ((flip_invol (x.2 i) v).symm)),?_⟩
    rintro rfl
    refine ⟨.inl h₁,?_⟩
    rw [flip_invol]
    exact hv
  simp [h]

theorem illegal (p : Probe m) (x : Hidden m)
    (h : ¬((∀ i, good (p.1 i)) ∧ (∀ i, good (p.2 i)))) : ans x p=0 := by
  classical
  unfold ans
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  apply h
  constructor
  · intro i
    exact fit_legal _ _ (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.1
  · intro j
    obtain ⟨i,rfl⟩ := x.1.surjective j
    exact fit_legal _ _ (mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.2

theorem active_preimage (p : Id m → Fin 4) (q : Perm m) :
    (active (p ∘ q)).card=(active p).card := by
  apply card_bij (fun i _ => q i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact q.injective h
  · intro j hj
    refine ⟨q.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,q.apply_symm_apply j⟩
    simpa using (mem_filter.mp hj).2

theorem finset_product (p : Probe m) (x : Hidden m)
    (L : Finset (Id m)) (h : ∀ i, (opts x p i).card=if i∈L then 1 else 2) :
    ans x p=2^(m-L.card) := by
  classical
  unfold ans
  rw [Fintype.card_piFinset]
  simp_rw [h]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,one_pow,one_mul]
  have e : univ.filter (fun i => ¬i∈L) = univ \ L := by ext i; simp
  rw [e,Finset.card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem normal_ans (p : Probe m) (x : Hidden m)
    (leg : (∀ i, good (p.1 i)) ∧ (∀ i, good (p.2 i)))
    (hn : ¬ ((active p.1).Nonempty ∧ (active p.2).Nonempty)) :
    ans x p=2^(m-width p) := by
  classical
  have mf (i : Id m) (a : Id m → Fin 4) : i∈active a ↔ a i ≠3 := by simp [active]
  by_cases l : (active p.1).Nonempty
  · have no : ¬ (active p.2).Nonempty := fun r => hn ⟨l,r⟩
    have none (i : Id m) : p.2 i=3 := by
      by_contra he
      exact no ⟨i,(mf i _).mpr he⟩
    have eq : active p.2=∅ := not_nonempty_iff_eq_empty.mp no
    rw [width,eq,card_empty,add_zero]
    apply finset_product
    intro i
    by_cases hi : i∈ active p.1
    · rw [if_pos hi]
      exact opts_left _ _ _ ((good_iff _).mp (leg.1 i) |>.resolve_left ((mf i _).mp hi)) (none _)
    · rw [if_neg hi]
      exact opts_none _ _ _ (by simpa [mf] using hi) (none _)
  · have none (i : Id m) : p.1 i=3 := by
      by_contra he
      exact l ⟨i,(mf i _).mpr he⟩
    have eq : active p.1=∅ := not_nonempty_iff_eq_empty.mp l
    rw [width,eq,card_empty,zero_add,← active_preimage p.2 x.1]
    apply finset_product
    intro i
    by_cases hi : i∈active (p.2 ∘ x.1)
    · rw [if_pos hi]
      exact opts_right _ _ _ (none _) ((good_iff _).mp (leg.2 (x.1 i)) |>.resolve_left ((mf i _).mp hi))
    · rw [if_neg hi]
      exact opts_none _ _ _ (none _) (by simpa [mf,Function.comp_def] using hi)

theorem sized_one {p : Probe m} (hp : width p≤2)
    {i j : Id m} (hl : live (p.1 i)) (hr : live (p.2 j)) :
    active p.1={i} ∧ active p.2={j} := by
  have l : i∈active p.1 := mem_filter.mpr ⟨mem_univ _,live_ne _ hl⟩
  have r : j∈active p.2 := mem_filter.mpr ⟨mem_univ _,live_ne _ hr⟩
  have P := card_pos.mpr ⟨i,l⟩
  have Q := card_pos.mpr ⟨j,r⟩
  unfold width at hp
  exact ⟨(eq_of_subset_of_card_le (singleton_subset_iff.mpr l) (by simp; omega)).symm,
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr r) (by simp; omega)).symm⟩

theorem cross_ans (p : Probe m) (i j : Id m) (hp : width p≤2)
    (a : live (p.1 i)) (b : live (p.2 j)) :
    ∃ goodFlip : Bool, ∀ x : Hidden m, ans x p =
      match key x i j with
      | none => 2^(m-2)
      | some f => if f=goodFlip then 2^(m-1) else 0 := by
  classical
  obtain ⟨EL,ER⟩ := sized_one hp a b
  obtain ⟨s,hs,hsUnique⟩ := valid_choose _ a
  obtain ⟨t,ht,htUnique⟩ := valid_choose _ b
  let gf := decide (s≠t)
  have gflip (f : Bool) : flip f s=t ↔ f=gf := by
    cases f <;> cases s <;> cases t <;> decide
  refine ⟨gf,?_⟩
  have outL (k : Id m) (hn : k≠i) : p.1 k=3 := by
    by_contra he
    have g : k∈active p.1 := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [EL] at g
    exact hn (mem_singleton.mp g)
  have outR (k : Id m) (hn : k≠j) : p.2 k=3 := by
    by_contra he
    have g : k∈active p.2 := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [ER] at g
    exact hn (mem_singleton.mp g)
  intro x
  unfold key
  by_cases e : x.1 i=j
  · rw [if_pos e]
    change ans x p = (if x.2 i=gf then 2^(m-1) else 0)
    by_cases h : x.2 i=gf
    · rw [if_pos h]
      have ei : opts x p i={s} := by
        ext v
        simp only [opts,mem_filter,mem_univ,true_and,mem_singleton]
        constructor
        · exact fun z => hsUnique _ z.1
        · rintro rfl
          rw [e,(gflip _).mpr h]
          exact ⟨hs,ht⟩
      have eq : (({i} : Finset (Id m))).card=1 := card_singleton _
      have H := finset_product p x ({i} : Finset (Id m))
      rw [eq] at H
      apply H
      intro l
      by_cases k : l=i
      · subst l
        simp [ei]
      · have hl : l∉({i} : Finset (Id m)) := fun c => k (mem_singleton.mp c)
        rw [if_neg hl]
        exact opts_none _ _ _ (outL _ k) (outR _ (fun z => k (x.1.injective (z.trans e.symm))))
    · rw [if_neg h]
      unfold ans
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hc := (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2
      have he := hsUnique _ hc.1
      have ex := htUnique _ (e ▸ hc.2)
      rw [he] at ex
      exact h ((gflip _).mp ex)
  · rw [if_neg e]
    let l := x.1.symm j
    have el : x.1 l=j := x.1.apply_symm_apply j
    have ne : i≠l := fun z => e (z.symm ▸ el)
    have eq : ({i,l} : Finset (Id m)).card=2 := by simp [ne]
    change ans x p = 2^(m-2)
    have H := finset_product p x ({i,l} : Finset (Id m))
    rw [eq] at H
    apply H
    intro k
    by_cases ki : k=i
    · subst k
      rw [if_pos (mem_insert_self _ _)]
      exact opts_left _ _ _ a (outR _ e)
    · by_cases kl : k=l
      · subst k
        rw [if_pos (by simp : l∈({i,l} : Finset (Id m)))]
        exact opts_right _ _ _ (outL _ ki) (el.symm ▸ b)
      · rw [if_neg (by simp [ki,kl] : k∉({i,l} : Finset (Id m)))]
        exact opts_none _ _ _ (outL _ ki) (outR _ (fun z => kl (x.1.injective (z.trans el.symm))))

theorem cross_unique (p : Probe m) (h : width p≤2) {i j i' j' : Id m}
    (a : live (p.1 i)) (b : live (p.2 j)) (c : live (p.1 i')) (d : live (p.2 j')) :
    i'=i ∧ j'=j := by
  obtain ⟨L,R⟩ := sized_one h a b
  have L' : i'∈active p.1 := mem_filter.mpr ⟨mem_univ _,live_ne _ c⟩
  have R' : j'∈active p.2 := mem_filter.mpr ⟨mem_univ _,live_ne _ d⟩
  rw [L] at L'
  rw [R] at R'
  exact ⟨mem_singleton.mp L',mem_singleton.mp R'⟩

theorem eq_cross (p : Probe m) (x y : Hidden m) (w : width p≤2) :
    ans x p≠ans y p ↔
      ∃ i j, live (p.1 i) ∧ live (p.2 j) ∧ key x i j≠key y i j := by
  classical
  by_cases ex : ∃ i j, live (p.1 i) ∧ live (p.2 j)
  · obtain ⟨i,j,L,R⟩ := ex
    have test : ans x p≠ans y p ↔ key x i j≠key y i j := by
      obtain ⟨f,E⟩ := cross_ans p i j w L R
      rw [E,E]
      generalize hx : key x i j = X
      generalize hy : key y i j = Y
      have mp : 1 ≤ m := by have := i.isLt; omega
      have more : (X=none ∨ Y=none) → 2 ≤ m := by
        rintro (he|he)
        · have h : x.1 i≠j := by simpa [key] using hx.trans he
          have hs := (x.1 i).isLt
          have hj := j.isLt
          have e : (x.1 i).val≠j.val := fun e => h (Fin.ext e)
          omega
        · have h : y.1 i≠j := by simpa [key] using hy.trans he
          have hs := (y.1 i).isLt
          have hj := j.isLt
          have e : (y.1 i).val≠j.val := fun e => h (Fin.ext e)
          omega
      have nonzero₁ : (2 : Nat)^(m-1)≠0 := pow_ne_zero _ (by decide)
      have nonzero₂ : (2 : Nat)^(m-2)≠0 := pow_ne_zero _ (by decide)
      have ne12 (hm : 2 ≤ m) : (2 : Nat)^(m-2)≠2^(m-1) :=
        (pow_right_strictMono₀ (by decide : (1:Nat)<2)).injective.ne (by omega)
      cases X with
      | none =>
        cases Y with
        | none => simp
        | some b =>
          have hm := more (Or.inl rfl)
          cases b <;> cases f <;> simp [nonzero₂,ne12 hm]
      | some a =>
        cases Y with
        | none =>
          have hm := more (Or.inr rfl)
          cases a <;> cases f <;> simp [nonzero₂.symm,(ne12 hm).symm]
        | some b =>
          cases a <;> cases b <;> cases f <;> simp [nonzero₁,nonzero₁.symm]
    rw [test]
    refine ⟨fun h => ⟨i,j,L,R,h⟩,?_⟩
    rintro ⟨k,l,A,B,H⟩
    obtain ⟨rfl,rfl⟩ := cross_unique p w L R A B
    exact H
  · simp only [show (¬ ∃ i j, live (p.1 i) ∧ live (p.2 j) ∧ key x i j≠key y i j) from
      fun ⟨i,j,a,b,_⟩ => ex ⟨i,j,a,b⟩,iff_false]
    by_cases legal : (∀ i, good (p.1 i)) ∧ (∀ j, good (p.2 j))
    · have hn : ¬ ((active p.1).Nonempty ∧ (active p.2).Nonempty) := by
        rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
        exact ex ⟨i,j,((good_iff _).mp (legal.1 i)).resolve_left (mem_filter.mp hi).2,
          ((good_iff _).mp (legal.2 j)).resolve_left (mem_filter.mp hj).2⟩
      simp [normal_ans p x legal hn,normal_ans p y legal hn]
    · simp [illegal p x legal,illegal p y legal]

variable {n : Nat}

def hits (p : Probe m) (c : Id m × Id m) := live (p.1 c.1) ∧ live (p.2 c.2)

instance (p : Probe m) (c : Id m × Id m) : Decidable (hits p c) := inferInstanceAs (Decidable (_ ∧ _))

def bankAt (bank : Fin n → Probe m) (c : Id m × Id m) := univ.filter (fun j => hits (bank j) c)
def weight (bank : Fin n → Probe m) (i j : Id m) := (bankAt bank (i,j)).card

noncomputable def changed (x y : Hidden m) : Finset (Id m × Id m) :=
  univ.filter (fun c => key x c.1 c.2 ≠ key y c.1 c.2)

theorem distances (bank : Fin n → Probe m) (wide : ∀ j, width (bank j)≤2) (x y : Hidden m) :
    (diff (fun j => ans x (bank j)) (fun j => ans y (bank j))).card =
      ∑ c ∈ changed x y, weight bank c.1 c.2 := by
  classical
  have h : diff (fun j => ans x (bank j)) (fun j => ans y (bank j)) =
      (changed x y).biUnion (bankAt bank) := by
    ext j
    simp only [diff,mem_filter,mem_univ,true_and,mem_biUnion,bankAt,changed]
    rw [eq_cross (bank j) x y (wide j)]
    exact ⟨fun ⟨i,k,L,R,h⟩ => ⟨(i,k),h,L,R⟩,fun ⟨c,h,L,R⟩ => ⟨c.1,c.2,L,R,h⟩⟩
  rw [h,card_biUnion]
  · apply sum_congr rfl
    intro c _
    cases c
    rfl
  · intro a _ b _ hne
    apply disjoint_left.mpr
    intro j ja jb
    have A := (mem_filter.mp ja).2
    have B := (mem_filter.mp jb).2
    have ⟨l,r⟩ := cross_unique (bank j) (wide j) A.1 A.2 B.1 B.2
    exact hne (Prod.ext l.symm r.symm)

noncomputable def rowDiff (x y : Hidden m) (i : Id m) : Finset (Id m) :=
  univ.filter (fun j => key x i j≠key y i j)

theorem rowSum (x y : Hidden m) (w : Id m → Id m → Nat) :
    (∑ c ∈ changed x y, w c.1 c.2) = ∑ i : Id m, ∑ j ∈ rowDiff x y i, w i j := by
  classical
  simp only [changed,rowDiff,sum_filter]
  rw [Fintype.sum_prod_type]

theorem oneDiff (x y : Hidden m) (i : Id m) (h : x.1 i=y.1 i) :
    rowDiff x y i = if x.2 i=y.2 i then ∅ else {x.1 i} := by
  classical
  ext j
  by_cases a : x.1 i=j <;> by_cases b : x.2 i=y.2 i <;>
    simp [rowDiff,key,← h,a,b,show j=x.1 i ↔ x.1 i=j from eq_comm]

theorem twoDiff (x y : Hidden m) (i : Id m) (h : x.1 i≠y.1 i) :
    rowDiff x y i = {x.1 i,y.1 i} := by
  classical
  ext j
  change j ∈ (univ.filter (fun j => key x i j≠key y i j) : Finset (Id m)) ↔ _
  simp only [mem_filter,mem_univ,true_and]
  by_cases a : x.1 i=j <;> by_cases b : y.1 i=j
  · exact (h (a.trans b.symm)).elim
  all_goals
    simp [rowDiff,key,a,b,show j=x.1 i ↔ x.1 i=j from eq_comm,
      show j=y.1 i ↔ y.1 i=j from eq_comm]

theorem unsigned (π : Perm m) (H : Finset (Id m × Id m)) :
    allowed H (π,fun _ => false) := by simp [allowed]

theorem weighted (H : Finset (Id m × Id m)) (w : Id m → Id m → Nat) (B : Nat) :
    (∀ x, allowed H x → ∀ y, allowed H y → x≠y → B < ∑ c ∈ changed x y, w c.1 c.2) ↔
      (∀ c ∈ H, B < w c.1 c.2) ∧
      (∀ π σ : Perm m, σ.IsCycle →
        B < ∑ i ∈ univ.filter (fun i => σ i≠i), (w i (π i)+w i (π (σ i)))) := by
  classical
  constructor
  · intro h
    constructor
    · rintro ⟨i,j⟩ hm
      let π := Equiv.swap i j
      have pi : π i=j := Equiv.swap_apply_left _ _
      let x : Hidden m := (π,fun _ => false)
      let y : Hidden m := (π,fun k => decide (k=i))
      have ok : allowed H y := by
        intro k hk
        have he : k=i := of_decide_eq_true hk
        subst k
        change (i,π i)∈H
        rwa [pi]
      have ne : x≠y := by
        intro h
        have he := congrArg (fun a : Hidden m => a.2 i) h
        simp [x,y] at he
      have T := h x (unsigned π H) y ok ne
      rw [rowSum] at T
      have E (k : Id m) : rowDiff x y k = if k=i then {j} else ∅ := by
        rw [oneDiff x y k rfl]
        by_cases hk : k=i <;> simp_all [x,y]
      simp_rw [E] at T
      have S : (∑ k : Id m, ∑ t ∈ (if k=i then {j} else ∅), w k t) = w i j := by
        rw [sum_eq_single i]
        · simp
        · intro k _ hn; simp [hn]
        · simp
      simpa only [S] using T
    · intro π σ hs
      let x : Hidden m := (π,fun _ => false)
      let y : Hidden m := (σ.trans π,fun _ => false)
      have ne : x≠y := by
        intro h
        have E (i : Id m) : i=σ i :=
          π.injective (congrArg (fun z : Hidden m => z.1 i) h)
        exact hs.ne_one (Equiv.ext (fun i => (E i).symm))
      have T := h x (unsigned _ _) y (unsigned _ _) ne
      rw [rowSum] at T
      have E (i : Id m) : (∑ j ∈ rowDiff x y i, w i j) =
          if σ i≠i then w i (π i)+w i (π (σ i)) else 0 := by
        by_cases he : σ i=i
        · rw [oneDiff x y i (congrArg π he.symm),if_pos rfl,if_neg (not_not_intro he),sum_empty]
        · have hn : x.1 i≠y.1 i := fun q => he (π.injective q).symm
          rw [twoDiff x y i hn,if_pos he,sum_insert (by simpa using hn),sum_singleton]
          rfl
      simp_rw [E,← sum_filter] at T
      exact T
  · rintro ⟨onCells,onCycles⟩ x hx y hy hne
    rw [rowSum]
    by_cases same : x.1=y.1
    · have found : ∃ i, x.2 i≠y.2 i := by
        by_contra! h
        exact hne (Prod.ext same (funext h))
      obtain ⟨i,hi⟩ := found
      have ok : (i,x.1 i)∈H := by
        cases ha : x.2 i
        · have hb : y.2 i=true := by cases hh : y.2 i <;> simp_all
          rw [same]
          exact hy i hb
        · exact hx i ha
      apply (onCells (i,x.1 i) ok).trans_le
      have h₁ : rowDiff x y i={x.1 i} := by rw [oneDiff x y i (congrArg (fun f : Perm m => f i) same),if_neg hi]
      simpa only [h₁,sum_singleton] using
        (single_le_sum (f := fun i => ∑ j ∈ rowDiff x y i, w i j) (fun _ _ => Nat.zero_le _) (mem_univ i))
    · let ρ : Perm m := y.1.trans x.1.symm
      have eq (i : Id m) : y.1 i=x.1 (ρ i) := by change y.1 i = x.1 (x.1.symm (y.1 i)); simp
      have found : ∃ i, ρ i≠i := by
        by_contra! h
        exact same (Equiv.ext (fun i => ((eq i).trans (congrArg x.1 (h i))).symm))
      obtain ⟨i,hi⟩ := found
      let σ : Perm m := Equiv.Perm.cycleOf ρ i
      have hc : σ.IsCycle := Equiv.Perm.isCycle_cycleOf ρ hi
      apply (onCycles x.1 σ hc).trans_le
      calc
        _ = ∑ k : Id m, if σ k≠k then (w k (x.1 k)+w k (x.1 (σ k))) else 0 := sum_filter _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro k _
          by_cases hh : σ k≠k
          · have H : ρ.SameCycle i k := by
              by_contra he
              exact hh (Equiv.Perm.cycleOf_apply_of_not_sameCycle he)
            have S : σ k=ρ k := H.cycleOf_apply
            have ne : x.1 k≠y.1 k := fun e => hh (S.trans (x.1.injective ((eq k).symm.trans e.symm)))
            rw [if_pos hh,twoDiff x y k ne,sum_insert (by simpa using ne),sum_singleton,S,← eq]
          · rw [if_neg hh]
            exact Nat.zero_le _

theorem main (H : Finset (Id m × Id m)) (bank : Fin n → Probe m) (wide : ∀ j, width (bank j)≤2) (e u : Nat) :
    (∃ decode : (Fin n → Option Nat) → Hidden m, ∀ x, allowed H x →
      ∀ y, (gaps y).card≤u → (wrong (fun j => ans x (bank j)) y).card≤e → decode y=x) ↔
    (∀ c∈H, 2*e+u < weight bank c.1 c.2) ∧
    (∀ π σ : Perm m, σ.IsCycle → 2*e+u <
        ∑ i ∈ univ.filter (fun i => σ i≠i), (weight bank i (π i)+weight bank i (π (σ i)))) := by
  rw [decoder]
  simp_rw [distances bank wide]
  exact weighted H (weight bank) (2*e+u)

theorem ans_eq (x : Hidden m) (p : Probe m) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ((univ : Finset (Id m → Bool)).filter (fun s => ∀ i,
      (p.1 i=3 ∨ p.1 i=(if s i then 1 else 2)) ∧
      (p.2 (x.1 i)=3 ∨ p.2 (x.1 i)=(if (if x.2 i then !(s i) else s i) then 1 else 2)))).card =
        ans x p := by
  apply congrArg Finset.card
  apply Finset.ext
  intro s
  simp only [ans,Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset,opts]
  simp only [fits,flip]
  apply forall_congr'
  intro i
  cases h : s i <;> cases b : x.2 i <;> simp_all

theorem memCard {I : Type} [Fintype I] (p : I → Prop) (d e : DecidablePred p) :
    (@Finset.filter _ p d univ).card=(@Finset.filter _ p e univ).card := by
  have h : d=e := Subsingleton.elim _ _
  subst e
  rfl

theorem filterEq {I : Type} [Fintype I] (p : I → Prop) (d e : DecidablePred p) :
    @Finset.filter _ p d univ = @Finset.filter _ p e univ := by
  have h : d=e := Subsingleton.elim _ _
  subst e
  rfl

def moved (σ : Perm m) : Finset (Id m) := univ.filter (fun i => σ i≠i)

end PEqualNP.Outside.L_lib_25606_aux

theorem PEqualNP.Outside.L_lib_25606 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (H : Finset (Fin m × Fin m)),
  let I := Fin m
  let Perm := Equiv.Perm I
  let Hidden := Perm × (I → Bool)
  let allowed := fun (x : Hidden) => ∀ i, x.2 i = true → (i, x.1 i) ∈ H
  let Probe := (I → Fin 4) × (I → Fin 4)
  let width := fun (p : Probe) =>
    (Finset.univ.filter (fun i => p.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => p.2 i ≠ 3)).card
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (p : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  ∀ (n : Nat) (bank : Fin n → Probe), (∀ j, width (bank j) ≤ 2) →
    let live := fun (a : Fin 4) => a = 1 ∨ a = 2
    let w := fun (i j : I) => (Finset.univ.filter (fun t : Fin n =>
      live ((bank t).1 i) ∧ live ((bank t).2 j))).card
    ∀ (e u : Nat),
      (∃ decode : (Fin n → Option Nat) → Hidden, ∀ x : Hidden, allowed x →
        ∀ y : Fin n → Option Nat,
          (Finset.univ.filter (fun t => y t = none)).card ≤ u →
          (Finset.univ.filter (fun t => y t ≠ none ∧ y t ≠ some (ans x (bank t)))).card ≤ e →
          decode y = x) ↔
      (∀ ij ∈ H, 2*e+u < w ij.1 ij.2) ∧
      (∀ π σ : Perm, σ.IsCycle →
        2*e+u < ((Finset.univ.filter (fun i : I => σ i ≠ i)).sum
          (fun i => w i (π i) + w i (π (σ i))))) := by
  intro m H I P X ok Q wd ft an n b wide lv w e u
  let M := PEqualNP.Outside.L_lib_25606_aux.main H b
  have az (x : X) (p : Q) : an x p = PEqualNP.Outside.L_lib_25606_aux.ans x p :=
    PEqualNP.Outside.L_lib_25606_aux.ans_eq x p
  have eqW (i j : I) : w i j = PEqualNP.Outside.L_lib_25606_aux.weight b i j :=
    PEqualNP.Outside.L_lib_25606_aux.memCard _ _ _
  have big (j : Fin n) : PEqualNP.Outside.L_lib_25606_aux.width (b j) ≤ 2 := by
    have p := wide j
    have E : wd (b j) = PEqualNP.Outside.L_lib_25606_aux.width (b j) := by
      change _+_ = _+_
      congr 1 <;> exact PEqualNP.Outside.L_lib_25606_aux.memCard _ _ _
    rwa [E] at p
  simp_rw [az,eqW]
  have eqg (y : Fin n → Option Nat) :
      (@Finset.filter (Fin n) (fun j => y j=none) (fun _ => Classical.propDecidable _) Finset.univ).card =
        (PEqualNP.Outside.L_lib_25606_aux.gaps y).card :=
    PEqualNP.Outside.L_lib_25606_aux.memCard _ _ _
  have eqe (x : X) (y : Fin n → Option Nat) :
      (Finset.univ.filter (fun j => y j≠none ∧ y j≠some (PEqualNP.Outside.L_lib_25606_aux.ans x (b j)))).card =
        (PEqualNP.Outside.L_lib_25606_aux.wrong (fun j => PEqualNP.Outside.L_lib_25606_aux.ans x (b j)) y).card :=
    PEqualNP.Outside.L_lib_25606_aux.memCard _ _ _
  simp_rw [eqg,eqe]
  have hm := M big e u
  have eq (σ : P) :
      (@Finset.filter I (fun i => σ i ≠ i) (fun _ => Classical.propDecidable _) Finset.univ) =
        PEqualNP.Outside.L_lib_25606_aux.moved σ :=
    PEqualNP.Outside.L_lib_25606_aux.filterEq _ _ _
  simp_rw [eq]
  exact hm
