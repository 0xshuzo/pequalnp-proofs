import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61208

open Finset

noncomputable section

abbrev F := ZMod 3
abbrev W (h : ℕ) := Fin h → F
abbrev P (h : ℕ) := MvPolynomial (Fin h) F
abbrev Term (h : ℕ) := F × (Fin h → ℕ)

def dom (t : Bool) : Finset F := if t then {1,-1} else univ

def sz (t : Bool) : ℕ := if t then 2 else 3
def free (t : Bool) : ℕ := if t then 0 else 1

theorem domCard (t : Bool) : (dom t).card = sz t := by
  cases t <;> decide

theorem domMem (t : Bool) (x : F) : x ∈ dom t ↔ (t = true → x ≠ 0) := by
  revert t x
  decide

def red (t : Bool) (n : ℕ) : ℕ :=
  if t then n % 2 else if n = 0 then 0 else 1+(n-1)%2

theorem redBound (t : Bool) (n : ℕ) : red t n < sz t ∧ red t n ≤ n := by
  cases t
  · simp only [red,sz,Bool.false_eq_true,ite_false]
    split <;> omega
  · simp only [red,sz,ite_true]
    omega

theorem redPow (t : Bool) (x : F) (hx : x ∈ dom t) (n : ℕ) :
    x^n = x^(red t n) := by
  have square (y : F) : y ≠ 0 → y^2 = 1 := by revert y; decide
  by_cases h : x = 0
  · subst x
    have ht : t = false := by cases t <;> simp [dom] at hx ⊢
    subst t
    by_cases hn : n = 0
    · simp [hn,red]
    · have hpos : red false n ≠ 0 := by simp [red,hn]
      simp [zero_pow hn,zero_pow hpos]
  · have H (k : ℕ) : x^k = x^(k%2) := by
      conv_lhs => rw [← Nat.mod_add_div k 2,pow_add,pow_mul,square x h,one_pow,mul_one]
    cases t
    · by_cases hn : n = 0
      · simp [hn,red]
      · rw [show n = 1+(n-1) by omega,pow_add,H (n-1),← pow_add]
        congr 1
        have he : 1 + (n-1) - 1 = n-1 := by omega
        simp [red,he]
    · simpa [red] using H n

def val {h : ℕ} (L : List (Term h)) (x : W h) : F :=
  (L.map (fun q => q.1 * ∏ i : Fin h, x i ^ q.2 i)).sum

def limit {h : ℕ} (L : List (Term h)) (c : ℕ) : Prop :=
  ∀ q ∈ L, (∑ i : Fin h, q.2 i) ≤ c

def good {h : ℕ} (t : Fin h → Bool) (f : W h → F) : Finset (W h) :=
  univ.filter (fun x => (∀ i, x i ∈ dom (t i)) ∧ f x ≠ 0)

theorem goodMem {h : ℕ} (t : Fin h → Bool) (f : W h → F) (x : W h) :
    x ∈ good t f ↔ (∀ i, x i ∈ dom (t i)) ∧ f x ≠ 0 := by simp [good]

def headTerms {h : ℕ} (t : Bool) (d : ℕ) (L : List (Term (h+1))) : List (Term h) :=
  (L.filter (fun q => red t (q.2 0) = d)).map (fun q => (q.1,fun i => q.2 i.succ))

theorem headLimit {h c d : ℕ} {t : Bool} {L : List (Term (h+1))}
    (hl : limit L c) (hex : ∃ q ∈ L, red t (q.2 0) = d) :
    d ≤ c ∧ limit (headTerms t d L) (c-d) := by
  have hh (q : Term (h+1)) (hq : q ∈ L) (he : red t (q.2 0) = d) :
      d + ∑ i : Fin h, q.2 i.succ ≤ c := by
    have hq' := hl q hq
    rw [Fin.sum_univ_succ] at hq'
    have hd := (redBound t (q.2 0)).2
    omega
  refine ⟨?_,?_⟩
  · obtain ⟨q,hq,he⟩ := hex
    exact (Nat.le_add_right _ _).trans (hh q hq he)
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hs := List.mem_filter.mp hr
    have hb := hh r hs.1 (of_decide_eq_true hs.2)
    exact Nat.le_sub_of_add_le' hb

theorem termsSplit {h : ℕ} (L : List (Term (h+1))) (t : Bool)
    (x : F) (hx : x ∈ dom t) (y : W h) :
    val L (Fin.cons x y) = ∑ d ∈ range (sz t), val (headTerms t d L) y * x^d := by
  induction L with
  | nil => simp [val,headTerms]
  | cons q L ih =>
    let e := red t (q.2 0)
    have he : e ∈ range (sz t) := mem_range.mpr (redBound t _).1
    have hval (d : ℕ) : val (headTerms t d (q::L)) y =
        (if e=d then q.1 * ∏ i : Fin h, y i ^ q.2 i.succ else 0) +
          val (headTerms t d L) y := by
      by_cases h : e=d <;> simp [headTerms,val,List.filter_cons,e] at h ⊢ <;> simp [h]
    rw [show (∑ d ∈ range (sz t), val (headTerms t d (q::L)) y * x^d) =
        (∑ d ∈ range (sz t), (if e=d then q.1 * ∏ i : Fin h, y i ^ q.2 i.succ else 0)*x^d) +
        val L (Fin.cons x y) by simp only [hval,add_mul,sum_add_distrib,ih]]
    rw [val,List.map_cons,List.sum_cons,Fin.prod_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [redPow t x hx]
    have hh : (∑ d ∈ range (sz t),
      (if e = d then q.1 * ∏ i : Fin h, y i ^ q.2 i.succ else 0) * x^d) =
        (q.1 * ∏ i : Fin h, y i ^ q.2 i.succ) * x^e := by
      rw [sum_eq_single e]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
      · exact fun hz => (hz he).elim
    rw [hh]
    change q.1 * (x^e * (∏ i : Fin h, y i ^ q.2 i.succ)) + val L (Fin.cons x y) = _
    ring

theorem termZero {h : ℕ} (t : Bool) (d : ℕ) (L : List (Term (h+1)))
    (he : ¬∃ q ∈ L, red t (q.2 0) = d) (y : W h) :
    val (headTerms t d L) y = 0 := by
  have hf : L.filter (fun q => red t (q.2 0) = d) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    have ht := List.mem_filter.mp hq
    exact he ⟨q,ht.1,of_decide_eq_true ht.2⟩
  simp [val,headTerms,hf]

theorem rootBound (t : Bool) (a b c : F) (d : Fin 3)
    (hd : d.val < sz t) (hn : (![a,b,c] : Fin 3 → F) d ≠ 0)
    (hz : ∀ i : Fin 3, d < i → (![a,b,c] : Fin 3 → F) i = 0) :
    sz t - d.val ≤ ((dom t).filter (fun x => a + b*x + c*x^2 ≠ 0)).card := by
  revert t a b c d
  decide +kernel

theorem rootRange (t : Bool) (a : ℕ → F) (d : ℕ) (hd : d < sz t) (hn : a d ≠ 0)
    (hz : ∀ i, d < i → i < sz t → a i = 0) :
    sz t - d ≤ ((dom t).filter (fun x => ∑ i ∈ range (sz t), a i*x^i ≠ 0)).card := by
  let e : Fin 3 := ⟨d,(show sz t ≤ 3 by cases t <;> decide).trans_lt' hd⟩
  have hsz : sz t = 2 ∨ sz t = 3 := by cases t <;> decide
  rcases hsz with h|h
  · let A (i : ℕ) := if i < 2 then a i else 0
    have hvec (i : Fin 3) : (![a 0,a 1,0] : Fin 3 → F) i = A i.val := by
      fin_cases i <;> rfl
    have H := rootBound t (a 0) (a 1) 0 e hd (by
      rw [hvec]
      dsimp only [A,e]
      rwa [if_pos (show d < 2 by omega)]) (by
        intro i hi
        rw [hvec]
        dsimp only [A]
        by_cases hi' : i.val < 2
        · rw [if_pos hi']
          exact hz i.val hi (by omega)
        · rw [if_neg hi'])
    simpa only [h,sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add,zero_mul,add_zero,e] using H
  · rw [h]
    have H := rootBound t (a 0) (a 1) (a 2) e hd (by
      have H : (![a 0,a 1,a 2] : Fin 3 → F) e = a d := by
        have he (i : Fin 3) : (![a 0,a 1,a 2] : Fin 3 → F) i = a i.val := by
          fin_cases i <;> rfl
        exact he e
      rwa [H]) (by
        intro i hi
        have he (j : Fin 3) : (![a 0,a 1,a 2] : Fin 3 → F) j = a j.val := by
          fin_cases j <;> rfl
        rw [he]
        exact hz i hi (by simpa [h] using i.isLt))
    simpa only [h,e,sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add] using H

theorem extendCount {h : ℕ} (t : Fin (h+1) → Bool) (f : W (h+1) → F)
    (S : Finset (W h)) (g : ℕ)
    (hS : ∀ y ∈ S, ∀ i, y i ∈ dom (t i.succ))
    (hg : ∀ y ∈ S, g ≤ ((dom (t 0)).filter (fun x => f (Fin.cons x y) ≠ 0)).card) :
    S.card * g ≤ (good t f).card := by
  let A (y : W h) := (dom (t 0)).filter (fun x => f (Fin.cons x y) ≠ 0)
  let e (y : W h) : F ↪ W (h+1) := ⟨fun x => Fin.cons x y, fun x z he =>
    by simpa using congrFun he 0⟩
  let B (y : W h) := (A y).map (e y)
  have hdis : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (B a) (B b) := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨x,_,hx⟩ := mem_map.mp ha
    obtain ⟨y,_,hy⟩ := mem_map.mp hb
    have he : (Fin.cons x a : W (h+1)) = Fin.cons y b := by
      change e a x = e b y
      exact hx.trans hy.symm
    exact hab (funext fun i => by simpa using congrFun he i.succ)
  calc
    S.card * g = ∑ y ∈ S, g := by simp
    _ ≤ ∑ y ∈ S, (B y).card := sum_le_sum (fun y hy => by simpa [B,A] using hg y hy)
    _ = (S.biUnion B).card := (card_biUnion hdis).symm
    _ ≤ (good t f).card := card_le_card (by
      intro z hz
      obtain ⟨y,hy,hz⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      have hx' := mem_filter.mp hx
      apply (goodMem t f _).mpr
      refine ⟨?_,hx'.2⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (Fin.cons x y : W (h+1)) 0 ∈ _
        simpa using hx'.1
      · change (Fin.cons x y : W (h+1)) j.succ ∈ _
        simpa using hS y hy j)

theorem gridBound {h : ℕ} (t : Fin h → Bool) (L : List (Term h)) (c : ℕ)
    (hl : limit L c) (hgood : (good t (val L)).Nonempty) :
    ∃ a b : ℕ, a ≤ ∑ i, free (t i) ∧
      (∑ i, (sz (t i)-1)) ≤ c + 2*a + b ∧
      3^a * 2^b ≤ (good t (val L)).card := by
  induction h generalizing c with
  | zero =>
    refine ⟨0,0,by simp,by simp,?_⟩
    simpa using card_pos.mpr hgood
  | succ h ih =>
    let A := (range (sz (t 0))).filter (fun d =>
      (good (fun i : Fin h => t i.succ) (val (headTerms (t 0) d L))).Nonempty)
    have ha : A.Nonempty := by
      obtain ⟨z,hz⟩ := hgood
      have hz := (goodMem t (val L) z).mp hz
      let y : W h := fun i => z i.succ
      by_contra he
      apply hz.2
      have hc : Fin.cons (z 0) y = z := Fin.cons_self_tail z
      rw [← hc,termsSplit L (t 0) (z 0) (hz.1 0) y]
      apply sum_eq_zero
      intro d hd
      have hh : val (headTerms (t 0) d L) y = 0 := by
        by_contra hn
        apply he
        refine ⟨d,mem_filter.mpr ⟨hd,y,(goodMem _ _ _).2 ⟨?_,hn⟩⟩⟩
        exact fun i => hz.1 i.succ
      rw [hh,zero_mul]
    let d := A.max' ha
    have hd := mem_filter.mp (max'_mem A ha)
    have hds := mem_range.mp hd.1
    have hlim := headLimit (t:=t 0) (d:=d) hl (by
      obtain ⟨y,hy⟩ := hd.2
      by_contra hn
      exact ((goodMem _ _ _).1 hy).2 (termZero _ _ _ hn y))
    let S := good (fun i : Fin h => t i.succ) (val (headTerms (t 0) d L))
    obtain ⟨a,b,ha',hb,hcard⟩ := ih (fun i => t i.succ) _ (c-d) hlim.2 hd.2
    let g := sz (t 0)-d
    have hmul : S.card * g ≤ (good t (val L)).card := by
      apply extendCount
      · intro y hy
        exact ((goodMem _ _ _).1 hy).1
      · intro y hy
        refine (rootRange (t 0) (fun i => val (headTerms (t 0) i L) y) d hds
          ((goodMem _ _ _).1 hy).2 (fun i hi hi' => ?_)).trans (card_le_card ?_)
        · by_contra hn
          have hm : i ∈ A := mem_filter.mpr ⟨mem_range.mpr hi',
            y,(goodMem _ _ _).2 ⟨((goodMem _ _ _).1 hy).1,hn⟩⟩
          exact (not_le_of_gt hi) (le_max' _ _ hm)
        · intro x hx
          have hmem := mem_filter.mp hx
          exact mem_filter.mpr ⟨hmem.1,by
            rw [termsSplit L (t 0) x hmem.1 y]
            exact hmem.2⟩
    have hbnd := Nat.mul_le_mul_right g hcard |>.trans hmul
    have hgs : g=1 ∨ g=2 ∨ g=3 := by
      have hs : sz (t 0) ≤ 3 := by cases t 0 <;> decide
      omega
    have hc := hlim.1
    have hf0 : 0 ≤ free (t 0) := Nat.zero_le _
    dsimp only [g] at hgs
    simp only [Fin.sum_univ_succ]
    rcases hgs with hg|hg|hg
    · exact ⟨a,b,by omega,by omega,by simpa [g,hg] using hbnd⟩
    · exact ⟨a,b+1,by omega,by omega,by simpa [g,hg,pow_succ,mul_assoc] using hbnd⟩
    · have hf : free (t 0) = 1 := by
        cases he : t 0
        · simp [he,free]
        · simp [he,sz] at hg
          omega
      refine ⟨a+1,b,by omega,by omega,?_⟩
      simpa only [g,hg,pow_succ,mul_right_comm] using hbnd

theorem minCost (u d a b : ℕ) (hu : a ≤ u) (hp : d ≤ 2*a+b) :
    3^(min u (d/2)) * 2^(d-2*min u (d/2)) ≤ 3^a*2^b := by
  let m := min u (d/2)
  have hm : 2*m ≤ d := by have := min_le_right u (d/2); omega
  by_cases ha : a ≤ m
  · have h₁ : d-2*m + 2*(m-a) ≤ b := by omega
    have h₂ : (3:ℕ)^(m-a) ≤ 2^(2*(m-a)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    calc
      _ = 3^a * (3^(m-a) * 2^(d-2*m)) := by
        rw [← mul_assoc,← pow_add,show a+(m-a)=m by omega]
      _ ≤ 3^a * (2^(2*(m-a)) * 2^(d-2*m)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ h₂)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · have h₁ : m < a := Nat.lt_of_not_ge ha
    have he : m = d/2 := by dsimp [m]; omega
    have h₂ : d-2*m ≤ 1 := by omega
    calc
      _ ≤ 3^m*2^1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h₂)
      _ ≤ 3^m*3 := by omega
      _ ≤ 3^a*2^b := by
        rw [← pow_succ]
        exact (Nat.pow_le_pow_right (by decide) h₁).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem evalTerms {h : ℕ} (p : P h) :
    ∃ L : List (Term h), limit L p.totalDegree ∧ ∀ x : W h, val L x = MvPolynomial.eval x p := by
  let v (s : Fin h →₀ ℕ) : Term h := (p.coeff s,s)
  refine ⟨p.support.toList.map v,?_,?_⟩
  · intro q hq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    have he := MvPolynomial.le_totalDegree (mem_toList.mp hs)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
    exact he
  · intro x
    simp only [val,List.map_map,Function.comp_def,v]
    rw [MvPolynomial.eval_eq',sum_map_toList]

def colors {A : Type} [Add A] {k h : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val) (x : Fin k → A) (z : Fin h → A) :
    Fin k ⊕ Fin h → A
  | Sum.inl i => x i
  | Sum.inr i => (match he : p i with
      | Sum.inl j => x j
      | Sum.inr j => colors p hp x z (Sum.inr j)) + z i
termination_by w => w.elim (fun _ => 0) Fin.val
decreasing_by exact hp _ _ he

theorem colorsPin {A : Type} [Add A] {k h : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val) (x : Fin k → A) (z : Fin h → A)
    (i : Fin k) : colors p hp x z (Sum.inl i) = x i := by rw [colors]

theorem colorsStep {A : Type} [Add A] {k h : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val) (x : Fin k → A) (z : Fin h → A)
    (i : Fin h) : colors p hp x z (Sum.inr i) = colors p hp x z (p i) + z i := by
  rw [colors]
  split <;> simp [*,colorsPin]

theorem colorsMap {A B : Type} [Add A] [Add B] {k h : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val) (x : Fin k → A) (z : Fin h → A)
    (g : A → B) (hg : ∀ a b, g (a+b) = g a + g b) :
    ∀ w, g (colors p hp x z w) = colors p hp (g ∘ x) (g ∘ z) w := by
  have H (i : Fin h) : g (colors p hp x z (Sum.inr i)) = colors p hp (g ∘ x) (g ∘ z) (Sum.inr i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [colorsStep,colorsStep,hg]
      congr 1
      cases he : p i with
      | inl j => simp [colorsPin]
      | inr j => exact ih j (hp i j he)
  rintro (i|i)
  · simp [colorsPin]
  · exact H i

theorem colorsDegree {k h : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val) (x : Fin k → F) :
    ∀ w, (colors p hp (MvPolynomial.C ∘ x) (MvPolynomial.X : Fin h → P h) w).totalDegree ≤ 1 := by
  have H (i : Fin h) :
      (colors p hp (MvPolynomial.C ∘ x) (MvPolynomial.X : Fin h → P h) (Sum.inr i)).totalDegree ≤ 1 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [colorsStep]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      cases he : p i with
      | inl j => simp [colorsPin]
      | inr j => exact ih j (hp i j he)
  rintro (i|i)
  · simp [colorsPin]
  · exact H i

abbrev E := (ZMod.finEquiv 3).toEquiv

theorem cardColor {k h : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val) (x : Fin k → Fin 3)
    (S : Finset (Fin h → F)) (B : Finset ((Fin k ⊕ Fin h) → Fin 3))
    (hB : ∀ y, y ∈ B → ∀ i, y (Sum.inl i) = x i)
    (he : ∀ z, z ∈ S ↔ (fun i => E.symm (colors p hp (E ∘ x) z i)) ∈ B) :
    S.card = B.card := by
  classical
  let g (z : Fin h → F) (i : Fin k ⊕ Fin h) := E.symm (colors p hp (E ∘ x) z i)
  have hstep (z : Fin h → F) (i : Fin h) :
      E (g z (Sum.inr i)) = E (g z (p i)) + z i := by simp [g,colorsStep]
  have hin : Function.Injective g := by
    intro a b hab
    funext i
    have H := hstep a i
    rw [hab,hstep b i] at H
    exact (add_left_cancel H).symm
  have hsurj (y : (Fin k ⊕ Fin h) → Fin 3) (hy : y ∈ B) : ∃ z, g z = y := by
    let z (i : Fin h) := E (y (Sum.inr i)) - E (y (p i))
    have H (i : Fin h) : g z (Sum.inr i) = y (Sum.inr i) := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        apply E.injective
        rw [hstep]
        dsimp only [z]
        have hh : g z (p i) = y (p i) := by
          cases he' : p i with
          | inl j => simp [g,colorsPin,hB y hy j]
          | inr j => exact ih j (hp i j he')
        rw [hh]
        abel
    refine ⟨z,funext ?_⟩
    rintro (i|i)
    · simp [g,colorsPin,hB y hy i]
    · exact H i
  have hi : S.image g = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (he z).1 hz
    · intro hy
      obtain ⟨z,rfl⟩ := hsurj y hy
      exact mem_image.mpr ⟨z,(he z).2 hy,rfl⟩
  rw [← hi,card_image_of_injective _ hin]

theorem forbids {k h m : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (hp : ∀ v w, p v = Sum.inr w → w.val < v.val)
    (x : Fin k → Fin 3) (L : Fin h → Finset (Fin 3))
    (A : Finset (Fin m)) (ends : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h)) :
    ∃ Q : P h, Q.totalDegree ≤ A.card + ∑ i, (3-(L i).card) ∧
      ∀ z, let y := fun i => E.symm (colors p hp (E ∘ x) z i)
        MvPolynomial.eval z Q ≠ 0 ↔
          (∀ i, y (Sum.inr i) ∈ L i) ∧ ∀ j ∈ A, y (ends j).1 ≠ y (ends j).2 := by
  classical
  let w := colors p hp (MvPolynomial.C ∘ E ∘ x) (MvPolynomial.X : Fin h → P h)
  let D (i : Fin h) := univ \ L i
  let R (i : Fin h) := ∏ j ∈ D i, (w (Sum.inr i) - MvPolynomial.C (E j))
  let S := ∏ j ∈ A, (w (ends j).1 - w (ends j).2)
  have hw (i) : (w i).totalDegree ≤ 1 := colorsDegree p hp (E ∘ x) i
  have hsub {a b : P h} (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
      (a-b).totalDegree ≤ 1 := by
    rw [show a-b = a + MvPolynomial.C (-1 : F) * b by
      rw [map_neg,map_one]; ring]
    apply (MvPolynomial.totalDegree_add _ _).trans
    refine max_le ha ((MvPolynomial.totalDegree_mul _ _).trans ?_)
    simpa only [MvPolynomial.totalDegree_C,zero_add] using hb
  have hr (i : Fin h) : (R i).totalDegree ≤ 3-(L i).card := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ j ∈ D i, 1 := sum_le_sum (fun j _ => hsub (hw _) (by simp))
      _ = _ := by simp [D,card_sdiff]
  have hs : S.totalDegree ≤ A.card := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ j ∈ A, 1 := sum_le_sum (fun j _ => hsub (hw _) (hw _))
      _ = _ := by simp
  refine ⟨S * ∏ i, R i,(MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add hs ((MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum (fun i _ => hr i)))),?_⟩
  intro z y
  have hv (i) : MvPolynomial.eval z (w i) = E (y i) := by
    rw [show E (y i) = colors p hp (E ∘ x) z i by simp [y]]
    have H := colorsMap p hp (MvPolynomial.C ∘ E ∘ x) (MvPolynomial.X : Fin h → P h)
      (MvPolynomial.eval z) (fun a b => map_add _ _ _) i
    simpa only [Function.comp_def,MvPolynomial.eval_C,MvPolynomial.eval_X,w] using H
  simp only [map_mul,map_prod,map_sub,MvPolynomial.eval_C,hv,mul_ne_zero_iff,prod_ne_zero_iff,
    sub_ne_zero,Equiv.apply_eq_iff_eq,mem_univ,true_implies,R,S,D,mem_sdiff,true_and]
  constructor
  · rintro ⟨hS,hR⟩
    exact ⟨fun i => by by_contra hn; exact hR i _ hn rfl,hS⟩
  · rintro ⟨hR,hS⟩
    refine ⟨hS,fun i j hj he => ?_⟩
    exact hj (E.injective he ▸ hR i)

theorem smallCard (h a : ℕ) (ha : a ≤ h) :
    ((univ : Finset (Fin h)).filter (fun i => i.val < a)).card = a := by
  by_cases he : a = h
  · subst a
    simp
  · have hl : a < h := lt_of_le_of_ne ha he
    have H : ((univ : Finset (Fin h)).filter (fun i => i.val < a)) = Iio (⟨a,hl⟩ : Fin h) := by
      ext i
      simp [Fin.lt_def]
    rw [H,Fin.card_Iio]

end
end PEqualNP.Outside.L_meta_61208

open Finset PEqualNP.Outside.L_meta_61208 in
set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_meta_61208 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let C := Fin 3
let floorCount := fun (b u c : ℕ) =>
  let d := b + 2*u - c
  let a := min u (d / 2)
  3^a * 2^(d - 2*a)
let cost := fun {h m : ℕ} (A : Finset (Fin m)) (L : Fin h → Finset C) =>
  A.card + ∑ v : Fin h, (3 - (L v).card)
let count := fun {k h m : ℕ} (p : Fin h → Fin k ⊕ Fin h)
    (ends : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h))
    (T : Finset (Fin h)) (A : Finset (Fin m)) (x : Fin k → C) (L : Fin h → Finset C) =>
  ((Finset.univ : Finset ((Fin k ⊕ Fin h) → C)).filter (fun y =>
    (∀ i, y (Sum.inl i) = x i) ∧ (∀ v, y (Sum.inr v) ∈ L v) ∧
    (∀ v ∈ T, y (Sum.inr v) ≠ y (p v)) ∧
    ∀ j ∈ A, y (ends j).1 ≠ y (ends j).2)).card
(∀ k h m : ℕ, ∀ (p : Fin h → Fin k ⊕ Fin h)
  (ends : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h)),
  (∀ v w, p v = Sum.inr w → w.val < v.val) →
  ∀ (T : Finset (Fin h)) (A : Finset (Fin m)) (x : Fin k → C) (L : Fin h → Finset C),
    0 < count p ends T A x L →
    floorCount T.card (h - T.card) (cost A L) ≤ count p ends T A x L) ∧
∀ b u c : ℕ, c ≤ b + 2*u →
  let h := b + u
  let p : Fin h → Fin 1 ⊕ Fin h := fun _ => Sum.inl 0
  let ends : Fin 0 → (Fin 1 ⊕ Fin h) × (Fin 1 ⊕ Fin h) := Fin.elim0
  ∃ (T : Finset (Fin h)) (L : Fin h → Finset C),
    T.card = b ∧ cost (∅ : Finset (Fin 0)) L = c ∧
    count p ends T ∅ (fun _ => 0) L = floorCount b u c := by
  intro C floorCount cost count
  classical
  constructor
  · intro k h m p ends hp T A x L hn
    let t (i : Fin h) : Bool := decide (i ∈ T)
    obtain ⟨Q,hdeg,hQ⟩ := forbids p hp x L A ends
    obtain ⟨Q',hQ',hval⟩ := evalTerms Q
    let B : Finset ((Fin k ⊕ Fin h) → Fin 3) :=
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      univ.filter (fun y =>
        (∀ i, y (Sum.inl i) = x i) ∧ (∀ v, y (Sum.inr v) ∈ L v) ∧
        (∀ v ∈ T, y (Sum.inr v) ≠ y (p v)) ∧ ∀ j ∈ A, y (ends j).1 ≠ y (ends j).2)
    have hc : (good t (val Q')).card = B.card := by
      apply cardColor p hp x
      · intro y hy
        simpa only [B,mem_filter,mem_univ,true_and] using (show y ∈ B → _ from fun hz => by
          simp only [B,mem_filter,mem_univ,true_and] at hz
          exact hz.1) hy
      · intro z
        have hQi := hQ z
        dsimp only at hQi
        rw [goodMem,hval,hQi]
        simp only [B,mem_filter,mem_univ,true_and,colorsPin,Function.comp_apply,Equiv.symm_apply_apply]
        have hdom : (∀ i, z i ∈ dom (t i)) ↔ ∀ i ∈ T,
            E.symm (colors p hp (E ∘ x) z (Sum.inr i)) ≠ E.symm (colors p hp (E ∘ x) z (p i)) := by
          simp only [domMem,t,decide_eq_true_eq,ne_eq,Equiv.apply_eq_iff_eq,colorsStep]
          exact forall_congr' (fun i => imp_congr_right (fun _ => not_congr (show
            z i = 0 ↔ colors p hp (E ∘ x) z (p i) + z i = colors p hp (E ∘ x) z (p i) from
            ⟨fun hz => by simp [hz],fun hz => add_left_cancel (hz.trans (add_zero _).symm)⟩)))
        rw [hdom]
        tauto
    have hpos : (good t (val Q')).Nonempty := card_pos.mp (by rw [hc]; exact hn)
    obtain ⟨a,b,ha,hb,hcard⟩ := gridBound t Q' (cost A L)
      (fun q hq => (hQ' q hq).trans hdeg) hpos
    have hfree : (∑ i, free (t i)) = h-T.card := by
      simp only [free,t,decide_eq_true_eq]
      have H' (i : Fin h) : (if i ∈ T then 0 else 1 : ℕ) = if i ∉ T then 1 else 0 := by
        by_cases hi : i ∈ T <;> simp [hi]
      simp only [H']
      rw [← sum_filter]
      have H : (univ.filter (fun i : Fin h => i ∉ T)) = univ \ T := by ext i; simp
      simp [H,card_sdiff]
    have hs : (∑ i, (sz (t i)-1)) = T.card + 2*(h-T.card) := by
      have H (i) : sz (t i)-1 = 1 + free (t i) := by cases t i <;> decide
      have H' : (∑ _ : Fin h, (1 : ℕ)) = h := by simp
      rw [show (∑ i, (sz (t i)-1)) = ∑ i, (1 + free (t i)) from sum_congr rfl (fun i _ => H i)]
      rw [sum_add_distrib,H',hfree]
      have ht : T.card ≤ h := by simpa using card_le_univ T
      omega
    rw [hfree] at ha
    rw [hs] at hb
    change _ ≤ B.card
    rw [← hc]
    exact (minCost (h-T.card) (T.card+2*(h-T.card)-cost A L) a b ha (by omega)).trans hcard
  · intro b u c hc
    dsimp only
    let h := b+u
    let d := b+2*u-c
    let a := min u (d/2)
    let e := d-2*a
    have hau : a ≤ u := min_le_left _ _
    have had : 2*a ≤ d := by have H := min_le_right u (d/2); omega
    have hae : a+e ≤ h := by
      dsimp [h,d,e,a] at *
      omega
    let U : Finset (Fin h) := univ.filter (fun i => i.val < u)
    let T := univ \ U
    let M : Finset (Fin h) := univ.filter (fun i => i.val < a)
    let N : Finset (Fin h) := (univ.filter (fun i => i.val < a+e)) \ M
    have hU : U.card = u := smallCard h u (by omega)
    have hT : T.card = b := by simp [T,card_sdiff,hU,h]
    have hM : M.card = a := smallCard h a (by omega)
    have hN : N.card = e := by
      rw [show N = _ \ M from rfl,card_sdiff_of_subset]
      · rw [smallCard _ _ hae,hM]
        omega
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (Nat.le_add_right _ _)⟩
    have hMN : Disjoint M N := by
      apply disjoint_left.mpr
      intro i hi hn
      exact (mem_sdiff.mp hn).2 hi
    let g (i : Fin h) : ℕ := if i ∈ M then 3 else if i ∈ N then 2 else 1
    let l (i : Fin h) : ℕ := g i + if i ∈ T then 1 else 0
    have hl (i) : l i ≤ 3 := by
      have hm : i ∈ M → i ∉ T := by
        intro hi ht
        exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le hau⟩)
      by_cases hi : i ∈ M <;> by_cases ht : i ∈ T <;>
        simp [l,g,hi,ht,hm] at * <;> split <;> omega
    let L (i : Fin h) : Finset (Fin 3) := univ.filter (fun j => j.val < l i)
    have hL (i) : (L i).card = l i := smallCard _ _ (hl i)
    have hz (i) : (0 : Fin 3) ∈ L i := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change 0 < l i
      simp only [l,g]
      split <;> (try split) <;> omega
    let S (i : Fin h) := if i ∈ T then (L i).erase 0 else L i
    have hS (i) : (S i).card = g i := by
      by_cases hi : i ∈ T
      · simp [S,hi,card_erase_of_mem (hz i),hL,l]
      · simp [S,hi,hL,l]
    refine ⟨T,L,hT,?_,?_⟩
    · have hsum : (∑ i, (3-(L i).card)) = c := by
        have hsum (i) : (3-(L i).card) + ((if i ∈ M then 2 else 0) +
            (if i ∈ N then 1 else 0) + (if i ∈ T then 1 else 0)) = 2 := by
          rw [hL]
          have hmt : i ∈ M → i ∉ T := by
            intro hi ht
            exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le hau⟩)
          by_cases hM' : i ∈ M
          · have hN' : i ∉ N := fun hh => disjoint_left.mp hMN hM' hh
            simp [l,g,hM',hN',hmt hM']
          · by_cases hN' : i ∈ N <;> by_cases hT' : i ∈ T <;> simp [l,g,hM',hN',hT']
        have H := sum_congr (s₁:=(univ : Finset (Fin h))) rfl (fun i _ => hsum i)
        simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H
        have eqf (V : Finset (Fin h)) : univ.filter (fun i => i ∈ V) = V := by ext i; simp
        rw [eqf M,eqf N,eqf T,hM,hN,hT] at H
        dsimp [h,d,e] at *
        omega
      simpa [cost] using hsum
    · have hprod : ∏ i, (S i).card = 3^a * 2^e := by
        have hg (i) : g i = (if i ∈ M then 3 else 1) * (if i ∈ N then 2 else 1) := by
          by_cases hM' : i ∈ M
          · have hN' : i ∉ N := fun hh => disjoint_left.mp hMN hM' hh
            simp [g,hM',hN']
          · by_cases hN' : i ∈ N <;> simp [g,hM',hN']
        simp only [hS,hg,prod_mul_distrib,prod_ite,prod_const,one_pow,mul_one]
        have eqf (V : Finset (Fin h)) : univ.filter (fun i => i ∈ V) = V := by ext i; simp
        rw [eqf M,eqf N,hM,hN]
      let B : Finset ((Fin 1 ⊕ Fin h) → Fin 3) :=
        univ.filter (fun y => (∀ i, y (Sum.inl i) = 0) ∧ ∀ i, y (Sum.inr i) ∈ S i)
      change _ = 3^a * 2^e
      have hb : ∃ f : (Fin h → Fin 3) → ((Fin 1 ⊕ Fin h) → Fin 3),
          Function.Injective f ∧ (Fintype.piFinset S).image f = B := by
        refine ⟨fun y => Sum.elim (fun _ => 0) y,?_ ,?_⟩
        · intro y z he
          exact funext fun i => congrFun he (Sum.inr i)
        · ext y
          simp only [mem_image,Fintype.mem_piFinset,B,mem_filter,mem_univ,true_and]
          constructor
          · rintro ⟨z,hz,rfl⟩
            exact ⟨fun _ => rfl,hz⟩
          · rintro ⟨hp,hy⟩
            refine ⟨fun i => y (Sum.inr i),hy,funext ?_⟩
            rintro (i|i)
            · exact (hp i).symm
            · rfl
      obtain ⟨f,hin,hf⟩ := hb
      have hB : B.card = 3^a * 2^e := by rw [← hf,card_image_of_injective _ hin,Fintype.card_piFinset,hprod]
      refine Eq.trans ?_ hB
      apply congrArg Finset.card
      ext y
      simp only [B,mem_filter,mem_univ,true_and]
      have H (i) : y (Sum.inr i) ∈ S i ↔ y (Sum.inr i) ∈ L i ∧
          (i ∈ T → y (Sum.inr i) ≠ 0) := by
        by_cases hi : i ∈ T <;> simp [S,hi,mem_erase,and_comm]
      simp only [H,forall_and]
      constructor
      · rintro ⟨hp,hl,hr,_⟩
        exact ⟨hp,hl,fun i hi => by simpa only [hp] using hr i hi⟩
      · rintro ⟨hp,hl,hr⟩
        exact ⟨hp,hl,(fun i hi => by simpa only [hp] using hr i hi),fun j => Fin.elim0 j⟩
