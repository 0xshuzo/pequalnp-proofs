import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

namespace PEqualNP.Outside.L_lib_1896

open Finset

abbrev V (r : ℕ) := Bool ⊕ Fin r
abbrev M (r : ℕ) := Finset (V r)
abbrev Q (r : ℕ) := M r × M r

def bit {r} (s : M r) (v : V r) : Bool := decide (v ∈ s)

def masks (r : ℕ) : (Bool × Bool × (Fin r → Bool)) ≃ M r where
  toFun t := univ.filter fun v => Sum.elim (fun b => if b then t.2.1 else t.1) t.2.2 v
  invFun s := (bit s (.inl false), bit s (.inl true), fun i => bit s (.inr i))
  left_inv := by rintro ⟨a,b,f⟩; simp [bit, Function.comp_def]
  right_inv := by
    intro s
    apply Finset.ext
    rintro (b|i)
    · change _ ∈ univ.filter _ ↔ _
      rw [mem_filter]
      cases b <;> simp [bit]
    · change _ ∈ univ.filter _ ↔ _
      rw [mem_filter]
      simp [bit]

def ok {r} (q : Q r) (v : V r) (a : Bool) : Prop :=
  (v ∈ q.1 → a = true) ∧ (v ∈ q.2 → a = false)

def coeff (a b : Bool) : ℚ := if a = b then 2 else 1

open scoped Classical

noncomputable def leaf {r} (q : Q r) (a b : Bool) (i : Fin r) (c : Bool) : ℚ :=
  if ok q (.inr i) c then coeff a c * coeff b c else 0

noncomputable def cell {r} (q : Q r) (a b : Bool) : ℚ :=
  if ok q (.inl false) a ∧ ok q (.inl true) b then
    ∏ i, (leaf q a b i false + leaf q a b i true) else 0

def matchC {r} (X : M r) := decide (Sum.inl false ∈ X ↔ Sum.inl true ∈ X)

noncomputable def weight {r} (q : Q r) (X : M r) : ℚ :=
  if q.1 ⊆ X ∧ Disjoint q.2 X then
    ∏ i : Fin r, coeff (bit X (.inl false)) (bit X (.inr i)) *
      coeff (bit X (.inl true)) (bit X (.inr i)) else 0

theorem aggregation {r} (q : Q r) (F : Bool → ℚ) :
    ∑ X, weight q X * F (matchC X) =
    (cell q false false + cell q true true) * F true +
    (cell q false true + cell q true false) * F false := by
  classical
  rw [← (masks r).sum_comp]
  simp only [Fintype.sum_prod_type]
  have h (a b : Bool) :
      ∑ f : Fin r → Bool, weight q (masks r (a,b,f)) * F (matchC (masks r (a,b,f))) =
      cell q a b * F (decide (a = b)) := by
    have hb (f : Fin r → Bool) : matchC (masks r (a,b,f)) = decide (a = b) := by
      cases a <;> cases b <;> simp [matchC, masks]
    simp_rw [hb]
    rw [← sum_mul]
    congr 1
    have hc (f : Fin r → Bool) :
        q.1 ⊆ masks r (a,b,f) ∧ Disjoint q.2 (masks r (a,b,f)) ↔
        (ok q (.inl false) a ∧ ok q (.inl true) b) ∧ ∀ i, ok q (.inr i) (f i) := by
      simp only [Finset.subset_iff, disjoint_left, masks, Equiv.coe_fn_mk, mem_filter,
        mem_univ, true_and, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.false_eq_true, Bool.true_eq, if_false, if_true, ok, Bool.not_eq_true]
      grind
    simp only [weight, hc]
    by_cases hh : ok q (.inl false) a ∧ ok q (.inl true) b
    · simp only [cell, if_pos hh, hh, true_and]
      simp only [bit, masks, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and, Sum.elim_inl,
        Sum.elim_inr, Bool.false_eq_true, Bool.true_eq, if_false, if_true, Bool.decide_eq_true]
      have he (i : Fin r) : leaf q a b i false + leaf q a b i true = ∑ c, leaf q a b i c := by
        simp [Fintype.sum_bool, add_comm]
      simp_rw [he]
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro f _
      simp [leaf, Fintype.prod_ite_zero]
    · simp [hh, cell]
  simp_rw [h]
  simp [Fintype.sum_bool]
  ring

def pins {r} (q : Q r) := (q.1 ∪ q.2).toRight
def same {r} (q : Q r) (a : Bool) := (if a then q.1 else q.2).toRight
def xval (r t : ℕ) : ℚ := (5/4)^(r-t) / 2^t
def base (r t : ℕ) : ℚ := 2^t * 4^(r-t)
def fac {r} (q : Q r) (a : Bool) : ℚ := 4^(same q a).card

theorem prod_two {r} (s : Finset (Fin r)) (a b : ℚ) :
    (∏ i : Fin r, if i ∈ s then a else b) = a^s.card * b^(r-s.card) := by
  classical
  rw [prod_ite]
  simp [← compl_eq_univ_sdiff, filter_notMem_eq_sdiff, card_compl]

theorem cells {r} (q : Q r) (hd : Disjoint q.1 q.2) (a b : Bool) :
    cell q a b = base r (pins q).card *
      (if ok q (.inl false) a ∧ ok q (.inl true) b then
        (if a = b then xval r (pins q).card * fac q a else 1) else 0) := by
  classical
  unfold cell
  by_cases h : ok q (.inl false) a ∧ ok q (.inl true) b
  · rw [if_pos h, if_pos h]
    have hl (i : Fin r) :
        leaf q a b i false + leaf q a b i true =
        (if i ∈ pins q then 2 else 4) *
        (if a = b then (if i ∈ pins q then (1/2 : ℚ) else 5/4) *
          (if i ∈ same q a then 4 else 1) else 1) := by
      have hh : Sum.inr i ∈ q.1 → Sum.inr i ∉ q.2 := fun ht => Finset.disjoint_left.mp hd ht
      cases a <;> cases b <;> by_cases hp : Sum.inr i ∈ q.1 <;>
        by_cases hn : Sum.inr i ∈ q.2 <;> simp_all [leaf, ok, coeff, pins, same] <;> norm_num
    simp_rw [hl]
    rw [prod_mul_distrib, prod_two]
    by_cases e : a = b
    · simp only [e, ite_true, prod_mul_distrib, prod_two, one_pow, mul_one, base, fac, xval,
        div_pow, mul_div_assoc, one_div, inv_pow]
      ring
    · simp [e, base]
  · simp [h]

noncomputable def E {r} (q : Q r) := cell q false false + cell q true true
noncomputable def D {r} (q : Q r) := cell q false true + cell q true false

def mult (on c : Bool) : ℚ := if on && c then 2 else 1
noncomputable def law {r} (on : Bool) (q : Q r) (X : M r) :=
  weight q X * mult on (matchC X) / (E q * mult on true + D q)

theorem nonneg_cell {r} (q : Q r) (a b : Bool) : 0 ≤ cell q a b := by
  unfold cell
  split <;> try positivity
  apply Finset.prod_nonneg
  intro i _
  unfold leaf coeff
  split_ifs <;> norm_num

theorem total {r} (on : Bool) (q : Q r) :
    ∑ X, weight q X * mult on (matchC X) = E q * mult on true + D q := by
  rw [aggregation]; cases on <;> simp [mult, E, D]

theorem disagree {r} (on : Bool) (q : Q r) :
    (univ.filter (fun X : M r => ¬(Sum.inl false ∈ X ↔ Sum.inl true ∈ X))).sum (law on q) =
      D q / (E q * mult on true + D q) := by
  classical
  rw [sum_filter]
  let f := fun c : Bool => if c then (0 : ℚ) else 1 / (E q * mult on true + D q)
  calc
    _ = ∑ X, weight q X * f (matchC X) := by
      apply sum_congr rfl
      intro X _
      by_cases h : Sum.inl false ∈ X ↔ Sum.inl true ∈ X <;>
        simp [law, f, matchC, h, mult, div_eq_mul_inv]
    _ = _ := by rw [aggregation]; simp [f, D, div_eq_mul_inv]

theorem variation {r} (q : Q r) :
    (∑ X, |law false q X - law true q X|) / 2 =
    D q / (E q + D q) - D q / (2 * E q + D q) := by
  have he : 0 ≤ E q := add_nonneg (nonneg_cell ..) (nonneg_cell ..)
  have hd : 0 ≤ D q := add_nonneg (nonneg_cell ..) (nonneg_cell ..)
  let f := fun c : Bool => |1 / (E q + D q) - mult true c / (2 * E q + D q)|
  have h (X : M r) : |law false q X - law true q X| = weight q X * f (matchC X) := by
    have hw : 0 ≤ weight q X := by
      unfold weight
      split <;> try positivity
      apply prod_nonneg
      intro i _
      unfold coeff
      split_ifs <;> norm_num
    unfold law f
    simp only [mult, Bool.false_and, Bool.false_eq_true, ite_false, mul_one, Bool.true_and,
      Bool.true_eq, ite_true]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_sub_left_distrib, abs_mul, abs_of_nonneg hw]
    ring_nf
  simp_rw [h]
  rw [aggregation]
  change (E q * |1 / _ - 2 / _| + D q * |1 / _ - 1 / _|) / 2 = _
  by_cases hz : E q + D q = 0
  · have ea : E q = 0 := by linarith
    have da : D q = 0 := by linarith
    simp [ea, da]
  · have hp : 0 < E q + D q := lt_of_le_of_ne (add_nonneg he hd) (Ne.symm hz)
    have hp' : 0 < 2 * E q + D q := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_div_iff₀ hp hp').mpr (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hp' hp).mpr (by linarith)))]
    have hp'' : E q * 2 + D q ≠ 0 := by linarith
    field_simp [ne_of_gt hp', hp'', hz]
    ring

theorem xpos (r t : ℕ) : 0 < xval r t := by unfold xval; positivity

theorem xstep {r t : ℕ} (ht : t < r) : xval r t = (5/2) * xval r (t+1) := by
  unfold xval
  have he : r-t = r-(t+1)+1 := by omega
  rw [he, pow_succ, pow_succ (2 : ℚ)]
  ring

theorem xanti {r i j : ℕ} (hi : i ≤ j) (hj : j ≤ r) : xval r j ≤ xval r i := by
  induction j, hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hh := ih (by omega)
    rw [xstep (show j < r by omega)] at hh
    linarith [xpos r (j+1)]

theorem floorBound {r b} (q : Q r) (hd : Disjoint q.1 q.2) (hc : (q.1 ∪ q.2).card ≤ b) :
    E q = 0 ∨ xval r (min r (b-1)) * D q ≤ E q := by
  classical
  let t := (pins q).card
  let k := min r (b-1)
  have ht : t ≤ r := by simpa [t] using (card_le_univ (pins q))
  have hcard : (q.1 ∪ q.2).toLeft.card + t = (q.1 ∪ q.2).card := card_toLeft_add_card_toRight
  have hb : 0 < base r t := by unfold base; positivity
  have hx := xpos r t
  have hf (a : Bool) : 1 ≤ fac q a := one_le_pow₀ (by norm_num)
  have lower (a : Bool) : xval r t ≤ xval r t * fac q a :=
    le_mul_of_one_le_right hx.le (hf a)
  unfold E D
  simp_rw [cells q hd]
  change _ = 0 ∨ xval r k * _ ≤ _
  by_cases htk : t ≤ k
  · have hxk := xanti htk (min_le_left ..)
    have h0 := lower false
    have h1 := lower true
    change base r t * _ + base r t * _ = 0 ∨
      xval r k * (base r t * _ + base r t * _) ≤ base r t * _ + base r t * _
    simp only [← show (pins q).card = t from rfl] at h0 h1
    simp only [← mul_add]
    rw [mul_left_comm]
    simp only [mul_eq_zero, ne_of_gt hb, false_or, mul_le_mul_iff_right₀ hb]
    by_cases a : ok q (.inl false) false <;> by_cases b' : ok q (.inl false) true <;>
      by_cases c : ok q (.inl true) false <;> by_cases d : ok q (.inl true) true <;>
      norm_num [a,b',c,d] <;> first | (right; linarith) | linarith
  · have htk' : t = k+1 := by dsimp [k] at *; omega
    have hem : (q.1 ∪ q.2).toLeft = ∅ := card_eq_zero.mp (by dsimp [k] at *; omega)
    have hall (a b' : Bool) : ok q (.inl a) b' := by
      have hn : Sum.inl a ∉ q.1 ∪ q.2 := by
        rw [← mem_toLeft, hem]; simp
      simp only [mem_union, not_or] at hn
      simp [ok, hn]
    have hn : (pins q).Nonempty := card_pos.mp (by change 0 < t; omega)
    obtain ⟨i, hi⟩ := hn
    have hg (a : Bool) (h : i ∈ same q a) : 4 ≤ fac q a := by
      have hp := card_pos.mpr (show (same q a).Nonempty from ⟨i,h⟩)
      exact le_self_pow₀ (by norm_num) (by omega)
    have hs : 5 ≤ fac q false + fac q true := by
      simp only [pins, mem_toRight, mem_union] at hi
      rcases hi with h|h
      · linarith [hg true (by simpa [same] using h), hf false]
      · linarith [hg false (by simpa [same] using h), hf true]
    right
    simp only [hall, and_self, ite_true, Bool.false_eq_true, ite_false, Bool.true_eq_false,
      mul_one]
    change xval r k * (base r t + base r t) ≤
      base r t * (xval r t * fac q false) + base r t * (xval r t * fac q true)
    rw [xstep (show k < r by omega), ← htk']
    nlinarith [mul_nonneg (mul_nonneg hb.le hx.le) (sub_nonneg.mpr hs)]

def window (r j : ℕ) := (univ : Finset (Fin r)).filter (fun i => i.val < j)
def canon (r b j : ℕ) : Q r :=
  (if 0 < b then {Sum.inl false} else ∅, (window r j).image Sum.inr)

theorem winCard {r j} (h : j ≤ r) : (window r j).card = j := by
  rcases lt_or_eq_of_le h with h|rfl
  · have he : window r j = Iio (⟨j,h⟩ : Fin r) := by ext i; simp [window, Fin.lt_def]
    rw [he, Fin.card_Iio]
  · have he : window j j = univ := by ext i; simp [window, i.isLt]
    simp [he]

theorem canonical {r b j} (hj : j ≤ min r (b-1)) :
    Disjoint (canon r b j).1 (canon r b j).2 ∧
    ((canon r b j).1 ∪ (canon r b j).2).card ≤ b ∧
    E (canon r b j) = xval r j * D (canon r b j) ∧ 0 < D (canon r b j) := by
  classical
  have hwin := winCard (show j ≤ r by omega)
  have hd : Disjoint (canon r b j).1 (canon r b j).2 := by
    by_cases h : 0 < b <;> simp [canon, h]
  refine ⟨hd, ?_, ?_⟩
  · rw [card_union_of_disjoint hd]
    simp only [canon, card_image_of_injective _ Sum.inr_injective, hwin]
    split <;> simp <;> omega
  have hpin : pins (canon r b j) = window r j := by
    apply Finset.ext
    intro i
    by_cases h : 0 < b <;> simp [pins, canon, h]
  have ht : fac (canon r b j) true = 1 := by
    have he : same (canon r b j) true = ∅ := by
      apply Finset.ext
      intro i
      by_cases h : 0 < b <;> simp [same, canon, h]
    simp [fac, he]
  have hb' : 0 < base r j := by unfold base; positivity
  unfold E D
  simp_rw [cells _ hd, hpin, hwin]
  by_cases h : 0 < b
  · simp [ok, canon, h, fac, same] at ht ⊢
    simp [ht, hb', mul_comm]
  · have hj0 : j = 0 := by omega
    subst j
    have he : window r 0 = ∅ := by simp [window]
    simp [ok, canon, h, fac, same, he] at *
    rw [ht]
    constructor <;> first | linarith | ring

def curve (z : ℚ) := 1/(1+z) - 1/(1+2*z)

theorem curve_eq {z : ℚ} (h : 0 ≤ z) : curve z = z / ((1+z)*(1+2*z)) := by
  unfold curve
  field_simp
  <;> first | ring | positivity

theorem curve_bound {x z : ℚ} (hx : 0 ≤ x) (hz : x ≤ z) : 2 * max 1 x * curve z ≤ 1 := by
  have h := hx.trans hz
  rw [curve_eq h, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rcases le_total x 1 with hh|hh
  · rw [max_eq_left hh]; nlinarith [sq_nonneg z]
  · rw [max_eq_right hh]; nlinarith [mul_nonneg (sub_nonneg.mpr hz) h]

theorem curve_opt {x z : ℚ} (hx : 1 ≤ x) (hz : x ≤ z) : curve z ≤ curve x := by
  have hp : 0 ≤ x := by linarith
  have hp' := hp.trans hz
  rw [curve_eq hp, curve_eq hp', div_le_div_iff₀ (by positivity) (by positivity)]
  have hxz : 1 ≤ x*z := one_le_mul_of_one_le_of_one_le hx (hx.trans hz)
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*x*z-1 by linarith)]

theorem curve_low {z : ℚ} (ha : 2/5 ≤ z) (hb : z ≤ 1) : 1/7 ≤ curve z := by
  have hp : 0 ≤ z := by linarith
  rw [curve_eq hp, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ z-2/5 by linarith) (sub_nonneg.mpr hb)]

theorem cross {r k} (hk : k ≤ r) (h : xval r k < 1) :
    ∃ j ≤ k, 2/5 ≤ xval r j ∧ xval r j ≤ 1 := by
  classical
  have hex : ∃ j, xval r j ≤ 1 := ⟨k,h.le⟩
  let j := Nat.find hex
  have hj : j ≤ k := Nat.find_min' hex h.le
  have hs : xval r j ≤ 1 := Nat.find_spec hex
  refine ⟨j,hj,?_,hs⟩
  cases he : j with
  | zero =>
    have hh : 1 ≤ (5/4 : ℚ)^r := one_le_pow₀ (by norm_num)
    simp [xval]; linarith
  | succ i =>
    have hprev : ¬xval r i ≤ 1 := Nat.find_min hex (show i < j by omega)
    rw [xstep (show i < r by omega)] at hprev
    linarith

theorem scaled {e d z : ℚ} (hd : 0 < d) (he : e = z*d) (a : ℚ) :
    d / (e*a + d) = 1/(1+a*z) := by
  rw [he, show z*d*a+d = (1+a*z)*d by ring, div_mul_eq_div_div, div_right_comm]
  simp [ne_of_gt hd]

end PEqualNP.Outside.L_lib_1896

open PEqualNP.Outside.L_lib_1896 Finset in
theorem PEqualNP.Outside.L_lib_1896 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r b : Nat),
let V := Sum Bool (Fin r)
let Mask := Finset V
let Probe := Mask × Mask
let u : V := Sum.inl false
let v : V := Sum.inl true
let pair : V → V → Mask → Nat := fun a c X => if (a ∈ X ↔ c ∈ X) then 2 else 1
let mass : Bool → Mask → Nat := fun on X =>
  (if on = true then pair u v X else 1) * (Finset.univ : Finset (Fin r)).prod
    (fun i => pair u (Sum.inr i) X * pair v (Sum.inr i) X)
let wt : Bool → Probe → Mask → Nat := fun on q X =>
  if q.1 ⊆ X ∧ Disjoint q.2 X then mass on X else 0
let P : Bool → Probe → Mask → ℚ := fun on q X =>
  (wt on q X : ℚ) / ((Finset.univ.sum (wt on q) : Nat) : ℚ)
let legal := fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b
let k := min r (b-1)
let x := fun j : Nat => ((5 : ℚ)/4)^(r-j) / 2^j
let diff := fun (on : Bool) (q : Probe) =>
  ((Finset.univ : Finset Mask).filter (fun X => ¬(u ∈ X ↔ v ∈ X))).sum (P on q)
let tv := fun q : Probe =>
  ((Finset.univ : Finset Mask).sum (fun X => abs (P false q X - P true q X))) / 2
let probe : Nat → Probe := fun j =>
  (if 0 < b then {u} else ∅, ((Finset.univ : Finset (Fin r)).filter
    (fun i => i.val < j)).image (fun i => (Sum.inr i : V)))
(∀ q, legal q → tv q = diff false q - diff true q ∧ 2 * max 1 (x k) * tv q ≤ 1) ∧
(∀ j ≤ k, legal (probe j) ∧ diff false (probe j) = 1/(1+x j) ∧
  diff true (probe j) = 1/(1+2*x j)) ∧
(1 ≤ x k → ∀ q, legal q → tv q ≤ tv (probe k)) ∧
(x k < 1 → ∃ j ≤ k, 2/5 ≤ x j ∧ x j ≤ 1 ∧ 1/7 ≤ tv (probe j))) := by
  intro r b V' Mask Probe u v pair mass wt P legal k x diff tv probe
  classical
  have hp (a c : V') (X : Mask) : (pair a c X : ℚ) = coeff (bit X a) (bit X c) := by
    by_cases ha : a ∈ X <;> by_cases hc : c ∈ X <;> simp [pair, coeff, bit, ha, hc]
  have hw (on : Bool) (q : Probe) (X : Mask) :
      (wt on q X : ℚ) = weight q X * mult on (matchC X) := by
    by_cases h : q.1 ⊆ X ∧ Disjoint q.2 X
    · simp only [wt, h, ite_true, mass, Nat.cast_mul, Nat.cast_prod, hp, weight]
      by_cases ha : Sum.inl false ∈ X <;> by_cases hc : Sum.inl true ∈ X <;> cases on <;>
        simp [h, hp, mult, matchC, coeff, bit, u, v, ha, hc, mul_comm]
    · simp [wt, weight, h]
  have hP (on : Bool) (q : Probe) : P on q = law on q := by
    funext X
    simp only [P, Nat.cast_sum, hw, total, law]
    congr 1
    convert! total on q using 1
  have hl (q : Probe) : legal q ↔ Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b := by
    unfold legal
    congr! 6
  have hcan (j : ℕ) : probe j = canon r b j := by
    apply Prod.ext
    · by_cases h : 0 < b <;> simp [canon, probe, u, h]
    · apply Finset.ext
      intro i
      simp [canon, probe, window]
  have hdiff (on : Bool) (q : Probe) : diff on q = D q / (E q * mult on true + D q) := by
    simp only [diff, hP]
    convert! disagree on q using 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext X
    simp [u,v]
  have htv (q : Probe) : tv q = D q / (E q + D q) - D q / (2*E q + D q) := by
    simpa only [tv, hP] using variation q
  have hz (q : Probe) {z : ℚ} (hd : 0 < D q) (he : E q = z*D q) : tv q = curve z := by
    rw [htv]
    simpa [curve, mul_comm] using congrArg₂ (· - ·) (scaled hd he 1) (scaled hd he 2)
  have hprobe (j : ℕ) (hj : j ≤ k) :
      legal (probe j) ∧ diff false (probe j) = 1/(1+x j) ∧
        diff true (probe j) = 1/(1+2*x j) ∧ tv (probe j) = curve (x j) := by
    obtain ⟨hd,hc,he,hpos⟩ := canonical (r := r) (b := b) hj
    rw [hcan, hl]
    refine ⟨⟨hd,?_⟩, ?_, ?_, hz _ hpos he⟩
    · convert! hc using 1
    · rw [hdiff]; simpa [mult, x, xval] using scaled hpos he 1
    · rw [hdiff]; exact scaled hpos he 2
  have hu (q : Probe) (hq : legal q) :
      tv q = 0 ∨ ∃ z, x k ≤ z ∧ tv q = curve z := by
    have hd : 0 ≤ D q := add_nonneg (nonneg_cell ..) (nonneg_cell ..)
    rcases eq_or_lt_of_le hd with heq|hd
    · left; simp [htv, ← heq]
    have hc : (q.1 ∪ q.2).card ≤ b := ((hl q).mp hq).2
    have hc' : _ := @floorBound r b q hq.1
    rcases hc' (by convert! hc using 1) with he|he
    · left; simp [htv, he]
    · right
      exact ⟨E q / D q, (le_div_iff₀ hd).mpr he, hz _ hd (by field_simp)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨by simp [htv, hdiff, mult, mul_comm], ?_⟩
    rcases hu q hq with h|⟨z,hz',h⟩
    · simp [h]
    · rw [h]; exact curve_bound (xpos r k).le hz'
  · intro j hj
    obtain ⟨hl,hf,ht,_⟩ := hprobe j hj
    exact ⟨hl,hf,ht⟩
  · intro hx q hq
    rw [(hprobe k le_rfl).2.2.2]
    rcases hu q hq with h|⟨z,hz',h⟩
    · rw [h]; change 0 ≤ curve (xval r k)
      rw [curve_eq (xpos r k).le]; have := xpos r k; positivity
    · rw [h]; exact curve_opt hx hz'
  · intro hx
    obtain ⟨j,hj,ha,hb⟩ := cross (min_le_left r (b-1)) hx
    exact ⟨j,hj,ha,hb,(curve_low ha hb).trans_eq (hprobe j hj).2.2.2.symm⟩
