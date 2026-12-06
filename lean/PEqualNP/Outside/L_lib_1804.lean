import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_1804_aux

namespace Transform

open scoped BigOperators

abbrev V (k : Nat) := Fin k → ZMod 3

def dot {k : Nat} (h x : V k) : ZMod 3 := ∑ i, h i * x i

def delta (a : ZMod 3) : Int := if a = 0 then 1 else if a = 1 then -1 else 0
def factor (a : ZMod 3) : Int := if a = 0 then 1 else if a = 1 then 0 else -1

theorem dotSub {k : Nat} (h x y : V k) : dot h (x-y) = dot h x - dot h y := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem dotNeg {k : Nat} (h x : V k) : dot h (-x) = -dot h x := by
  simp [dot,mul_neg,Finset.sum_neg_distrib]

theorem dotAdd {k : Nat} (h g x : V k) : dot (h+g) x = dot h x + dot g x := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem triple : ∀ a b : ZMod 3, b ≠ 0 →
    delta a + delta (a+b) + delta (a+b+b) = 0 := by decide

theorem pair : ∀ a b : ZMod 3,
    delta (a-b) + delta (-a-b) = factor b * (delta a + delta (-a)) := by decide

theorem opposite : ∀ b : ZMod 3, b ≠ 0 → delta (b+1) + delta (b-1) = -delta b := by decide

theorem eigen : ∀ a b : ZMod 3, b ≠ 0 → delta (a+b) + delta (a-b) = -delta a := by decide

theorem deltaPair : ∀ a : ZMod 3, delta a + delta (-a) = (if a = 0 then 3 else 0)-1 := by decide

theorem orthogonal {k : Nat} (x : V k) :
    (∑ h : V k, delta (dot h x)) = if x = 0 then (3 : Int)^k else 0 := by
  classical
  by_cases hz : x = 0
  · subst x
    simp [dot,delta]
  · have nonzero : ∃ i, x i ≠ 0 := by
      by_contra! all
      exact hz (funext all)
    obtain ⟨i,hi⟩ := nonzero
    let e : V k := Pi.single i 1
    have step : dot e x = x i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e,Pi.single_eq_of_ne hj]
      · simp
    have shift (v : V k) : (∑ h : V k, delta (dot h x + dot v x)) =
        ∑ h : V k, delta (dot h x) := by
      have e := Equiv.sum_comp (Equiv.addRight v) (fun h => delta (dot h x))
      change (∑ h : V k, delta (dot (h+v) x)) = _ at e
      simpa only [dotAdd] using e
    have shift1 := shift e
    have shift2 := shift (e+e)
    rw [step] at shift1
    simp only [dotAdd,step,← add_assoc] at shift2
    have z : (∑ h : V k, (delta (dot h x) + delta (dot h x+x i) + delta (dot h x+x i+x i))) = 0 := by
      simp only [triple _ _ hi,Finset.sum_const_zero]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift1,shift2] at z
    simp only [hz,ite_false]
    omega

def transform {k : Nat} (f : V k → Int) (h : V k) : Int := ∑ x, f x * delta (dot h x)

theorem shifted {k : Nat} (f : V k → Int) (even : ∀ y, f (-y) = f y) (h x : V k) :
    (∑ y, f y * delta (dot h (y-x))) = factor (dot h x) * transform f h := by
  let negE : V k ≃ V k := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  have negSum (w : V k → Int) : (∑ y, f y * w (-y)) = ∑ y, f y * w y := by
    have e := Equiv.sum_comp negE (fun y => f y * w y)
    change (∑ y, f (-y) * w (-y)) = _ at e
    simpa only [even] using e
  have lhs := negSum (fun y => delta (dot h (y-x)))
  have rhs := negSum (fun y => delta (dot h y))
  have combo : (∑ y, f y * delta (dot h (y-x))) + (∑ y, f y * delta (dot h (-y-x))) =
      factor (dot h x) * ((∑ y, f y * delta (dot h y)) + (∑ y, f y * delta (dot h (-y)))) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [dotSub,dotNeg,← mul_add]
    rw [pair]
    ring
  rw [lhs,rhs] at combo
  unfold transform
  rw [mul_add] at combo
  omega

theorem inverse {k : Nat} (f : V k → Int) (even : ∀ y, f (-y) = f y) (x : V k) :
    (∑ h, factor (dot h x) * transform f h) = (3 : Int)^k * f x := by
  simp_rw [← shifted f even]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro y _ ne
    simp [sub_ne_zero.mpr ne]
  · simp

end Transform

namespace SignedSums

open Transform
open scoped BigOperators

abbrev Matrix (k m : Nat) := Fin k → Fin m → ZMod 3
abbrev Signs (m : Nat) := Fin m → Bool

def mix {m : Nat} (cols : Fin m → ZMod 3) (s : Signs m) : ZMod 3 :=
  ∑ j, if s j then cols j else -cols j

def evaluate {k m : Nat} (M : Matrix k m) (s : Signs m) : V k :=
  fun i => mix (M i) s

noncomputable def count {k m : Nat} (M : Matrix k m) (x : V k) : Nat :=
  (Finset.univ.filter (fun s : Signs m => evaluate M s = x)).card

def zeros {k m : Nat} (M : Matrix k m) (h : V k) : Nat :=
  (Finset.univ.filter (fun j => dot h (fun i => M i j) = 0)).card

theorem mixFlip {m : Nat} (cols : Fin m → ZMod 3) (s : Signs m) : mix cols (fun i => !(s i)) = -mix cols s := by
  unfold mix
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : s j <;> simp [h]

theorem countEven {k m : Nat} (M : Matrix k m) (x : V k) : count M (-x) = count M x := by
  classical
  let flip : Signs m ≃ Signs m :=
    ⟨fun s j => !(s j),fun s j => !(s j),fun s => funext fun j => by simp,fun s => funext fun j => by simp⟩
  have h (s : Signs m) : evaluate M (flip s) = -evaluate M s := funext fun i => mixFlip (M i) s
  unfold count
  refine Finset.card_bij (fun s _ => flip s) ?_ ?_ ?_
  · intro s hs
    have v := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [h,v,neg_neg]⟩
  · intro s _ u _ eq
    exact flip.injective eq
  · intro s hs
    have v := (Finset.mem_filter.mp hs).2
    refine ⟨flip s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [h,v]⟩,?_⟩
    exact flip.symm_apply_apply s

theorem weightedCount {k m : Nat} (M : Matrix k m) (h : V k) :
    transform (fun x => (count M x : Int)) h = ∑ s : Signs m, delta (dot h (evaluate M s)) := by
  classical
  unfold transform count
  rw [← Finset.sum_fiberwise Finset.univ (evaluate M) (fun s => delta (dot h (evaluate M s)))]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ _s ∈ Finset.univ.filter (fun s => evaluate M s = x), delta (dot h x) := by
      simp [Finset.sum_const]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]

theorem columnTerm {k m : Nat} (M : Matrix k m) (s : Signs m) (h : V k) :
    dot h (evaluate M s) = mix (fun j => dot h (fun i => M i j)) s := by
  unfold dot evaluate mix
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases g : s j <;> simp [g,Finset.sum_neg_distrib]

theorem firstSign {m : Nat} (v : Fin (m+1) → ZMod 3) (s : Signs m) (b : Bool) :
    mix v (Fin.cons b s) = (if b then v 0 else -v 0) + mix (fun j => v j.succ) s := by
  unfold mix
  rw [Fin.sum_univ_succ]
  rfl

theorem foldFactors {m : Nat} (v : Fin m → ZMod 3) (a : ZMod 3) :
    (∑ s : Signs m, delta (a+mix v s)) =
      delta a * ∏ j, (if v j = 0 then 2 else -1) := by
  induction m generalizing a with
  | zero => simp [mix]
  | succ m ih =>
    have rep := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool))
      (fun s => delta (a+mix v s))
    change (∑ p : Bool × Signs m, delta (a+mix v (Fin.cons p.1 p.2))) = _ at rep
    rw [← rep,Fintype.sum_prod_type,Fin.prod_univ_succ]
    simp only [firstSign,← add_assoc]
    simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
    rw [ih,ih]
    rw [← add_mul]
    by_cases eq : v 0 = 0
    · simp [eq,two_mul] <;> ring
    · rw [← sub_eq_add_neg,eigen a (v 0) eq,ite_eq_right eq]
      ring

theorem powerProduct {m : Nat} (v : Fin m → ZMod 3) :
    (∏ j, (if v j = 0 then (2 : Int) else -1)) =
      (2 : Int)^((Finset.univ.filter fun j => v j = 0).card) *
        (-1 : Int)^(m - (Finset.univ.filter fun j => v j = 0).card) := by
  have rest := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun j => v j = 0)
  have card : (Finset.univ.filter fun j => v j ≠ 0).card =
      m - (Finset.univ.filter fun j => v j = 0).card := by
    rw [Finset.card_univ,Fintype.card_fin] at rest
    change (Finset.univ.filter (fun j => v j = 0)).card +
      (Finset.univ.filter (fun j => v j ≠ 0)).card = m at rest
    omega
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,card]

theorem transformCount {k m : Nat} (M : Matrix k m) (h : V k) :
    transform (fun x => (count M x : Int)) h =
      (2 : Int)^(zeros M h) * (-1 : Int)^(m-zeros M h) := by
  rw [weightedCount]
  simp_rw [columnTerm]
  have e := foldFactors (fun j => dot h (fun i => M i j)) 0
  have d0 : delta 0 = 1 := rfl
  rw [powerProduct,d0,one_mul] at e
  simpa only [zero_add,zeros] using e

end SignedSums

namespace Modular

open Transform SignedSums
open scoped BigOperators

def signature (m z : Nat) : Int := (2 : Int)^z * (-1 : Int)^(m-z)

theorem signatureDiv {m t z : Nat} (h : t ≤ z) : (2 : Int)^t ∣ signature m z :=
  dvd_mul_of_dvd_left (pow_dvd_pow _ h) _

theorem powerSeparates (m t z w : Nat) (lt : z < w)
    (congr : signature m z ≡ signature m w [ZMOD (2 : Int)^t]) : t ≤ z := by
  by_contra! h
  have hs := Int.ModEq.of_dvd (pow_dvd_pow (2 : Int) (show z+1 ≤ t by omega)) congr
  have ws : signature m w ≡ 0 [ZMOD (2 : Int)^(z+1)] :=
    Int.modEq_zero_iff_dvd.mpr (signatureDiv (by omega))
  have bad := Int.modEq_zero_iff_dvd.mp (hs.trans ws)
  have u : IsUnit ((-1 : Int)^(m-z)) := (by decide : IsUnit (-1 : Int)).pow _
  unfold signature at bad
  rw [u.dvd_mul_right,pow_succ] at bad
  have imp : (2 : Int)^z * 2 ∣ (2 : Int)^z * 1 := by simpa using bad
  exact (by decide : ¬ (2 : Int) ∣ 1) ((Int.mul_dvd_mul_iff_left (by positivity)).mp imp)

theorem signatureCongr (m t z w : Nat) :
    (signature m z ≡ signature m w [ZMOD (2 : Int)^t]) ↔ min t z = min t w := by
  constructor
  · intro h
    rcases lt_trichotomy z w with lt | eq | gt
    · have rel := powerSeparates m t z w lt h
      omega
    · rw [eq]
    · have rel := powerSeparates m t w z gt h.symm
      omega
  · intro h
    by_cases eq : z = w
    · rw [eq]
    · have l : t ≤ z := by omega
      have r : t ≤ w := by omega
      exact (Int.modEq_zero_iff_dvd.mpr (signatureDiv l)).trans
        (Int.modEq_zero_iff_dvd.mpr (signatureDiv r)).symm

theorem threeUnit (k t : Nat) : IsUnit ((3 : ZMod (2^t))^k) := by
  let cop : Nat.Coprime 3 (2^t) := (by decide : Nat.Coprime 3 2).pow_right t
  let u : (ZMod (2^t))ˣ := ZMod.unitOfCoprime 3 cop
  have e : (u : ZMod (2^t)) = (3 : ZMod (2^t)) := ZMod.coe_unitOfCoprime 3 cop
  rw [← e]
  exact u.isUnit.pow k

theorem transformCongr {k : Nat} (f g : V k → Int)
    (ef : ∀ x, f (-x) = f x) (eg : ∀ x, g (-x) = g x) (t : Nat) :
    (∀ x, (f x : ZMod (2^t)) = (g x : ZMod (2^t))) ↔
      ∀ h, (transform f h : ZMod (2^t)) = (transform g h : ZMod (2^t)) := by
  constructor
  · intro h t'
    unfold transform
    simp only [Int.cast_sum,Int.cast_mul,h]
  · intro h x
    have fi := congrArg (fun z : Int => (z : ZMod (2^t))) (inverse f ef x)
    have gi := congrArg (fun z : Int => (z : ZMod (2^t))) (inverse g eg x)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at fi gi
    apply (threeUnit k t).mul_left_cancel
    rw [← fi,← gi]
    simp only [h]

theorem modCounts {k m : Nat} (A B : Matrix k m) (t : Nat) :
    (∀ x, count A x % 2^t = count B x % 2^t) ↔
      ∀ h, min t (zeros A h) = min t (zeros B h) := by
  change (∀ x, Nat.ModEq (2^t) (count A x) (count B x)) ↔ _
  simp only [← ZMod.natCast_eq_natCast_iff]
  have eA (x : V k) : (count A (-x) : Int) = count A x := by exact_mod_cast countEven A x
  have eB (x : V k) : (count B (-x) : Int) = count B x := by exact_mod_cast countEven B x
  rw [show (∀ x, (count A x : ZMod (2^t)) = (count B x : ZMod (2^t))) ↔
      ∀ h, (transform (fun x => (count A x : Int)) h : ZMod (2^t)) =
        (transform (fun x => (count B x : Int)) h : ZMod (2^t)) by
    simpa only [Int.cast_natCast] using
      transformCongr (fun x => (count A x : Int)) (fun x => (count B x : Int)) eA eB t]
  apply forall_congr'
  intro h
  rw [transformCount,transformCount,ZMod.intCast_eq_intCast_iff]
  simpa only [Int.natCast_pow,Nat.cast_ofNat,signature] using signatureCongr m t (zeros A h) (zeros B h)

end Modular

namespace Columns

open Transform SignedSums
open scoped BigOperators

def col {k m : Nat} (M : Matrix k m) (j : Fin m) : V k := fun i => M i j

def signedCol {k m : Nat} (M : Matrix k m) (jb : Fin m × Bool) : V k :=
  if jb.2 then col M jb.1 else -col M jb.1

def histogram {k : Nat} {ι : Type} [Fintype ι] (P : ι → V k) (x : V k) : Nat :=
  (Finset.univ.filter (fun j => P j = x)).card

theorem weightedHistogram {k : Nat} {ι : Type} [Fintype ι] (P : ι → V k) (w : V k → Int) :
    (∑ x, (histogram P x : Int) * w x) = ∑ j, w (P j) := by
  unfold histogram
  rw [← Finset.sum_fiberwise Finset.univ P (fun j => w (P j))]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ _j ∈ Finset.univ.filter (fun j => P j = x), w x := by simp [Finset.sum_const]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]

theorem signedColFlip {k m : Nat} (M : Matrix k m) (j : Fin m × Bool) :
    signedCol M (j.1,!j.2) = -signedCol M j := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [signedCol]

theorem symmetricCols {k m : Nat} (M : Matrix k m) (x : V k) :
    histogram (signedCol M) (-x) = histogram (signedCol M) x := by
  unfold histogram
  refine Finset.card_bij (fun j _ => (j.1,!j.2)) ?_ ?_ ?_
  · intro j hj
    have e := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [signedColFlip,e,neg_neg]⟩
  · intro j _ l _ eq
    have ej : j.1 = l.1 := Prod.mk.inj eq |>.1
    have eb : (!j.2) = (!l.2) := Prod.mk.inj eq |>.2
    exact Prod.ext ej (by simpa using congrArg Bool.not eb)
  · intro j hj
    have e := (Finset.mem_filter.mp hj).2
    refine ⟨(j.1,!j.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [signedColFlip,e]⟩,?_⟩
    exact Prod.ext rfl (Bool.not_not _)

theorem transformCols {k m : Nat} (M : Matrix k m) (h : V k) :
    transform (fun x => (histogram (signedCol M) x : Int)) h = 3 * (zeros M h : Int) - (m : Int) := by
  unfold transform
  rw [weightedHistogram,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,signedCol,ite_true,Bool.false_eq_true,ite_false,dotNeg,deltaPair,
    Finset.sum_sub_distrib]
  rw [show (∑ j : Fin m, (if dot h (col M j) = 0 then (3 : Int) else 0)) =
      3 * (zeros M h : Int) by
    unfold zeros
    rw [← Finset.sum_boole (R := Int),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (if dot h (col M j) = 0 then (3 : Int) else 0) =
      3 * (if dot h (col M j) = 0 then (1 : Int) else 0)
    split <;> simp]
  simp

theorem injectEven {k : Nat} (f g : V k → Int)
    (ef : ∀ x, f (-x) = f x) (eg : ∀ x, g (-x) = g x)
    (eq : ∀ h, transform f h = transform g h) (x : V k) : f x = g x := by
  have a := inverse f ef x
  have b := inverse g eg x
  rw [show (∑ h, factor (dot h x) * transform f h) =
      (∑ h, factor (dot h x) * transform g h) by simp only [eq]] at a
  exact mul_left_cancel₀ (by positivity : (3 : Int)^k ≠ 0) (a.symm.trans b)

theorem colsAgree {k m : Nat} (A B : Matrix k m) (eq : ∀ h, zeros A h = zeros B h) :
    ∀ x, histogram (signedCol A) x = histogram (signedCol B) x := by
  intro x
  have eA (y) : (histogram (signedCol A) (-y) : Int) = histogram (signedCol A) y := by
    exact_mod_cast symmetricCols A y
  have eB (y) : (histogram (signedCol B) (-y) : Int) = histogram (signedCol B) y := by
    exact_mod_cast symmetricCols B y
  have eqInt := injectEven (fun y => (histogram (signedCol A) y : Int))
    (fun y => (histogram (signedCol B) y : Int)) eA eB
    (fun h => by simp only [transformCols,eq h]) x
  exact Int.ofNat_inj.mp eqInt

noncomputable def key {k : Nat} (x : V k) : V k :=
  let encode := Fintype.equivFin (V k)
  if encode x ≤ encode (-x) then x else -x

theorem keyNeg {k : Nat} (x : V k) : key (-x) = key x := by
  classical
  by_cases same : x = -x
  · exact congrArg key same.symm
  · let encode := Fintype.equivFin (V k)
    have ne : encode x ≠ encode (-x) := fun e => same (encode.injective e)
    rcases lt_or_gt_of_ne ne with h|h
    · unfold key
      dsimp only
      rw [neg_neg,ite_eq_left h.le,ite_eq_right (not_le_of_gt h)]
    · unfold key
      dsimp only
      rw [neg_neg,ite_eq_right (not_le_of_gt h),ite_eq_left h.le]

theorem keyEq {k : Nat} (x y : V k) (eq : key x = key y) : x = y ∨ x = -y := by
  unfold key at eq
  dsimp only at eq
  split at eq <;> split at eq
  · exact Or.inl eq
  · exact Or.inr eq
  · exact Or.inr (by simpa using congrArg Neg.neg eq)
  · exact Or.inl (neg_injective eq)

theorem orbitMass {k m : Nat} (M : Matrix k m) (u : V k) :
    (∑ x, (histogram (signedCol M) x : Int) * (if key x = u then 1 else 0)) =
    2 * ((Finset.univ.filter (fun j => key (col M j) = u)).card : Int) := by
  classical
  rw [weightedHistogram,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,signedCol,ite_true,Bool.false_eq_true,ite_false,keyNeg,← two_mul]
  rw [← Finset.mul_sum,Finset.sum_boole]

theorem findPermutation {k m : Nat} (A B : Matrix k m) (eq : ∀ h, zeros A h = zeros B h) :
    ∃ (p : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
        ∀ i j, A i j = if keep j then B i (p j) else -B i (p j) := by
  classical
  let f (j : Fin m) := key (col A j)
  let g (j : Fin m) := key (col B j)
  have masses (u : V k) :
      Fintype.card {j // f j = u} = Fintype.card {j // g j = u} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have aa := orbitMass A u
    have bb := orbitMass B u
    simp only [colsAgree A B eq] at aa
    exact_mod_cast (mul_left_cancel₀ (by decide : (2 : Int) ≠ 0) (aa.symm.trans bb))
  let e (u : V k) : {j // f j = u} ≃ {j // g j = u} := Fintype.equivOfCardEq (masses u)
  let p : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e
  have aligns (j : Fin m) : f j = g (p j) := (e (f j) ⟨j,rfl⟩).property.symm
  let keep (j : Fin m) := decide (col A j = col B (p j))
  refine ⟨p,keep,fun i j => ?_⟩
  have choice := keyEq (col A j) (col B (p j)) (aligns j)
  by_cases same : col A j = col B (p j)
  · have kb : keep j = true := decide_eq_true same
    rw [if_pos kb]
    exact congrFun same i
  · have kb : keep j = false := decide_eq_false same
    rw [kb]
    exact congrFun (choice.resolve_left same) i

theorem permutationZeros {k m : Nat} (A B : Matrix k m)
    (p : Equiv.Perm (Fin m)) (keep : Fin m → Bool)
    (rel : ∀ i j, A i j = if keep j then B i (p j) else -B i (p j)) (h : V k) :
    zeros A h = zeros B h := by
  have rel' (j : Fin m) : col A j = if keep j then col B (p j) else -col B (p j) := by
    funext i
    cases hj : keep j <;> simpa [col,hj] using rel i j
  have check (j : Fin m) : dot h (col A j) = 0 ↔ dot h (col B (p j)) = 0 := by
    rw [rel' j]
    cases hj : keep j <;> simp [hj,dotNeg]
  have ea : (∑ j, (if dot h (col A j) = 0 then (1 : Int) else 0)) = (zeros A h : Int) :=
    Finset.sum_boole _ _
  have eb : (∑ j, (if dot h (col B j) = 0 then (1 : Int) else 0)) = (zeros B h : Int) :=
    Finset.sum_boole _ _
  have shift := Equiv.sum_comp p (fun j => if dot h (col B j) = 0 then (1 : Int) else 0)
  have sumEq : (∑ j, (if dot h (col A j) = 0 then (1 : Int) else 0)) =
      ∑ j, (if dot h (col B (p j)) = 0 then (1 : Int) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [check j]
  exact Int.ofNat_inj.mp (ea.symm.trans (sumEq.trans (shift.trans eb)))

end Columns

namespace Posted

open Transform SignedSums Modular Columns
open scoped BigOperators

theorem exactCounts {k m : Nat} (A B : Matrix k m) :
    (∀ x, count A x = count B x) ↔
      ∃ (p : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
        ∀ i j, A i j = if keep j then B i (p j) else -B i (p j) := by
  constructor
  · intro e
    have eq := (modCounts A B (m+1)).mp (fun x => congrArg (· % 2^(m+1)) (e x))
    apply findPermutation A B
    intro h
    have bound (M : Matrix k m) : zeros M h ≤ m := by
      unfold zeros
      exact (Finset.card_le_univ (α := Fin m) _).trans_eq (Fintype.card_fin m)
    simpa only [Nat.min_eq_right ((bound A).trans (Nat.le_succ m)),
      Nat.min_eq_right ((bound B).trans (Nat.le_succ m))] using eq h
  · rintro ⟨p,keep,rel⟩ x
    have eA (y : V k) : (count A (-y) : Int) = count A y := by exact_mod_cast countEven A y
    have eB (y : V k) : (count B (-y) : Int) = count B y := by exact_mod_cast countEven B y
    have e := injectEven (fun y => (count A y : Int)) (fun y => (count B y : Int))
      eA eB (fun h => by rw [transformCount,transformCount,permutationZeros A B p keep rel h]) x
    exact Int.ofNat_inj.mp e

noncomputable def rawCount {k m : Nat} (M : Matrix k m) (x : V k) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ.filter (fun s : Fin m → Bool =>
    ∀ i, (∑ j : Fin m, if s j then M i j else -M i j) = x i)).card

noncomputable def rawZeros {k m : Nat} (M : Matrix k m) (h : V k) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ.filter (fun j => (∑ i : Fin k, h i * M i j) = 0)).card

theorem countBridge {k m : Nat} (M : Matrix k m) (x : V k) : rawCount M x = count M x := by
  unfold rawCount count
  congr 1
  ext s
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have eval (i : Fin k) : (∑ j : Fin m,
      @ite _ (s j = true) (Classical.propDecidable _) (M i j) (-M i j)) = evaluate M s i := by
    unfold evaluate mix
    apply Finset.sum_congr rfl
    intro j _
    cases h : s j <;> simp [h]
  exact ⟨fun h => funext fun i => (eval i).symm.trans (h i),
    fun h i => (eval i).trans (congrFun h i)⟩

theorem zerosBridge {k m : Nat} (M : Matrix k m) (h : V k) : rawZeros M h = zeros M h := by
  unfold rawZeros zeros
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,dot]

theorem rawResult {k m : Nat} (A B : Matrix k m) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (∀ t : Nat, (∀ x, rawCount A x % 2^t = rawCount B x % 2^t) ↔
        ∀ h, min t (rawZeros A h) = min t (rawZeros B h)) ∧
      ((∀ x, rawCount A x = rawCount B x) ↔
        ∃ (p : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
          ∀ i j, A i j = if keep j then B i (p j) else -B i (p j)) := by
  simp only [countBridge,zerosBridge]
  constructor
  · exact fun t => modCounts A B t
  · rw [exactCounts]
    constructor <;> rintro ⟨p, keep, h⟩ <;> refine ⟨p, keep, fun i j => ?_⟩ <;>
      cases eq : keep j <;> simpa [eq] using h i j

end Posted

end PEqualNP.Outside.L_lib_1804_aux

theorem PEqualNP.Outside.L_lib_1804: (
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (k m : Nat) (A B : Fin k → Fin m → Fin 3),
    let count := fun (M : Fin k → Fin m → Fin 3) (x : Fin k → Fin 3) =>
      (Finset.univ.filter (fun s : Fin m → Bool =>
        ∀ i, (∑ j : Fin m, if s j then M i j else -M i j) = x i)).card
    let zeros := fun (M : Fin k → Fin m → Fin 3) (h : Fin k → Fin 3) =>
      (Finset.univ.filter (fun j => (∑ i : Fin k, h i * M i j) = 0)).card
    (∀ t : Nat,
      (∀ x, count A x % 2^t = count B x % 2^t) ↔
        ∀ h, min t (zeros A h) = min t (zeros B h)) ∧
    ((∀ x, count A x = count B x) ↔
      ∃ (π : Equiv.Perm (Fin m)) (keep : Fin m → Bool),
        ∀ i j, A i j = if keep j then B i (π j) else -B i (π j))
  ) := by
  intro k m A B
  exact PEqualNP.Outside.L_lib_1804_aux.Posted.rawResult (k := k) (m := m) A B
