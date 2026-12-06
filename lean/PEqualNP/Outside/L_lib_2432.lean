import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

namespace PEqualNP.Outside.L_lib_2432_aux

/- The ordered-ring formula language comes from the real closed field quantifier elimination
challenge of leanprover/lean-eval. The quantifier elimination proof is by Forall (Astrio),
submitted by nolanlwin. Distributed under the Apache License, Version 2.0, in LICENSE.
This adaptation places both developments under problem-specific names, updates polynomial
limit arguments and the three-sign calculation for the pinned mathlib, and expands the
multiplicity factorization into its underlying finite-product identity. -/

/- Source revision and complete upstream notices
https://github.com/astrio-labs/forall-lean-eval/tree/7650b121f37adc88b413f9fdffb52d951f13dff9/proofs/rcf_quantifier_elimination
Proof copyright 2026 Astrio, Inc. and Astrio Labs.
https://github.com/astrio-labs/forall-lean-eval/blob/7650b121f37adc88b413f9fdffb52d951f13dff9/NOTICE
https://github.com/astrio-labs/forall-lean-eval/blob/7650b121f37adc88b413f9fdffb52d951f13dff9/LICENSE
Benchmark attribution and license
https://github.com/leanprover/lean-eval/blob/6b4b87b672f5301f24983a12fda65dac608453ce/LICENSE
-/

namespace LeanEval
namespace ProgramVerification
namespace RealClosedFieldQE

inductive Term where
  | var : Nat → Term
  | const : Int → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term
  deriving DecidableEq, Repr, Inhabited

inductive Formula where
  | lt : Term → Term → Formula
  | eq : Term → Term → Formula
  
  | fals : Formula
  | imp : Formula → Formula → Formula
  
  | all : Formula → Formula
  deriving DecidableEq, Repr, Inhabited

namespace Formula

def not (φ : Formula) : Formula := .imp φ .fals

def ex (φ : Formula) : Formula := φ.not.all.not

end Formula

def cons (x : ℝ) (env : Nat → ℝ) : Nat → ℝ
  | 0 => x
  | i + 1 => env i

def Term.eval (env : Nat → ℝ) : Term → ℝ
  | .var i => env i
  | .const k => (k : ℝ)
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env

def Formula.Holds (env : Nat → ℝ) : Formula → Prop
  | .lt a b => a.eval env < b.eval env
  | .eq a b => a.eval env = b.eval env
  | .fals => False
  | .imp φ ψ => φ.Holds env → ψ.Holds env
  | .all φ => ∀ x : ℝ, φ.Holds (cons x env)

def Formula.IsQF : Formula → Prop
  | .lt _ _ => True
  | .eq _ _ => True
  | .fals => True
  | .imp φ ψ => φ.IsQF ∧ ψ.IsQF
  | .all _ => False

end RealClosedFieldQE
end ProgramVerification
end LeanEval

namespace Submission.Helpers

open LeanEval.ProgramVerification.RealClosedFieldQE

abbrev Env := Nat → ℝ

def QFDefinable (P : Env → Prop) : Prop :=
  ∃ φ : Formula, φ.IsQF ∧ ∀ env, φ.Holds env ↔ P env

namespace QFDefinable

theorem of_formula (φ : Formula) (hφ : φ.IsQF) : QFDefinable φ.Holds :=
  ⟨φ, hφ, fun _ => Iff.rfl⟩

theorem congr {P Q : Env → Prop} (hP : QFDefinable P)
    (h : ∀ env, P env ↔ Q env) : QFDefinable Q := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  exact ⟨φ, hφ, fun env => (hφP env).trans (h env)⟩

theorem fals : QFDefinable (fun _ => False) :=
  ⟨.fals, trivial, fun _ => Iff.rfl⟩

theorem imp {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env → Q env) := by
  obtain ⟨φ, hφ, hφP⟩ := hP
  obtain ⟨ψ, hψ, hψQ⟩ := hQ
  exact ⟨.imp φ ψ, ⟨hφ, hψ⟩, fun env => imp_congr (hφP env) (hψQ env)⟩

theorem not {P : Env → Prop} (hP : QFDefinable P) :
    QFDefinable (fun env => ¬ P env) := hP.imp fals

theorem tru : QFDefinable (fun _ => True) := by
  exact fals.not.congr fun _ => not_false_iff

theorem or {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env ∨ Q env) := by
  classical
  exact (hP.not.imp hQ).congr fun _ => by tauto

theorem and {P Q : Env → Prop} (hP : QFDefinable P) (hQ : QFDefinable Q) :
    QFDefinable (fun env => P env ∧ Q env) := by
  classical
  exact (hP.imp hQ.not).not.congr fun _ => by tauto

theorem exists_finset {ι : Type*} (s : Finset ι) (P : ι → Env → Prop)
    (hP : ∀ i ∈ s, QFDefinable (P i)) :
    QFDefinable (fun env => ∃ i ∈ s, P i env) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fals.congr fun _ => by simp
  | @insert i s hi ih =>
    apply ((hP i (Finset.mem_insert_self _ _)).or
      (ih fun j hj => hP j (Finset.mem_insert_of_mem hj))).congr
    intro env
    simp

theorem forall_finset {ι : Type*} (s : Finset ι) (P : ι → Env → Prop)
    (hP : ∀ i ∈ s, QFDefinable (P i)) :
    QFDefinable (fun env => ∀ i ∈ s, P i env) := by
  classical
  exact (exists_finset s (fun i env => ¬ P i env)
    (fun i hi => (hP i hi).not)).not.congr fun _ => by simp

theorem exists_finite {ι : Type*} [Fintype ι] (P : ι → Env → Prop)
    (hP : ∀ i, QFDefinable (P i)) : QFDefinable (fun env => ∃ i, P i env) := by
  exact (exists_finset Finset.univ P (fun i _ => hP i)).congr fun _ => by simp

theorem forall_finite {ι : Type*} [Fintype ι] (P : ι → Env → Prop)
    (hP : ∀ i, QFDefinable (P i)) : QFDefinable (fun env => ∀ i, P i env) := by
  exact (forall_finset Finset.univ P (fun i _ => hP i)).congr fun _ => by simp

end QFDefinable

def EliminatesOne : Prop :=
  ∀ φ : Formula, φ.IsQF → QFDefinable (fun env => ∃ x : ℝ, φ.Holds (cons x env))

theorem definable_of_eliminatesOne (h : EliminatesOne) (φ : Formula) :
    QFDefinable φ.Holds := by
  induction φ with
  | lt a b => exact QFDefinable.of_formula (.lt a b) trivial
  | eq a b => exact QFDefinable.of_formula (.eq a b) trivial
  | fals => exact QFDefinable.fals
  | imp φ ψ ihφ ihψ => exact ihφ.imp ihψ
  | all φ ih =>
    classical
    obtain ⟨ψ, hψ, hψφ⟩ := ih
    obtain ⟨χ, hχ, hχψ⟩ := h ψ.not ⟨hψ, trivial⟩
    refine ⟨χ.not, ⟨hχ, trivial⟩, ?_⟩
    intro env
    change (¬ χ.Holds env) ↔ ∀ x : ℝ, φ.Holds (cons x env)
    rw [hχψ]
    simp only [Formula.not, Formula.Holds, not_exists]
    exact forall_congr' fun x => not_not.trans (hψφ (cons x env))

noncomputable def qeFrom (h : EliminatesOne) (φ : Formula) : Formula :=
  Classical.choose (definable_of_eliminatesOne h φ)

theorem isQF_qeFrom (h : EliminatesOne) (φ : Formula) : (qeFrom h φ).IsQF :=
  (Classical.choose_spec (definable_of_eliminatesOne h φ)).1

theorem holds_qeFrom (h : EliminatesOne) (φ : Formula) (env : Env) :
    (qeFrom h φ).Holds env ↔ φ.Holds env :=
  (Classical.choose_spec (definable_of_eliminatesOne h φ)).2 env

end Submission.Helpers

namespace Submission.Helpers

open LeanEval.ProgramVerification.RealClosedFieldQE
open scoped Polynomial

abbrev Coeff := MvPolynomial Nat ℤ

abbrev ParamPoly := Polynomial Coeff

noncomputable def coeffEval (env : Env) : Coeff →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) env

noncomputable def specialize (env : Env) (p : ParamPoly) : ℝ[X] :=
  p.map (coeffEval env)

noncomputable def termPoly : Term → ParamPoly
  | .var 0 => Polynomial.X
  | .var (i + 1) => Polynomial.C (MvPolynomial.X i)
  | .const k => Polynomial.C (MvPolynomial.C k)
  | .add a b => termPoly a + termPoly b
  | .mul a b => termPoly a * termPoly b
  | .neg a => -termPoly a

theorem eval_termPoly (t : Term) (env : Env) (x : ℝ) :
    (specialize env (termPoly t)).eval x = t.eval (cons x env) := by
  induction t with
  | var i => cases i <;> simp [termPoly, specialize, coeffEval, Term.eval, cons]
  | const k => simp [termPoly, specialize, coeffEval, Term.eval]
  | add a b ha hb => simpa [termPoly, specialize, Term.eval] using congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simpa [termPoly, specialize, Term.eval] using congrArg₂ (· * ·) ha hb
  | neg a ha => simpa [termPoly, specialize, Term.eval] using congrArg Neg.neg ha

theorem exists_coeffTerm (p : Coeff) :
    ∃ t : Term, ∀ env, t.eval env = coeffEval env p := by
  induction p using MvPolynomial.induction_on with
  | C k => exact ⟨.const k, fun env => by simp [Term.eval, coeffEval]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨.add a b, fun env => by simp [Term.eval, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨.mul a (.var i), fun env => by simp [Term.eval, ha, coeffEval]⟩

theorem qf_coeff_lt (p q : Coeff) :
    QFDefinable (fun env => coeffEval env p < coeffEval env q) := by
  obtain ⟨a, ha⟩ := exists_coeffTerm p
  obtain ⟨b, hb⟩ := exists_coeffTerm q
  exact ⟨.lt a b, trivial, fun env => by simp [Formula.Holds, ha, hb]⟩

theorem qf_coeff_eq (p q : Coeff) :
    QFDefinable (fun env => coeffEval env p = coeffEval env q) := by
  obtain ⟨a, ha⟩ := exists_coeffTerm p
  obtain ⟨b, hb⟩ := exists_coeffTerm q
  exact ⟨.eq a b, trivial, fun env => by simp [Formula.Holds, ha, hb]⟩

theorem qf_coeff_sign (p : Coeff) (s : SignType) :
    QFDefinable (fun env => SignType.sign (coeffEval env p) = s) := by
  cases s with
  | zero => exact (qf_coeff_eq p 0).congr fun env => by simp
  | neg => exact (qf_coeff_lt p 0).congr fun env => by simp [sign_eq_neg_one_iff]
  | pos => exact (qf_coeff_lt 0 p).congr fun env => by simp [sign_eq_one_iff]

noncomputable def atomPolys : Formula → Finset ParamPoly
  | .lt a b => {termPoly a - termPoly b}
  | .eq a b => {termPoly a - termPoly b}
  | .fals => ∅
  | .imp φ ψ => atomPolys φ ∪ atomPolys ψ
  | .all φ => atomPolys φ

def signTruth (v : ParamPoly → SignType) : Formula → Prop
  | .lt a b => v (termPoly a - termPoly b) = -1
  | .eq a b => v (termPoly a - termPoly b) = 0
  | .fals => False
  | .imp φ ψ => signTruth v φ → signTruth v ψ
  | .all _ => False

theorem signTruth_congr (φ : Formula) (hφ : φ.IsQF) (v w : ParamPoly → SignType)
    (h : ∀ p ∈ atomPolys φ, v p = w p) : signTruth v φ ↔ signTruth w φ := by
  induction φ with
  | lt a b => simp only [signTruth, h (termPoly a - termPoly b) (by simp [atomPolys])]
  | eq a b => simp only [signTruth, h (termPoly a - termPoly b) (by simp [atomPolys])]
  | fals => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hφ.1 (fun p hp => h p (Finset.mem_union_left _ hp)))
      (ihψ hφ.2 (fun p hp => h p (Finset.mem_union_right _ hp)))
  | all φ ih => exact hφ.elim

theorem holds_iff_signTruth (φ : Formula) (hφ : φ.IsQF) (env : Env) (x : ℝ) :
    φ.Holds (cons x env) ↔
      signTruth (fun p => SignType.sign ((specialize env p).eval x)) φ := by
  induction φ with
  | lt a b =>
    simp only [Formula.Holds, signTruth, sign_eq_neg_one_iff]
    simp [specialize, ← eval_termPoly a env x, ← eval_termPoly b env x, sub_neg]
  | eq a b =>
    simp only [Formula.Holds, signTruth, sign_eq_zero_iff]
    simp [specialize, ← eval_termPoly a env x, ← eval_termPoly b env x, sub_eq_zero]
  | fals => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | all φ ih => exact hφ.elim

def HasSignProjection : Prop :=
  ∀ (s : Finset ParamPoly) (v : s → SignType),
    QFDefinable (fun env => ∃ x : ℝ,
      ∀ p : s, SignType.sign ((specialize env p).eval x) = v p)

theorem QFDefinable.constant (P : Prop) : QFDefinable (fun _ => P) := by
  classical
  by_cases h : P
  · exact QFDefinable.tru.congr fun _ => iff_of_true trivial h
  · exact QFDefinable.fals.congr fun _ => iff_of_false id h

theorem eliminatesOne_of_signProjection (h : HasSignProjection) : EliminatesOne := by
  classical
  intro φ hφ
  let s := atomPolys φ
  let extend : (s → SignType) → ParamPoly → SignType :=
    fun v p => if hp : p ∈ s then v ⟨p, hp⟩ else 0
  have hd : QFDefinable (fun env => ∃ v : s → SignType,
      signTruth (extend v) φ ∧
        ∃ x : ℝ, ∀ p : s, SignType.sign ((specialize env p).eval x) = v p) :=
    QFDefinable.exists_finite _ fun v =>
      (QFDefinable.constant (signTruth (extend v) φ)).and (h s v)
  apply hd.congr
  intro env
  constructor
  · rintro ⟨v, hv, x, hx⟩
    refine ⟨x, (holds_iff_signTruth φ hφ env x).mpr ?_⟩
    apply (signTruth_congr φ hφ (extend v)
      (fun p => SignType.sign ((specialize env p).eval x)) ?_).mp hv
    intro p hp
    simpa [extend, show p ∈ s from hp] using (hx ⟨p, hp⟩).symm
  · rintro ⟨x, hx⟩
    let v : s → SignType := fun p => SignType.sign ((specialize env p).eval x)
    refine ⟨v, ?_, x, fun _ => rfl⟩
    apply (signTruth_congr φ hφ
      (fun p => SignType.sign ((specialize env p).eval x)) (extend v) ?_).mp
        ((holds_iff_signTruth φ hφ env x).mp hx)
    intro p hp
    simp [extend, v, show p ∈ s from hp]

end Submission.Helpers

namespace Submission.Helpers

def FiniteQFMap {α : Type*} (f : Env → α) : Prop :=
  ∃ s : Finset α, (∀ env, f env ∈ s) ∧ ∀ a, QFDefinable (fun env => f env = a)

namespace FiniteQFMap

theorem constant {α : Type*} (a : α) : FiniteQFMap (fun _ => a) := by
  classical
  exact ⟨{a}, fun _ => Finset.mem_singleton_self a,
    fun b => QFDefinable.constant (a = b)⟩

theorem pred {α : Type*} {f : Env → α} (hf : FiniteQFMap f) (P : α → Prop) :
    QFDefinable (fun env => P (f env)) := by
  obtain ⟨s, hs, h⟩ := hf
  apply (QFDefinable.exists_finset s (fun a env => f env = a ∧ P a)
    (fun a _ => (h a).and (QFDefinable.constant (P a)))).congr
  intro env
  exact ⟨fun ⟨_, _, he, hp⟩ => he.symm ▸ hp, fun hp => ⟨f env, hs env, rfl, hp⟩⟩

theorem map {α β : Type*} {f : Env → α} (hf : FiniteQFMap f) (g : α → β) :
    FiniteQFMap (fun env => g (f env)) := by
  classical
  have hpred := hf.pred
  obtain ⟨s, hs, _⟩ := hf
  exact ⟨s.image g, fun env => Finset.mem_image_of_mem g (hs env),
    fun b => hpred (fun a => g a = b)⟩

theorem pair {α β : Type*} {f : Env → α} {g : Env → β}
    (hf : FiniteQFMap f) (hg : FiniteQFMap g) :
    FiniteQFMap (fun env => (f env, g env)) := by
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨s ×ˢ t, fun env => Finset.mem_product.mpr ⟨hs env, ht env⟩, ?_⟩
  rintro ⟨a, b⟩
  exact ((h a).and (k b)).congr fun _ => by simp

theorem map₂ {α β γ : Type*} {f : Env → α} {g : Env → β}
    (hf : FiniteQFMap f) (hg : FiniteQFMap g) (k : α → β → γ) :
    FiniteQFMap (fun env => k (f env) (g env)) :=
  (hf.pair hg).map (fun a => k a.1 a.2)

theorem congr {α : Type*} {f g : Env → α} (hf : FiniteQFMap f)
    (h : ∀ env, f env = g env) : FiniteQFMap g := by
  simpa only [show f = g from funext h] using hf

theorem ite {α : Type*} (P : Env → Prop) [DecidablePred P] (hP : QFDefinable P)
    {f g : Env → α} (hf : FiniteQFMap f) (hg : FiniteQFMap g) :
    FiniteQFMap (fun env => if P env then f env else g env) := by
  classical
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro env
    dsimp only
    split_ifs
    · exact Finset.mem_union_left _ (hs env)
    · exact Finset.mem_union_right _ (ht env)
  · intro a
    exact ((hP.and (h a)).or (hP.not.and (k a))).congr
      (fun env => by by_cases he : P env <;> simp [he])

end FiniteQFMap

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial

noncomputable def rootQuery (p q : ParamPoly) (env : Env) : ℚ :=
  ∑ x ∈ (specialize env p).roots.toFinset,
    (SignType.sign ((specialize env q).eval x) : ℚ)

abbrev SignConditions := List (ParamPoly × SignType)

def meets (cs : SignConditions) (env : Env) (x : ℝ) : Prop :=
  ∀ c ∈ cs, SignType.sign ((specialize env c.1).eval x) = c.2

noncomputable def constrainedQuery (p : ParamPoly) (cs : SignConditions) (q : ParamPoly)
    (env : Env) : ℚ := by
  classical
  exact ∑ x ∈ (specialize env p).roots.toFinset,
    if meets cs env x then (SignType.sign ((specialize env q).eval x) : ℚ) else 0

def weight₀ (s : SignType) : ℚ := if s = 0 then 1 else 0

def weight₁ (s : SignType) : ℚ := (s : ℚ) / 2

def weight₂ (s : SignType) : ℚ := if s = 0 then -1 else 1 / 2

theorem sign_indicator (s t : SignType) :
    (if t = s then (1 : ℚ) else 0) =
      weight₀ s + weight₁ s * (t : ℚ) + weight₂ s * (t : ℚ) ^ 2 := by
  cases s <;> cases t <;> norm_num [weight₀, weight₁, weight₂]

theorem weighted_sign_indicator (s t : SignType) (z : ℚ) :
    (if t = s then z else 0) =
      weight₀ s * z + weight₁ s * (z * (t : ℚ)) + weight₂ s * (z * (t : ℚ) ^ 2) := by
  calc
    _ = (if t = s then (1 : ℚ) else 0) * z := by split_ifs <;> simp
    _ = _ := by rw [sign_indicator]; ring

theorem constrainedQuery_nil (p q : ParamPoly) :
    constrainedQuery p [] q = rootQuery p q := by
  funext env
  simp [constrainedQuery, rootQuery, meets]

theorem constrainedQuery_cons (p a q : ParamPoly) (s : SignType) (cs : SignConditions)
    (env : Env) :
    constrainedQuery p ((a, s) :: cs) q env =
      weight₀ s * constrainedQuery p cs q env +
      weight₁ s * constrainedQuery p cs (q * a) env +
      weight₂ s * constrainedQuery p cs (q * a ^ 2) env := by
  classical
  simp only [constrainedQuery, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hm : meets ((a, s) :: cs) env x ↔
      SignType.sign ((specialize env a).eval x) = s ∧ meets cs env x := by
    simp [meets]
  by_cases hc : meets cs env x
  · simp only [hm, hc, and_true, if_true]
    simp only [specialize, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
      Polynomial.eval_pow, sign_mul, sign_pow, SignType.coe_mul, SignType.coe_pow]
    exact weighted_sign_indicator s _ _
  · simp [hm, hc]

def HasRootQueries : Prop :=
  ∀ p q : ParamPoly, FiniteQFMap (rootQuery p q)

theorem finiteQF_constrainedQuery (h : HasRootQueries) (p : ParamPoly)
    (cs : SignConditions) (q : ParamPoly) : FiniteQFMap (constrainedQuery p cs q) := by
  induction cs generalizing q with
  | nil => simpa only [constrainedQuery_nil] using h p q
  | cons c cs ih =>
    obtain ⟨a, s⟩ := c
    have hf := ((ih q).pair ((ih (q * a)).pair (ih (q * a ^ 2)))).map
      (fun v => weight₀ s * v.1 + weight₁ s * v.2.1 + weight₂ s * v.2.2)
    exact hf.congr fun env => (constrainedQuery_cons p a q s cs env).symm

theorem constrainedQuery_one_pos_iff (p : ParamPoly) (cs : SignConditions) (env : Env) :
    0 < constrainedQuery p cs 1 env ↔
      ∃ x ∈ (specialize env p).roots.toFinset, meets cs env x := by
  classical
  simp only [constrainedQuery, specialize, Polynomial.map_one, Polynomial.eval_one,
    sign_one, SignType.coe_one]
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => by split_ifs <;> norm_num)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  split_ifs <;> simp_all

theorem qfExistsRootMeets (h : HasRootQueries) (p : ParamPoly) (cs : SignConditions) :
    QFDefinable (fun env =>
      ∃ x ∈ (specialize env p).roots.toFinset, meets cs env x) :=
  ((finiteQF_constrainedQuery h p cs 1).pred (0 < ·)).congr
    (constrainedQuery_one_pos_iff p cs)

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial

noncomputable def queryValues (p : ParamPoly) : Finset ℚ :=
  (Finset.Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ)).image (fun z : ℤ => (z : ℚ))

theorem rootQuery_mem_queryValues (p q : ParamPoly) (env : Env) :
    rootQuery p q env ∈ queryValues p := by
  classical
  let s := (specialize env p).roots.toFinset
  let v : ℝ → ℤ := fun x => (SignType.sign ((specialize env q).eval x) : ℤ)
  have hcard : s.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have hlo : ∀ x, -1 ≤ v x := by
    intro x
    dsimp [v]
    cases SignType.sign ((specialize env q).eval x) <;> norm_num
  have hhi : ∀ x, v x ≤ 1 := by
    intro x
    dsimp [v]
    cases SignType.sign ((specialize env q).eval x) <;> norm_num
  have hsumlo : -(p.natDegree : ℤ) ≤ ∑ x ∈ s, v x := by
    have h₁ := Finset.sum_le_sum (s := s) (fun x _ => hlo x)
    have h₂ : (s.card : ℤ) ≤ p.natDegree := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h₁
    omega
  have hsumhi : ∑ x ∈ s, v x ≤ (p.natDegree : ℤ) := by
    have h₁ := Finset.sum_le_sum (s := s) (fun x _ => hhi x)
    have h₂ : (s.card : ℤ) ≤ p.natDegree := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h₁
    omega
  refine Finset.mem_image.mpr ⟨∑ x ∈ s, v x, Finset.mem_Icc.mpr ⟨hsumlo, hsumhi⟩, ?_⟩
  simp [rootQuery, s, v]

theorem hasRootQueries_of_definable_fibers
    (h : ∀ (p q : ParamPoly) (r : ℚ),
      QFDefinable (fun env => rootQuery p q env = r)) : HasRootQueries := by
  intro p q
  exact ⟨queryValues p, rootQuery_mem_queryValues p q, h p q⟩

theorem qf_specialize_zero (p : ParamPoly) :
    QFDefinable (fun env => specialize env p = 0) := by
  apply (QFDefinable.forall_finset p.support
    (fun i env => coeffEval env (p.coeff i) = 0)
    (fun i _ => (qf_coeff_eq (p.coeff i) 0).congr (fun _ => by simp))).congr
  intro env
  constructor
  · intro h
    ext i
    simp only [specialize, Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i ∈ p.support
    · exact h i hi
    · rw [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  · intro hp i _
    have hi := congrArg (fun q : ℝ[X] => q.coeff i) hp
    simpa [specialize] using hi

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

noncomputable def localCoeff (p : ℝ[X]) (a : ℝ) : ℝ :=
  (p.comp (X + C a)).trailingCoeff

theorem localCoeff_eq_coeff (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p.comp (X + C a)).coeff (p.rootMultiplicity a) := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  rfl

theorem localCoeff_eq_div (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a :=
  eval_divByMonic_eq_trailingCoeff_comp.symm

@[simp] theorem localCoeff_zero (a : ℝ) : localCoeff 0 a = 0 := by
  simp [localCoeff]

theorem localCoeff_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) : localCoeff p a ≠ 0 := by
  rw [localCoeff_eq_div]
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp

theorem localCoeff_mul (p q : ℝ[X]) (a : ℝ) :
    localCoeff (p * q) a = localCoeff p a * localCoeff q a := by
  simp only [localCoeff, mul_comp, trailingCoeff_mul]

@[simp] theorem localCoeff_C (c a : ℝ) : localCoeff (C c) a = c := by
  simp [localCoeff, trailingCoeff]

noncomputable def localCoeffHom (a : ℝ) : ℝ[X] →*₀ ℝ where
  toFun p := localCoeff p a
  map_zero' := localCoeff_zero a
  map_one' := by simp [localCoeff, trailingCoeff]
  map_mul' p q := localCoeff_mul p q a

theorem localCoeff_pow (p : ℝ[X]) (n : ℕ) (a : ℝ) :
    localCoeff (p ^ n) a = localCoeff p a ^ n := (localCoeffHom a).map_pow p n

theorem localCoeff_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (a : ℝ) :
    localCoeff (∏ i ∈ s, p i) a = ∏ i ∈ s, localCoeff (p i) a :=
  map_prod (localCoeffHom a) p s

theorem localCoeff_of_eval_ne_zero {p : ℝ[X]} {a : ℝ} (ha : p.eval a ≠ 0) :
    localCoeff p a = p.eval a := by
  rw [localCoeff_eq_div, rootMultiplicity_eq_zero ha, pow_zero, divByMonic_one]

theorem localCoeff_derivative {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : p.IsRoot a) :
    localCoeff p.derivative a = (p.rootMultiplicity a : ℝ) * localCoeff p a := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hc : p.derivative.comp (X + C a) = (p.comp (X + C a)).derivative := by
    simp [derivative_comp]
  rw [localCoeff_eq_coeff, derivative_rootMultiplicity_of_root ha, hc, coeff_derivative,
    Nat.sub_add_cancel hm, ← localCoeff_eq_coeff]
  have hcast : ((p.rootMultiplicity a - 1 : ℕ) : ℝ) + 1 = (p.rootMultiplicity a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  rw [hcast]
  ring

noncomputable def localIndex (p q : ℝ[X]) (a : ℝ) : ℚ :=
  if q.rootMultiplicity a < p.rootMultiplicity a ∧
      Odd (p.rootMultiplicity a + q.rootMultiplicity a) then
    (SignType.sign (localCoeff p a * localCoeff q a) : ℚ)
  else 0

@[simp] theorem localIndex_zero_left (q : ℝ[X]) (a : ℝ) : localIndex 0 q a = 0 := by
  simp [localIndex]

@[simp] theorem localIndex_zero_right (p : ℝ[X]) (a : ℝ) : localIndex p 0 a = 0 := by
  simp [localIndex]

theorem localIndex_derivative_mul {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X])
    {a : ℝ} (ha : p.IsRoot a) :
    localIndex p (p.derivative * q) a = (SignType.sign (q.eval a) : ℚ) := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hlc : localCoeff p a ≠ 0 := localCoeff_ne_zero hp a
  have hd : p.derivative ≠ 0 := by
    intro hz
    have hh := localCoeff_derivative hp ha
    rw [hz, localCoeff_zero] at hh
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hlc hh.symm
  by_cases hq : q = 0
  · simp [hq]
  have hmprod : (p.derivative * q).rootMultiplicity a =
      p.rootMultiplicity a - 1 + q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero hd hq), derivative_rootMultiplicity_of_root ha]
  by_cases hqa : q.eval a = 0
  · have hmq : 0 < q.rootMultiplicity a := (rootMultiplicity_pos hq).mpr hqa
    simp [localIndex, hmprod, show ¬ (p.rootMultiplicity a - 1 + q.rootMultiplicity a <
      p.rootMultiplicity a) by omega, hqa]
  · have hmq : q.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hqa
    have hlt : p.rootMultiplicity a - 1 < p.rootMultiplicity a := by omega
    have hodd : Odd (p.rootMultiplicity a + (p.rootMultiplicity a - 1)) := by
      refine ⟨p.rootMultiplicity a - 1, ?_⟩
      omega
    rw [localIndex, hmprod, hmq, add_zero, if_pos ⟨hlt, hodd⟩,
      localCoeff_mul, localCoeff_derivative hp ha, localCoeff_of_eval_ne_zero hqa]
    have hpos : 0 < (p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2 :=
      mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_ne_zero hlc)
    rw [show localCoeff p a * ((p.rootMultiplicity a : ℝ) * localCoeff p a * q.eval a) =
        ((p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2) * q.eval a by ring,
      sign_mul, sign_pos hpos, one_mul]

noncomputable def cauchyIndex (p q : ℝ[X]) : ℚ :=
  ∑ a ∈ p.roots.toFinset, localIndex p q a

theorem localData_add_of_order_lt {p q : ℝ[X]} (hp : p ≠ 0) (a : ℝ)
    (h : p.rootMultiplicity a < q.rootMultiplicity a) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a ∧
      localCoeff (p + q) a = localCoeff p a := by
  have hqcoeff : (q.comp (X + C a)).coeff (p.rootMultiplicity a) = 0 := by
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rwa [← rootMultiplicity_eq_natTrailingDegree]
  have hcoeff : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) = localCoeff p a := by
    simp only [add_comp, coeff_add, hqcoeff, add_zero, ← localCoeff_eq_coeff]
  have hn : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) ≠ 0 := by
    rw [hcoeff]
    exact localCoeff_ne_zero hp a
  have hpq : p + q ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hupper : (p + q).rootMultiplicity a ≤ p.rootMultiplicity a := by
    rw [rootMultiplicity_eq_natTrailingDegree]
    exact natTrailingDegree_le_of_ne_zero hn
  have hlower : p.rootMultiplicity a ≤ (p + q).rootMultiplicity a := by
    simpa only [min_eq_left h.le] using rootMultiplicity_add a hpq
  have hm := le_antisymm hupper hlower
  exact ⟨hm, by rw [localCoeff_eq_coeff, hm, hcoeff]⟩

theorem localIndex_mul_right (p r : ℝ[X]) (a : ℝ) : localIndex p (p * r) a = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  simp [localIndex, hm, show ¬ (p.rootMultiplicity a + r.rootMultiplicity a <
    p.rootMultiplicity a) by omega]

theorem localIndex_add_mul (p q r : ℝ[X]) (a : ℝ) :
    localIndex p (q + p * r) a = localIndex p q a := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hq : q = 0
  · simp [hq, localIndex_mul_right]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  by_cases hlt : q.rootMultiplicity a < p.rootMultiplicity a
  · have hlt' : q.rootMultiplicity a < (p * r).rootMultiplicity a := by
      rw [hm]
      omega
    obtain ⟨ho, hc⟩ := localData_add_of_order_lt hq a hlt'
    simp only [localIndex, ho, hc]
  · have hge : p.rootMultiplicity a ≤ q.rootMultiplicity a := Nat.le_of_not_gt hlt
    by_cases hsum : q + p * r = 0
    · simp [hsum, localIndex, show ¬ (q.rootMultiplicity a < p.rootMultiplicity a) from hlt]
    · have hnew : p.rootMultiplicity a ≤ (q + p * r).rootMultiplicity a := by
        apply le_trans (le_min hge ?_) (rootMultiplicity_add a hsum)
        rw [hm]
        omega
      simp [localIndex, hlt, not_lt.mpr hnew]

theorem cauchyIndex_mod (p q : ℝ[X]) : cauchyIndex p (q % p) = cauchyIndex p q := by
  classical
  apply Finset.sum_congr rfl
  intro a _
  have h := localIndex_add_mul p (q % p) (q / p) a
  simpa only [EuclideanDomain.mod_add_div] using h.symm

theorem localIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    localIndex p (C c * q) a = localIndex p q a := by
  by_cases hq : q = 0
  · simp [hq]
  have hm : (C c * q).rootMultiplicity a = q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc.ne') hq), rootMultiplicity_C,
      zero_add]
  simp only [localIndex, hm]
  split_ifs
  · rw [localCoeff_mul, localCoeff_C,
      mul_left_comm (localCoeff p a) c (localCoeff q a), sign_mul, sign_pos hc, one_mul]
  · rfl

theorem cauchyIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    cauchyIndex p (C c * q) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_C_mul_pos p q hc a)

theorem cauchyIndex_add_mul (p q r : ℝ[X]) :
    cauchyIndex p (q + p * r) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_add_mul p q r a)

theorem cauchyIndex_of_natDegree_zero {p : ℝ[X]} (hp : p.natDegree = 0) (q : ℝ[X]) :
    cauchyIndex p q = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp]
  simp [cauchyIndex]

noncomputable def polyJump (p : ℝ[X]) (a : ℝ) : ℚ :=
  if Odd (p.rootMultiplicity a) then (SignType.sign (localCoeff p a) : ℚ) else 0

theorem localIndex_reciprocal (p q : ℝ[X]) (a : ℝ) :
    localIndex p q a + localIndex q p a = polyJump (p * q) a := by
  by_cases hp : p = 0
  · simp [hp, polyJump]
  by_cases hq : q = 0
  · simp [hq, polyJump]
  rw [polyJump, rootMultiplicity_mul (mul_ne_zero hp hq), localCoeff_mul]
  rcases lt_trichotomy (p.rootMultiplicity a) (q.rootMultiplicity a) with hlt | heq | hgt
  · simp [localIndex, hlt, hlt.not_gt, Nat.add_comm, mul_comm]
  · have he : ¬ Odd (q.rootMultiplicity a + q.rootMultiplicity a) :=
      Nat.not_odd_iff_even.mpr ⟨_, rfl⟩
    simp [localIndex, heq, he]
  · simp [localIndex, hgt, hgt.not_gt]

noncomputable def polyJumpSum (p : ℝ[X]) : ℚ := ∑ a ∈ p.roots.toFinset, polyJump p a

theorem cauchyIndex_reciprocal (p q : ℝ[X]) :
    cauchyIndex p q + cauchyIndex q p = polyJumpSum (p * q) := by
  classical
  by_cases hp : p = 0
  · simp [hp, cauchyIndex, polyJumpSum]
  by_cases hq : q = 0
  · simp [hq, cauchyIndex, polyJumpSum]
  have hpq := mul_ne_zero hp hq
  have hs₁ : p.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_left
  have hs₂ : q.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_right
  have hsum₁ : cauchyIndex p q = ∑ a ∈ (p * q).roots.toFinset, localIndex p q a := by
    apply Finset.sum_subset hs₁
    intro a _ ha
    have hn : ¬ p.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  have hsum₂ : cauchyIndex q p = ∑ a ∈ (p * q).roots.toFinset, localIndex q p a := by
    apply Finset.sum_subset hs₂
    intro a _ ha
    have hn : ¬ q.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => localIndex_reciprocal p q a)

theorem rootQuery_eq_cauchyIndex (p q : ParamPoly) (env : Env) :
    rootQuery p q env = cauchyIndex (specialize env p)
      ((specialize env p).derivative * specialize env q) := by
  classical
  by_cases hp : specialize env p = 0
  · simp [rootQuery, cauchyIndex, hp]
  apply Finset.sum_congr rfl
  intro a ha
  exact (localIndex_derivative_mul hp (specialize env q)
    ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha))).symm

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

noncomputable def orderSign (a b : ℝ) : ℚ := if a < b then -1 else 1

noncomputable def orderSignSum (s : Finset ℝ) : ℚ :=
  ∑ a ∈ s, ∏ b ∈ s, orderSign a b

theorem orderSignSum_eq (s : Finset ℝ) :
    orderSignSum s = if Odd s.card then 1 else 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [orderSignSum]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have htop : (∏ b ∈ s, orderSign a b) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      exact if_neg (hlt b hb).not_gt
    have hrest : (∑ b ∈ s, orderSign b a * ∏ c ∈ s, orderSign b c) =
        -orderSignSum s := by
      rw [orderSignSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [orderSign, if_pos (hlt b hb), neg_one_mul]
    have hrec : orderSignSum (insert a s) = 1 - orderSignSum s := by
      simp only [orderSignSum, Finset.sum_insert ha, Finset.prod_insert ha]
      rw [show orderSign a a = 1 by simp [orderSign], one_mul, htop, hrest]
      simp only [sub_eq_add_neg, orderSignSum]
    rw [hrec, ih, Finset.card_insert_of_notMem ha]
    have hpar : Odd (s.card + 1) ↔ ¬ Odd s.card := by
      simp only [Nat.odd_iff]
      omega
    simp only [hpar]
    by_cases h : Odd s.card <;> simp [h]

theorem sign_eval_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) (x : ℝ) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  have hn : ∀ y, ¬ p.IsRoot y := by
    intro y hy
    have hm := (mem_roots hp).mpr hy
    simp only [hr, Multiset.notMem_zero] at hm
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have he : p.eval x < 0 := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (fun y hy => (hn y hy).elim) hneg.le
    rw [sign_neg he, sign_neg hneg]
  · have he : 0 < p.eval x := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (hn y hy).elim) hpos.le
    rw [sign_pos he, sign_pos hpos]

theorem even_natDegree_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) :
    Even p.natDegree := by
  have hn : ∀ y, ¬ p.IsRoot y := by
    intro y hy
    have hm := (mem_roots hp).mpr hy
    simp only [hr, Multiset.notMem_zero] at hm
  by_contra he
  have ho : Odd p.natDegree := Nat.not_even_iff_odd.mp he
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have h₁ : p.eval 0 < 0 := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (fun y hy => (hn y hy).elim) hneg.le
    have h₂ : Int.negOnePow p.natDegree * p.eval 0 < 0 :=
      negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
        (fun y hy => (hn y hy).elim) hneg.le
    rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at h₂
    norm_num at h₂
    linarith
  · have h₁ : 0 < p.eval 0 := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy => (hn y hy).elim) hpos.le
    have h₂ : 0 < Int.negOnePow p.natDegree * p.eval 0 :=
      zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (fun y hy => (hn y hy).elim) hpos.le
    rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at h₂
    norm_num at h₂
    linarith

noncomputable def activeRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun a => Odd (p.rootMultiplicity a))

theorem sign_localCoeff_linear (a b : ℝ) :
    SignType.sign (localCoeff (X - C b) a) = if a < b then -1 else 1 := by
  by_cases he : a = b
  · subst b
    simp [localCoeff, sub_comp, trailingCoeff, natTrailingDegree_X]
  have hn : (X - C b : ℝ[X]).eval a ≠ 0 := by simpa using sub_ne_zero.mpr he
  rw [localCoeff_of_eval_ne_zero hn]
  simp only [eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne he with hlt | hgt
  · rw [if_pos hlt, sign_neg (sub_neg.mpr hlt)]
  · rw [if_neg hgt.not_gt, sign_pos (sub_pos.mpr hgt)]

theorem sign_localCoeff_roots {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    SignType.sign (localCoeff p a) = SignType.sign p.leadingCoeff *
      ∏ b ∈ activeRoots p, (if a < b then (-1 : SignType) else 1) := by
  classical
  obtain ⟨r, hfac, _, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hrlead : r.leadingCoeff = p.leadingCoeff := by
    have hh := congrArg leadingCoeff hfac
    simpa only [leadingCoeff_mul, (monic_multisetProd_X_sub_C p.roots).leadingCoeff, one_mul]
      using hh
  have hran : r.eval a ≠ 0 := by
    intro hz
    have hm := (mem_roots hrne).mpr hz
    simp only [hr, Multiset.notMem_zero] at hm
  have hrlocal : SignType.sign (localCoeff r a) = SignType.sign p.leadingCoeff := by
    rw [localCoeff_of_eval_ne_zero hran, sign_eval_of_roots_empty hrne hr, hrlead]
  have factorByMultiplicity :
      (p.roots.map fun a => X - C a).prod =
        p.roots.toFinset.prod fun a => (X - C a) ^ p.rootMultiplicity a := by
    simp only [count_roots, Finset.prod_multiset_map_count]
  rw [factorByMultiplicity] at hfac
  conv_lhs => rw [← hfac, localCoeff_mul, sign_mul, hrlocal]
  rw [mul_comm]
  congr 1
  rw [localCoeff_prod]
  change signHom (∏ b ∈ p.roots.toFinset, localCoeff ((X - C b) ^ p.rootMultiplicity b) a) = _
  rw [map_prod]
  simp only [signHom_apply, localCoeff_pow, sign_pow]
  rw [activeRoots, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases ho : Odd (p.rootMultiplicity b)
  · rw [if_pos ho, SignType.pow_odd _ ho, sign_localCoeff_linear]
  · rw [if_neg ho, SignType.pow_even _ (Nat.not_odd_iff_even.mp ho)
      (sign_ne_zero.mpr (localCoeff_ne_zero (X_sub_C_ne_zero b) a))]

theorem odd_activeRoots_iff {p : ℝ[X]} (hp : p ≠ 0) :
    Odd (activeRoots p).card ↔ Odd p.natDegree := by
  classical
  obtain ⟨r, hfac, hdeg, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hre := even_natDegree_of_roots_empty hrne hr
  have hc : (∑ a ∈ p.roots.toFinset, p.rootMultiplicity a) = p.roots.card := by
    simpa only [← count_roots] using Multiset.toFinset_sum_count_eq p.roots
  have hs : Odd p.roots.card ↔ Odd (activeRoots p).card := by
    rw [← hc]
    exact Finset.odd_sum_iff_odd_card_odd _
  apply hs.symm.trans
  rw [← hdeg, Nat.odd_add]
  simp [hre]

theorem polyJumpSum_eq (p : ℝ[X]) :
    polyJumpSum p = if Odd p.natDegree then (SignType.sign p.leadingCoeff : ℚ) else 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp, polyJumpSum]
  have hlocal (a : ℝ) : (SignType.sign (localCoeff p a) : ℚ) =
      (SignType.sign p.leadingCoeff : ℚ) * ∏ b ∈ activeRoots p, orderSign a b := by
    rw [sign_localCoeff_roots hp a, SignType.coe_mul]
    congr 1
    change SignType.castHom (∏ b ∈ activeRoots p, if a < b then (-1 : SignType) else 1) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b _
    by_cases hab : a < b <;> simp [orderSign, hab]
  simp only [polyJumpSum, polyJump, hlocal]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  change (SignType.sign p.leadingCoeff : ℚ) * orderSignSum (activeRoots p) = _
  rw [orderSignSum_eq]
  simp only [odd_activeRoots_iff hp]
  split_ifs <;> simp

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

theorem qf_specialize_natDegree_le (p : ParamPoly) (n : ℕ) :
    QFDefinable (fun env => (specialize env p).natDegree ≤ n) := by
  apply (QFDefinable.forall_finset (p.support.filter (n < ·))
    (fun i env => coeffEval env (p.coeff i) = 0)
    (fun i _ => (qf_coeff_eq (p.coeff i) 0).congr (fun _ => by simp))).congr
  intro env
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i hi
    simp only [specialize, coeff_map]
    by_cases his : i ∈ p.support
    · exact h i (Finset.mem_filter.mpr ⟨his, hi⟩)
    · rw [mem_support_iff, not_not] at his
      simp [his]
  · intro h i hi
    simpa [specialize] using h i (Finset.mem_filter.mp hi).2

theorem qf_specialize_natDegree_eq (p : ParamPoly) (n : ℕ) :
    QFDefinable (fun env => (specialize env p).natDegree = n) := by
  cases n with
  | zero => exact (qf_specialize_natDegree_le p 0).congr (fun _ => by omega)
  | succ n =>
    exact ((qf_specialize_natDegree_le p (n + 1)).and
      (qf_specialize_natDegree_le p n).not).congr (fun _ => by omega)

theorem finiteQF_coeffSign (p : Coeff) :
    FiniteQFMap (fun env => SignType.sign (coeffEval env p)) := by
  exact ⟨Finset.univ, fun _ => Finset.mem_univ _, qf_coeff_sign p⟩

noncomputable def jumpValue (p : ParamPoly) (env : Env) : ℚ :=
  if Odd (specialize env p).natDegree then (SignType.sign (specialize env p).leadingCoeff : ℚ)
  else 0

theorem qf_jumpValue (p : ParamPoly) (r : ℚ) :
    QFDefinable (fun env => jumpValue p env = r) := by
  have hval (n : ℕ) : QFDefinable (fun env =>
      (if Odd n then (SignType.sign (coeffEval env (p.coeff n)) : ℚ) else 0) = r) := by
    by_cases hn : Odd n
    · exact ((finiteQF_coeffSign (p.coeff n)).pred (fun s => (s : ℚ) = r)).congr
        (fun _ => by simp [hn])
    · exact (QFDefinable.constant ((0 : ℚ) = r)).congr (fun _ => by simp [hn])
  apply (QFDefinable.exists_finset (Finset.range (p.natDegree + 1))
    (fun n env => (specialize env p).natDegree = n ∧
      (if Odd n then (SignType.sign (coeffEval env (p.coeff n)) : ℚ) else 0) = r)
    (fun n _ => (qf_specialize_natDegree_eq p n).and (hval n))).congr
  intro env
  have hlc : (specialize env p).leadingCoeff =
      coeffEval env (p.coeff (specialize env p).natDegree) := by
    simp only [leadingCoeff, specialize, coeff_map]
  constructor
  · rintro ⟨n, _, hn, hv⟩
    subst n
    simpa only [jumpValue, hlc] using hv
  · intro hv
    refine ⟨(specialize env p).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, ?_⟩
    simpa only [jumpValue, hlc] using hv

theorem finiteQF_jumpValue (p : ParamPoly) : FiniteQFMap (jumpValue p) := by
  classical
  refine ⟨Finset.univ.image (fun s : SignType => (s : ℚ)), ?_, qf_jumpValue p⟩
  intro env
  unfold jumpValue
  split_ifs
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

theorem finiteQF_polyJumpSum (p : ParamPoly) :
    FiniteQFMap (fun env => polyJumpSum (specialize env p)) :=
  (finiteQF_jumpValue p).congr (fun env => (polyJumpSum_eq (specialize env p)).symm)

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

theorem exists_even_pseudo_remainder (p q : ParamPoly) (hpd : 0 < p.natDegree) :
    ∃ (k : ℕ) (s r : ParamPoly),
      C (p.leadingCoeff ^ (2 * k)) * q = p * s + r ∧ r.natDegree < p.natDegree := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpd
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  induction q using Polynomial.degree_lt_wf.induction with
  | h q ih =>
    by_cases hq : q = 0
    · exact ⟨0, 0, 0, by simp [hq], by simpa using hpd⟩
    by_cases hlow : q.natDegree < p.natDegree
    · exact ⟨0, 0, q, by simp, hlow⟩
    have hqc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
    let a : ParamPoly := C q.leadingCoeff * X ^ (q.natDegree - p.natDegree)
    let u : ParamPoly := C p.leadingCoeff * q
    let v : ParamPoly := a * p
    let t : ParamPoly := u - v
    have ha : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr hqc) (pow_ne_zero _ X_ne_zero)
    have hu : u ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hq
    have hv : v ≠ 0 := mul_ne_zero ha hp
    have hnu : u.natDegree = q.natDegree := by
      dsimp [u]
      rw [natDegree_mul (C_ne_zero.mpr hc) hq, natDegree_C, zero_add]
    have hnv : v.natDegree = q.natDegree := by
      dsimp [v]
      rw [natDegree_mul ha hp]
      dsimp [a]
      rw [natDegree_C_mul_X_pow _ _ hqc]
      omega
    have hdu : u.degree = q.degree := by
      rw [degree_eq_natDegree hu, degree_eq_natDegree hq, hnu]
    have hdv : v.degree = q.degree := by
      rw [degree_eq_natDegree hv, degree_eq_natDegree hq, hnv]
    have hlc : u.leadingCoeff = v.leadingCoeff := by
      change (C p.leadingCoeff * q).leadingCoeff =
        ((C q.leadingCoeff * X ^ (q.natDegree - p.natDegree)) * p).leadingCoeff
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C_mul_X_pow]
      exact mul_comm _ _
    have ht : t.degree < q.degree :=
      (degree_sub_lt_left (hdu.trans hdv.symm) hu hlc).trans_eq hdu
    obtain ⟨k, s, r, hid, hr⟩ := ih t ht
    refine ⟨k + 1, C (p.leadingCoeff ^ (2 * k + 1)) * a + C p.leadingCoeff * s,
      C p.leadingCoeff * r, ?_, ?_⟩
    · dsimp [t, u, v] at hid
      simp only [Nat.mul_add, Nat.mul_one, map_pow, map_mul, pow_add, pow_one, pow_two] at hid ⊢
      linear_combination C p.leadingCoeff * hid
    · have hle : (C p.leadingCoeff * r).natDegree ≤ (C p.leadingCoeff).natDegree + r.natDegree :=
        natDegree_mul_le
      simp only [natDegree_C, zero_add] at hle
      exact hle.trans_lt hr

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

theorem finiteQF_cauchyIndex (p q : ParamPoly) :
    FiniteQFMap (fun env => cauchyIndex (specialize env p) (specialize env q)) := by
  classical
  by_cases hd : p.natDegree = 0
  · apply (FiniteQFMap.constant (0 : ℚ)).congr
    intro env
    have hreal : (specialize env p).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact natDegree_map_le.trans hd.le
    exact (cauchyIndex_of_natDegree_zero hreal (specialize env q)).symm
  have hpd : 0 < p.natDegree := Nat.pos_of_ne_zero hd
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hpd
  have hedeg : p.eraseLead.natDegree < p.natDegree := by
    by_cases he : p.eraseLead = 0
    · simpa [he] using hpd
    · exact (natDegree_lt_natDegree_iff he).mpr (p.degree_eraseLead_lt hp)
  obtain ⟨k, s, r, hdiv, hrdeg⟩ := exists_even_pseudo_remainder p q hpd
  have hz := finiteQF_cauchyIndex p.eraseLead q
  have hn := (finiteQF_polyJumpSum (p * r)).map₂ (finiteQF_cauchyIndex r p) (· - ·)
  have htest : QFDefinable (fun env => coeffEval env p.leadingCoeff = 0) :=
    (qf_coeff_eq p.leadingCoeff 0).congr (fun _ => by simp)
  apply (FiniteQFMap.ite (fun env => coeffEval env p.leadingCoeff = 0) htest hz hn).congr
  intro env
  split_ifs with hc
  · have he : specialize env p.eraseLead = specialize env p := by
      have hh := congrArg (specialize env) p.eraseLead_add_C_mul_X_pow
      simpa only [specialize, Polynomial.map_add, Polynomial.map_mul, map_C, hc,
        C_0, zero_mul, add_zero] using hh
    rw [he]
  · have hpos : 0 < coeffEval env p.leadingCoeff ^ (2 * k) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero hc) k
    have hdiv' : C (coeffEval env p.leadingCoeff ^ (2 * k)) * specialize env q =
        specialize env p * specialize env s + specialize env r := by
      have hh := congrArg (specialize env) hdiv
      simpa [specialize] using hh
    have hrem : cauchyIndex (specialize env p) (specialize env q) =
        cauchyIndex (specialize env p) (specialize env r) := by
      calc
        _ = cauchyIndex (specialize env p)
            (C (coeffEval env p.leadingCoeff ^ (2 * k)) * specialize env q) :=
          (cauchyIndex_C_mul_pos _ _ hpos).symm
        _ = cauchyIndex (specialize env p)
            (specialize env p * specialize env s + specialize env r) := by rw [hdiv']
        _ = cauchyIndex (specialize env p) (specialize env r) := by
          rw [add_comm, cauchyIndex_add_mul]
    have hrec := cauchyIndex_reciprocal (specialize env p) (specialize env r)
    have hmul : specialize env (p * r) = specialize env p * specialize env r := by
      simp [specialize]
    rw [hmul]
    linarith
termination_by p.natDegree
decreasing_by all_goals assumption

theorem hasRootQueries : HasRootQueries := by
  intro p q
  apply (finiteQF_cauchyIndex p (p.derivative * q)).congr
  intro env
  rw [rootQuery_eq_cauchyIndex]
  congr 1
  simp [specialize, derivative_map]

end Submission.Helpers

namespace Submission.Helpers

open Filter Set
open scoped Topology Polynomial

theorem exists_same_sign_isLocalMax {ι : Type*} [Fintype ι]
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (f : ℝ → ℝ) (hf : Continuous f) (hlim : Tendsto f (cocompact ℝ) (𝓝 0))
    (hzero : ∀ y, (∃ i, g i y = 0) → f y = 0)
    (x : ℝ) (hx : ∀ i, g i x ≠ 0) (hfx : 0 < f x) :
    ∃ y, (∀ i, SignType.sign (g i y) = SignType.sign (g i x)) ∧ IsLocalMax f y := by
  let S : Set ℝ := {y | ∀ i, 0 < g i x * g i y}
  let T : Set ℝ := {y | ∀ i, 0 ≤ g i x * g i y}
  have hopen : IsOpen S := by
    simp only [S, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((hg i).const_mul _)
  have hclosed : IsClosed T := by
    simp only [T, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((hg i).const_mul _)
  have hxT : x ∈ T := fun i => mul_self_nonneg _
  have hevent : ∀ᶠ y in cocompact ℝ ⊓ 𝓟 T, f y ≤ f x :=
    ((hlim.eventually (gt_mem_nhds hfx)).mono (fun _ hy => hy.le)).filter_mono inf_le_left
  obtain ⟨y, hyT, hmax⟩ := hf.continuousOn.exists_isMaxOn' hclosed hxT hevent
  have hfy : 0 < f y := hfx.trans_le (hmax hxT)
  have hyS : y ∈ S := by
    intro i
    apply lt_of_le_of_ne (hyT i)
    intro heq
    have hiy : g i y = 0 := (mul_eq_zero.mp heq.symm).resolve_left (hx i)
    exact hfy.ne' (hzero y ⟨i, hiy⟩)
  refine ⟨y, ?_, hmax.isLocalMax ?_⟩
  · intro i
    rcases mul_pos_iff.mp (hyS i) with hpos | hneg
    · rw [sign_pos hpos.1, sign_pos hpos.2]
    · rw [sign_neg hneg.1, sign_neg hneg.2]
  · exact mem_of_superset (hopen.mem_nhds hyS) (fun z hz i => (hz i).le)

open Polynomial

noncomputable def normalizedSquare (p : ℝ[X]) (N : ℕ) : ℝ → ℝ :=
  fun x => p.eval x ^ 2 / (x ^ 2 + 1) ^ N

theorem continuous_normalizedSquare (p : ℝ[X]) (N : ℕ) :
    Continuous (normalizedSquare p N) := by
  exact (p.differentiable.continuous.pow 2).div
    (((continuous_id.pow 2).add continuous_const).pow N)
    (fun x => pow_ne_zero N (by positivity))

theorem normalizedSquare_pos {p : ℝ[X]} {N : ℕ} {x : ℝ} (hx : p.eval x ≠ 0) :
    0 < normalizedSquare p N x := by
  exact div_pos (sq_pos_of_ne_zero hx) (pow_pos (by positivity) _)

theorem tendsto_normalizedSquare {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : Tendsto (normalizedSquare p N) (cocompact ℝ) (𝓝 0) := by
  have hdeg : (p ^ 2).degree < ((X ^ 2 + C 1 : ℝ[X]) ^ N).degree := by
    rw [← natDegree_lt_natDegree_iff (pow_ne_zero 2 hp), natDegree_pow,
      natDegree_pow, natDegree_X_pow_add_C]
    omega
  have he : (fun x : ℝ => (p ^ 2).eval x / (((X ^ 2 + C 1 : ℝ[X]) ^ N).eval x)) =
      normalizedSquare p N := by
    funext x
    simp [normalizedSquare]
  rw [← he, cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · exact Polynomial.div_tendsto_atBot_zero_of_degree_lt hdeg
  · exact Polynomial.div_tendsto_atTop_zero_of_degree_lt hdeg

noncomputable def criticalPoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  (X ^ 2 + 1) * p.derivative - C (N : ℝ) * (X * p)

theorem coeff_criticalPoly (p : ℝ[X]) (N : ℕ) :
    (criticalPoly p N).coeff (p.natDegree + 1) =
      ((p.natDegree : ℝ) - N) * p.leadingCoeff := by
  have hz : p.derivative.coeff (p.natDegree + 1) = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  simp only [criticalPoly, add_mul, one_mul, coeff_sub, coeff_add, coeff_C_mul,
    coeff_X_mul, hz, add_zero]
  cases hn : p.natDegree with
  | zero =>
    simp [coeff_X_pow_mul', ← coeff_natDegree, hn]
  | succ n =>
    rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul, coeff_derivative]
    rw [← coeff_natDegree, hn]
    push_cast
    ring

theorem criticalPoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : criticalPoly p N ≠ 0 := by
  intro hz
  have hcoef := coeff_criticalPoly p N
  rw [hz, coeff_zero] at hcoef
  have hn : (p.natDegree : ℝ) - N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne)
  exact mul_ne_zero hn (leadingCoeff_ne_zero.mpr hp) hcoef.symm

theorem eval_mul_criticalPoly_eq_zero {p : ℝ[X]} {N : ℕ} {x : ℝ}
    (hx : IsLocalMax (normalizedSquare p (N + 1)) x) :
    (p * criticalPoly p (N + 1)).eval x = 0 := by
  have hb : x ^ 2 + 1 ≠ 0 := by positivity
  have hb' := ((hasDerivAt_id x).pow 2).add_const (1 : ℝ)
  have hd := ((p.hasDerivAt x).pow 2).div (hb'.pow (N + 1)) (pow_ne_zero _ hb)
  have he : ((fun y : ℝ => p.eval y) ^ 2 /
      (fun y : ℝ => ((id : ℝ → ℝ) ^ 2) y + 1) ^ (N + 1)) =
        normalizedSquare p (N + 1) := by
    funext y
    simp [normalizedSquare]
  rw [he] at hd
  have hz := hx.deriv_eq_zero
  rw [hd.deriv] at hz
  have hz' := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (pow_ne_zero _ hb))
  have hf : (2 * (x ^ 2 + 1) ^ N) * (p * criticalPoly p (N + 1)).eval x = 0 := by
    simp only [criticalPoly, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C]
    simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.reduceSub, pow_one, mul_one] at hz'
    rw [pow_succ (x ^ 2 + 1) N] at hz'
    convert hz' using 1
    ring
  exact (mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero N hb))

noncomputable def samplePoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  p * criticalPoly p (N + 1)

theorem samplePoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) : samplePoly p N ≠ 0 :=
  mul_ne_zero hp (criticalPoly_ne_zero hp (by omega))

theorem existsRootSameSign {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (hp : ∀ i, p i ≠ 0) (N : ℕ) (hN : (∏ i, p i).natDegree ≤ N) (x : ℝ) :
    ∃ y ∈ (samplePoly (∏ i, p i) N).roots.toFinset,
      ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x) := by
  classical
  let P := ∏ i, p i
  change P.natDegree ≤ N at hN
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hsample : samplePoly P N ≠ 0 := samplePoly_ne_zero hP hN
  have hzero : ∀ y, (∃ i, (p i).eval y = 0) → normalizedSquare P (N + 1) y = 0 := by
    rintro y ⟨i, hi⟩
    have hy : P.eval y = 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [normalizedSquare, hy]
  by_cases hx : ∃ i, (p i).eval x = 0
  · obtain ⟨i, hi⟩ := hx
    refine ⟨x, ?_, fun _ => rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    rw [IsRoot, samplePoly, eval_mul]
    apply mul_eq_zero.mpr ∘ Or.inl
    simp only [P, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · have hx' : ∀ i, (p i).eval x ≠ 0 := by simpa using hx
    have hPx : P.eval x ≠ 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx' i)
    obtain ⟨y, hy, hmax⟩ := exists_same_sign_isLocalMax (fun i => (p i).eval)
      (fun i => (p i).differentiable.continuous) (normalizedSquare P (N + 1))
      (continuous_normalizedSquare P (N + 1))
      (tendsto_normalizedSquare hP (by omega)) hzero x hx' (normalizedSquare_pos hPx)
    refine ⟨y, ?_, hy⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    exact eval_mul_criticalPoly_eq_zero hmax

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

noncomputable def conditionsOf (s : Finset ParamPoly) (v : s → SignType) : SignConditions :=
  s.attach.toList.map (fun p => (p.1, v p))

theorem meets_conditionsOf (s : Finset ParamPoly) (v : s → SignType) (env : Env) (x : ℝ) :
    meets (conditionsOf s v) env x ↔
      ∀ p : s, SignType.sign ((specialize env p).eval x) = v p := by
  constructor
  · intro h p
    apply h (p.1, v p)
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ p), rfl⟩
  · intro h c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact h p

noncomputable def familyProduct (s : Finset ParamPoly) : ParamPoly := ∏ p ∈ s, p

noncomputable def parameterSample (s : Finset ParamPoly) : ParamPoly :=
  let p := familyProduct s
  p * ((X ^ 2 + 1) * p.derivative - C (p.natDegree + 1 : Coeff) * (X * p))

theorem specialize_familyProduct (s : Finset ParamPoly) (env : Env) :
    specialize env (familyProduct s) = ∏ p : s, specialize env p := by
  rw [Finset.prod_coe_sort]
  exact Polynomial.map_prod (coeffEval env) (fun p => p) s

theorem specialize_parameterSample (s : Finset ParamPoly) (env : Env) :
    specialize env (parameterSample s) =
      samplePoly (specialize env (familyProduct s)) (familyProduct s).natDegree := by
  simp [parameterSample, samplePoly, criticalPoly, specialize, derivative_map]

theorem signProjection_of_rootQueries (h : HasRootQueries) : HasSignProjection := by
  classical
  intro s v
  have hd : QFDefinable (fun env => ∃ t ∈ s.powerset,
      ∃ x ∈ (specialize env (parameterSample t)).roots.toFinset,
        ∀ p : s, SignType.sign ((specialize env p).eval x) = v p) := by
    apply QFDefinable.exists_finset
    intro t _
    exact (qfExistsRootMeets h (parameterSample t) (conditionsOf s v)).congr
      (fun env => by simp only [meets_conditionsOf])
  apply hd.congr
  intro env
  constructor
  · rintro ⟨t, _, x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    let t := s.filter (fun p => specialize env p ≠ 0)
    have hts : t ⊆ s := Finset.filter_subset _ _
    have ht : ∀ p : t, specialize env p ≠ 0 := fun p =>
      (Finset.mem_filter.mp p.2).2
    have hdegree : (∏ p : t, specialize env p).natDegree ≤ (familyProduct t).natDegree := by
      rw [← specialize_familyProduct]
      exact natDegree_map_le
    obtain ⟨y, hy, hsign⟩ := existsRootSameSign (fun p : t => specialize env p)
      ht (familyProduct t).natDegree hdegree x
    refine ⟨t, Finset.mem_powerset.mpr hts, y, ?_, ?_⟩
    · simpa only [specialize_parameterSample, specialize_familyProduct] using hy
    · intro p
      by_cases hp : p.1 ∈ t
      · exact (hsign ⟨p, hp⟩).trans (hx p)
      · have hz : specialize env p = 0 := by
          by_contra hn
          exact hp (Finset.mem_filter.mpr ⟨p.2, hn⟩)
        simpa only [hz, eval_zero, sign_zero] using hx p

noncomputable def qeFromQueries (h : HasRootQueries)
    (φ : LeanEval.ProgramVerification.RealClosedFieldQE.Formula) :
    LeanEval.ProgramVerification.RealClosedFieldQE.Formula :=
  qeFrom (eliminatesOne_of_signProjection (signProjection_of_rootQueries h)) φ

theorem isQF_qeFromQueries (h : HasRootQueries)
    (φ : LeanEval.ProgramVerification.RealClosedFieldQE.Formula) : (qeFromQueries h φ).IsQF :=
  isQF_qeFrom (eliminatesOne_of_signProjection (signProjection_of_rootQueries h)) φ

theorem holds_qeFromQueries (h : HasRootQueries)
    (φ : LeanEval.ProgramVerification.RealClosedFieldQE.Formula) (env : Env) :
    (qeFromQueries h φ).Holds env ↔ φ.Holds env :=
  holds_qeFrom (eliminatesOne_of_signProjection (signProjection_of_rootQueries h)) φ env

end Submission.Helpers

namespace Submission.LeanEval.ProgramVerification.RealClosedFieldQE

open PEqualNP.Outside.L_lib_2432_aux.LeanEval.ProgramVerification.RealClosedFieldQE

namespace Formula

def tru : Formula := .not .fals

def or (φ ψ : Formula) : Formula := .imp φ.not ψ

def and (φ ψ : Formula) : Formula := (φ.imp ψ.not).not

end Formula

noncomputable def qe (φ : Formula) : Formula :=
  Submission.Helpers.qeFromQueries Submission.Helpers.hasRootQueries φ

theorem isQF_qe (φ : Formula) : (qe φ).IsQF :=
  Submission.Helpers.isQF_qeFromQueries Submission.Helpers.hasRootQueries φ

theorem holds_qe (φ : Formula) (env : Nat → ℝ) :
    (qe φ).Holds env ↔ φ.Holds env :=
  Submission.Helpers.holds_qeFromQueries Submission.Helpers.hasRootQueries φ env

theorem holds_ex_sq (env : Nat → ℝ) :
    (Formula.ex (.eq (.mul (.var 0) (.var 0)) (.var 1))).Holds env ↔
      (Formula.not (.lt (.var 0) (.const 0))).Holds env := by
  simp only [Formula.ex, Formula.not, Formula.Holds, Term.eval, cons, Int.cast_zero]
  constructor
  · intro h hneg
    apply h
    intro x hx
    have hnonneg : 0 ≤ env 0 := by
      rw [← hx]
      exact mul_self_nonneg x
    exact (not_lt_of_ge hnonneg) hneg
  · intro h hall
    exact hall (Real.sqrt (env 0)) (Real.mul_self_sqrt (le_of_not_gt h))

end Submission.LeanEval.ProgramVerification.RealClosedFieldQE



-- L-lib-2416, 0xbaylo, upstream PR #66158.

namespace K29D2432.D2416

private def ideal (n : ℕ) (I : Finset (Fin n × Fin n)) : Prop :=
  ∀ x y : Fin n × Fin n, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I

private def path (n h : ℕ) (P : List Bool → Fin n × Fin n) (I : Finset (Fin n × Fin n))
    (y : Fin h → Bool) : Prop :=
  ∀ i : Fin h, (y i = true ↔ P ((List.ofFn y).take i.val) ∈ I)

private def works (n h k : ℕ) : Prop :=
  ∃ P : List Bool → Fin n × Fin n, ∀ I, ideal n I → ∀ y : Fin h → Bool, path n h P I y →
    ∀ D : Finset (Fin n × Fin n),
      (∀ x, x ∈ D → ∃ J, ideal n J ∧ path n h P J y ∧ ¬ (x ∈ I ↔ x ∈ J)) → D.card ≤ k

private theorem dec_c {p : Prop} {d : Decidable p} (b : Bool) :
    b = @decide p d ↔ (b = true ↔ p) := by
  cases b <;> simp

private theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α}
    {a : α} : a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

private theorem exists_finset {α : Type} [Fintype α] (p : α → Prop) :
    ∃ S : Finset α, ∀ z, z ∈ S ↔ p z := by
  classical
  exact ⟨Finset.univ.filter p, fun z => by simp⟩

private def pb {a b : ℕ} (φ : Fin a → Fin b) (I : Finset (Fin b × Fin b)) :
    Finset (Fin a × Fin a) :=
  Finset.univ.filter (fun x => (φ x.1, φ x.2) ∈ I)

private theorem mem_pb {a b : ℕ} (φ : Fin a → Fin b) (I : Finset (Fin b × Fin b))
    (x : Fin a × Fin a) : x ∈ pb φ I ↔ (φ x.1, φ x.2) ∈ I := by
  simp [pb]

private theorem ideal_pb {a b : ℕ} (φ : Fin a → Fin b) (hφ : ∀ u v, u ≤ v → φ u ≤ φ v)
    (I : Finset (Fin b × Fin b)) (hI : ideal b I) : ideal a (pb φ I) := by
  intro x y h1 h2 hy
  rw [mem_pb] at hy ⊢
  exact hI _ _ (hφ _ _ h1) (hφ _ _ h2) hy

private theorem path_pb {a b h : ℕ} (φ : Fin a → Fin b) (P : List Bool → Fin a × Fin a)
    (I : Finset (Fin b × Fin b)) (y : Fin h → Bool) :
    path a h P (pb φ I) y ↔ path b h (fun l => (φ (P l).1, φ (P l).2)) I y := by
  unfold path
  simp only [mem_pb]

private theorem works_mono {n h k k' : ℕ} (hk : k ≤ k') (hw : works n h k) : works n h k' := by
  obtain ⟨P, hP⟩ := hw
  exact ⟨P, fun I hI y hy D hD => le_trans (hP I hI y hy D hD) hk⟩

private theorem works_top {n : ℕ} (h : ℕ) (hn : 0 < n) : works n h (n * n) := by
  refine ⟨fun _ => (⟨0, hn⟩, ⟨0, hn⟩), fun I _ y _ D _ => ?_⟩
  have := Finset.card_le_univ D
  simpa [Fintype.card_prod, Fintype.card_fin] using this

private theorem lower {n m h k : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hw : works m h k) :
    works n h (k / (m / n) ^ 2) := by
  obtain ⟨P, hP⟩ := hw
  obtain ⟨q, hq⟩ : ∃ q, q = m / n := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 < q := by rw [hq]; exact Nat.div_pos hnm hn
  have hqm : q * n ≤ m := by rw [hq]; exact Nat.div_mul_le_self m n
  obtain ⟨c, hcv⟩ : ∃ c : Fin m → Fin n, ∀ a, (c a).val = min (a.val / q) (n - 1) :=
    ⟨fun a => ⟨min (a.val / q) (n - 1), by omega⟩, fun a => rfl⟩
  have hc : ∀ u v : Fin m, u ≤ v → c u ≤ c v := by
    intro u v huv
    have : u.val / q ≤ v.val / q := Nat.div_le_div_right huv
    rw [Fin.le_def, hcv, hcv]
    omega
  have hlt : ∀ (z : Fin n) (i : Fin q), q * z.val + i.val < m := by
    intro z i
    have h1 : q * (z.val + 1) ≤ q * n := Nat.mul_le_mul_left q (by have := z.isLt; omega)
    have h2 : q * (z.val + 1) = q * z.val + q := by ring
    have h3 : q * n = n * q := Nat.mul_comm q n
    have := i.isLt
    omega
  obtain ⟨e, hev⟩ : ∃ e : Fin n → Fin q → Fin m, ∀ z i, (e z i).val = q * z.val + i.val :=
    ⟨fun z i => ⟨q * z.val + i.val, hlt z i⟩, fun z i => rfl⟩
  have hce : ∀ z i, c (e z i) = z := by
    intro z i
    apply Fin.ext
    rw [hcv, hev, Nat.mul_add_div hq0, Nat.div_eq_of_lt i.isLt]
    have := z.isLt
    omega
  have he_inj : ∀ z i z' i', e z i = e z' i' → z = z' ∧ i = i' := by
    intro z i z' i' hh
    have hz : z = z' := by
      have := congrArg c hh
      rwa [hce, hce] at this
    subst hz
    refine ⟨rfl, ?_⟩
    have := congrArg Fin.val hh
    rw [hev, hev] at this
    apply Fin.ext
    omega
  refine ⟨fun l => (c (P l).1, c (P l).2), ?_⟩
  intro I hI y hy D hD
  have hqq : 0 < q ^ 2 := by positivity
  rw [Nat.le_div_iff_mul_le hqq]
  have hy' := (path_pb c P I y).2 hy
  have hinj : Function.Injective
      (fun p : (Fin n × Fin n) × (Fin q × Fin q) => (e p.1.1 p.2.1, e p.1.2 p.2.2)) := by
    rintro ⟨⟨z1, z2⟩, ⟨i1, i2⟩⟩ ⟨⟨z1', z2'⟩, ⟨i1', i2'⟩⟩ hpp
    simp only [Prod.mk.injEq] at hpp
    obtain ⟨r1, r2⟩ := he_inj _ _ _ _ hpp.1
    obtain ⟨r3, r4⟩ := he_inj _ _ _ _ hpp.2
    subst r1 r2 r3 r4
    rfl
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin m × Fin m), E =
      (D ×ˢ (Finset.univ : Finset (Fin q × Fin q))).image
        (fun p : (Fin n × Fin n) × (Fin q × Fin q) => (e p.1.1 p.2.1, e p.1.2 p.2.2)) :=
    ⟨_, rfl⟩
  have hEc : E.card = D.card * q ^ 2 := by
    rw [hE, Finset.card_image_of_injective _ hinj, Finset.card_product]
    simp [Fintype.card_prod, pow_two]
  rw [← hEc]
  apply hP (pb c I) (ideal_pb c hc I hI) y hy' E
  intro x hx
  rw [hE] at hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  have hpD := (Finset.mem_product.1 hp).1
  obtain ⟨J, hJ, hJy, hne⟩ := hD _ hpD
  refine ⟨pb c J, ideal_pb c hc J hJ, (path_pb c P J y).2 hJy, ?_⟩
  rw [mem_pb, mem_pb]
  simp only [hce]
  exact hne

private theorem upper {n m h k : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hw : works n h k) :
    works m h (((m + n - 1) / n) ^ 2 * (k + (2 * n - 1))) := by
  obtain ⟨P, hP⟩ := hw
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (m + n - 1) / n := ⟨_, rfl⟩
  rw [← hQ]
  have hmQ : m ≤ n * Q := by
    have h1 := Nat.div_add_mod (m + n - 1) n
    have h2 := Nat.mod_lt (m + n - 1) hn
    rw [← hQ] at h1
    omega
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0, Nat.mul_zero] at hmQ
      omega
    · exact h0
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin m, ∀ i, (g i).val = min (i.val * Q) (m - 1) :=
    ⟨fun i => ⟨min (i.val * Q) (m - 1), by omega⟩, fun i => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin n, ∀ a, (c a).val = a.val / Q :=
    ⟨fun a => ⟨a.val / Q, by rw [Nat.div_lt_iff_lt_mul hQ0]; have := a.isLt; omega⟩,
      fun a => rfl⟩
  have hgm : ∀ u v : Fin n, u ≤ v → g u ≤ g v := by
    intro u v huv
    rw [Fin.le_def, hg, hg]
    have : u.val * Q ≤ v.val * Q := Nat.mul_le_mul_right Q huv
    omega
  have hg1 : ∀ a : Fin m, g (c a) ≤ a := by
    intro a
    rw [Fin.le_def, hg, hc]
    have := Nat.div_mul_le_self a.val Q
    omega
  have hg2 : ∀ (a : Fin m) (w : Fin n), w.val = (c a).val + 1 → a ≤ g w := by
    intro a w hw
    rw [Fin.le_def, hg, hw, hc]
    have h1 := Nat.div_add_mod a.val Q
    have h2 := Nat.mod_lt a.val hQ0
    have h3 : (a.val / Q + 1) * Q = Q * (a.val / Q) + Q := by ring
    have := a.isLt
    omega
  refine ⟨fun l => (g (P l).1, g (P l).2), ?_⟩
  intro I hI y hy D hD
  have hK : ideal n (pb g I) := ideal_pb g hgm I hI
  have hKy : path n h P (pb g I) y := (path_pb g P I y).2 hy
  obtain ⟨Mn, hMn⟩ : ∃ Mn : Finset (Fin n × Fin n), ∀ z, z ∈ Mn ↔
      ∀ J, ideal n J → path n h P J y → z ∈ J :=
    exists_finset _
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n × Fin n), ∀ z, z ∈ B ↔
      (z ∈ Mn ∧ ∀ w : Fin n × Fin n, w.1.val = z.1.val + 1 → w.2.val = z.2.val + 1 →
        w ∉ Mn) :=
    exists_finset _
  obtain ⟨D', hD'⟩ : ∃ D' : Finset (Fin n × Fin n), ∀ z, z ∈ D' ↔
      ∃ J, ideal n J ∧ path n h P J y ∧ ¬ (z ∈ pb g I ↔ z ∈ J) :=
    exists_finset _
  have hD'card : D'.card ≤ k := hP _ hK y hKy D' (fun x hx => (hD' x).1 hx)
  have hMn_down : ∀ z z' : Fin n × Fin n, z.1 ≤ z'.1 → z.2 ≤ z'.2 → z' ∈ Mn → z ∈ Mn := by
    intro z z' h1 h2 hz'
    rw [hMn] at hz' ⊢
    intro J hJ hJy
    exact hJ _ _ h1 h2 (hz' J hJ hJy)
  have hBcard : B.card ≤ 2 * n - 1 := by
    have key : ∀ z z' : Fin n × Fin n, z ∈ B → z' ∈ Mn → z.1.val < z'.1.val →
        z.1.val + z'.2.val = z'.1.val + z.2.val → False := by
      intro z z' hz hz' hlt heq
      have hz2 := ((hB z).1 hz).2
      have hw1 : z.1.val + 1 < n := by have := z'.1.isLt; omega
      have hw2 : z.2.val + 1 < n := by have := z'.2.isLt; omega
      refine hz2 (⟨z.1.val + 1, hw1⟩, ⟨z.2.val + 1, hw2⟩) rfl rfl
        (hMn_down _ z' ?_ ?_ hz')
      · rw [Fin.le_def]
        show z.1.val + 1 ≤ z'.1.val
        omega
      · rw [Fin.le_def]
        show z.2.val + 1 ≤ z'.2.val
        omega
    have h1 : B.card ≤ (Finset.range (2 * n - 1)).card := by
      apply Finset.card_le_card_of_injOn
        (fun z : Fin n × Fin n => z.1.val + (n - 1) - z.2.val)
      · intro z _
        simp only [Finset.coe_range, Set.mem_Iio]
        have := z.1.isLt
        have := z.2.isLt
        omega
      · intro z hz z' hz' heq
        have heq' : z.1.val + (n - 1) - z.2.val = z'.1.val + (n - 1) - z'.2.val := heq
        have a1 := z.1.isLt
        have a2 := z.2.isLt
        have a3 := z'.1.isLt
        have a4 := z'.2.isLt
        rcases Nat.lt_trichotomy z.1.val z'.1.val with hl | he | hl
        · exact (key z z' hz ((hB z').1 hz').1 hl (by omega)).elim
        · apply Prod.ext <;> apply Fin.ext <;> omega
        · exact (key z' z hz' ((hB z).1 hz).1 hl (by omega)).elim
    simpa using h1
  have claim : ∀ x ∈ D, (c x.1, c x.2) ∈ D' ∪ B := by
    intro x hx
    obtain ⟨J, hJ, hJy, hne⟩ := hD x hx
    have hKJ : ideal n (pb g J) := ideal_pb g hgm J hJ
    have hKJy : path n h P (pb g J) y := (path_pb g P J y).2 hJy
    have fa : ∀ A : Finset (Fin m × Fin m), ideal m A → x ∈ A →
        (c x.1, c x.2) ∈ pb g A := by
      intro A hA hxA
      rw [mem_pb]
      exact hA _ x (hg1 x.1) (hg1 x.2) hxA
    have fb : ∀ A : Finset (Fin m × Fin m), ideal m A → x ∉ A →
        ∀ w : Fin n × Fin n, w.1.val = (c x.1).val + 1 → w.2.val = (c x.2).val + 1 →
          w ∉ pb g A := by
      intro A hA hxA w h1 h2 hw
      rw [mem_pb] at hw
      exact hxA (hA x _ (hg2 x.1 w.1 h1) (hg2 x.2 w.2 h2) hw)
    have fin : ∀ A A' : Finset (Fin n × Fin n), ideal n A → path n h P A y →
        ideal n A' → path n h P A' y → (c x.1, c x.2) ∈ A →
        (∀ w : Fin n × Fin n, w.1.val = (c x.1).val + 1 → w.2.val = (c x.2).val + 1 →
          w ∉ A') → (c x.1, c x.2) ∈ D' ∪ B := by
      intro A A' hA hAy hA' hA'y hzA hwA'
      rw [Finset.mem_union]
      by_cases hzM : (c x.1, c x.2) ∈ Mn
      · right
        rw [hB]
        exact ⟨hzM, fun w h1 h2 hw => hwA' w h1 h2 ((hMn w).1 hw A' hA' hA'y)⟩
      · left
        rw [hMn] at hzM
        simp only [not_forall] at hzM
        obtain ⟨J2, hJ2, hJ2y, hz2⟩ := hzM
        rw [hD']
        by_cases hzK : (c x.1, c x.2) ∈ pb g I
        · exact ⟨J2, hJ2, hJ2y, fun hiff => hz2 (hiff.1 hzK)⟩
        · exact ⟨A, hA, hAy, fun hiff => hzK (hiff.2 hzA)⟩
    by_cases hxI : x ∈ I
    · have hxJ : x ∉ J := fun hxJ => hne ⟨fun _ => hxJ, fun _ => hxI⟩
      exact fin _ _ hK hKy hKJ hKJy (fa I hI hxI) (fb J hJ hxJ)
    · have hxJ : x ∈ J := by
        by_contra hxJ
        exact hne ⟨fun h => (hxI h).elim, fun h => (hxJ h).elim⟩
      exact fin _ _ hKJ hKJy hK hKy (fa J hJ hxJ) (fb I hI hxI)
  have hcount : D.card ≤ (D' ∪ B).card * (Q * Q) := by
    have h1 : D.card ≤ ((D' ∪ B) ×ˢ (Finset.univ : Finset (Fin Q × Fin Q))).card := by
      apply Finset.card_le_card_of_injOn (fun x : Fin m × Fin m =>
        ((c x.1, c x.2), ((⟨x.1.val % Q, Nat.mod_lt _ hQ0⟩ : Fin Q),
          (⟨x.2.val % Q, Nat.mod_lt _ hQ0⟩ : Fin Q))))
      · intro x hx
        exact Finset.mem_product.2 ⟨claim x hx, Finset.mem_univ _⟩
      · intro x _ x' _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := heq
        have e1' := congrArg Fin.val e1
        rw [hc, hc] at e1'
        have e2' := congrArg Fin.val e2
        rw [hc, hc] at e2'
        have d1 := Nat.div_add_mod x.1.val Q
        have d1' := Nat.div_add_mod x'.1.val Q
        have d2 := Nat.div_add_mod x.2.val Q
        have d2' := Nat.div_add_mod x'.2.val Q
        rw [e1', e3] at d1
        rw [e2', e4] at d2
        apply Prod.ext <;> apply Fin.ext
        · exact d1.symm.trans d1'
        · exact d2.symm.trans d2'
    rw [Finset.card_product] at h1
    simpa [Fintype.card_prod] using h1
  calc D.card ≤ (D' ∪ B).card * (Q * Q) := hcount
    _ ≤ (k + (2 * n - 1)) * (Q * Q) := Nat.mul_le_mul_right _
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hD'card hBcard))
    _ = Q ^ 2 * (k + (2 * n - 1)) := by ring

private theorem main : ∃ F : ℕ → ℕ → ℕ, (∀ n h k : ℕ, 0 < n → (works n h k ↔ F n h ≤ k)) ∧
    (∀ n m h : ℕ, 0 < n → n ≤ m →
      (m/n)^2 * F n h ≤ F m h ∧
      F m h ≤ ((m+n-1)/n)^2 * (F n h + (2*n-1))) ∧
    ∀ h : ℕ, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ n : ℕ, 0 < n →
        (F n h : ℝ) ≤ a*(n : ℝ)^2 ∧
        a*(n : ℝ)^2 ≤ (F n h : ℝ) + (2*n-1 : ℕ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℕ, ∀ n h k : ℕ, 0 < n → (works n h k ↔ F n h ≤ k) := by
    refine ⟨fun n h => sInf {k | works n h k}, ?_⟩
    intro n h k hn
    constructor
    · intro hw
      exact Nat.sInf_le hw
    · intro hle
      have : works n h (sInf {k | works n h k}) :=
        Nat.sInf_mem (s := {k | works n h k}) ⟨n * n, works_top h hn⟩
      exact works_mono hle this
  have hFF : ∀ n h, 0 < n → works n h (F n h) := fun n h hn => (hF n h _ hn).2 le_rfl
  have h2 : ∀ n m h : ℕ, 0 < n → n ≤ m →
      (m/n)^2 * F n h ≤ F m h ∧ F m h ≤ ((m+n-1)/n)^2 * (F n h + (2*n-1)) := by
    intro n m h hn hnm
    have hm : 0 < m := lt_of_lt_of_le hn hnm
    constructor
    · have h3 := (hF n h _ hn).1 (lower hn hnm (hFF m h hm))
      have hpos : 0 < (m / n) ^ 2 := by
        have := Nat.div_pos hnm hn
        positivity
      rw [Nat.le_div_iff_mul_le hpos] at h3
      rw [Nat.mul_comm]
      exact h3
    · exact (hF m h _ hm).1 (upper hn hnm (hFF n h hn))
  refine ⟨F, hF, h2, ?_⟩
  intro h
  have hle : ∀ n, 0 < n → F n h ≤ n * n := fun n hn => (hF n h _ hn).1 (works_top h hn)
  have key : ∀ m n : ℕ, 0 < m → 0 < n → F m h * n ^ 2 ≤ m ^ 2 * (F n h + (2 * n - 1)) := by
    intro m n hm hn
    have a1 := (h2 m (m * n) h hm (Nat.le_mul_of_pos_right m hn)).1
    have a2 := (h2 n (m * n) h hn (Nat.le_mul_of_pos_left n hm)).2
    rw [Nat.mul_div_cancel_left n hm] at a1
    have e : (m * n + n - 1) / n = m := by
      have e1 : m * n + n - 1 = n * m + (n - 1) := by
        rw [Nat.mul_comm m n]
        omega
      rw [e1, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega)]
      rfl
    rw [e] at a2
    calc F m h * n ^ 2 = n ^ 2 * F m h := Nat.mul_comm _ _
      _ ≤ F (m * n) h := a1
      _ ≤ _ := a2
  have hone : ∀ i : ℕ, (F (i + 1) h : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    intro i
    have hp : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    rw [div_le_one hp]
    have h3 := hle (i + 1) (Nat.succ_pos i)
    have h4 : ((F (i + 1) h : ℕ) : ℝ) ≤ (((i + 1) * (i + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    rw [pow_two]
    rw [Nat.cast_mul] at h4
    exact h4
  have bdd : BddAbove (Set.range (fun i : ℕ => (F (i + 1) h : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hone i
  refine ⟨⨆ i : ℕ, (F (i + 1) h : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2, ?_, ?_, ?_⟩
  · exact le_ciSup_of_le bdd 0 (by positivity)
  · exact ciSup_le hone
  · intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    constructor
    · rw [← div_le_iff₀ hp]
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
      exact le_ciSup bdd i
    · obtain ⟨t, ht⟩ : ∃ t, t = 2 * n - 1 := ⟨_, rfl⟩
      rw [← ht]
      rw [← le_div_iff₀ hp]
      apply ciSup_le
      intro i
      have hp2 : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      rw [div_le_div_iff₀ hp2 hp]
      have h3 := key (i + 1) n (Nat.succ_pos i) hn
      rw [← ht] at h3
      have h4 : ((F (i + 1) h * n ^ 2 : ℕ) : ℝ) ≤ (((i + 1) ^ 2 * (F n h + t) : ℕ) : ℝ) := by
        exact_mod_cast h3
      push_cast at h4 ⊢
      linarith

end K29D2432.D2416

theorem K29D2432.D2416 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
∃ F : Nat → Nat → Nat, (∀ n h k : Nat, 0 < n → (works n h k ↔ F n h ≤ k)) ∧
  (∀ n m h : Nat, 0 < n → n ≤ m →
    (m/n)^2 * F n h ≤ F m h ∧
    F m h ≤ ((m+n-1)/n)^2 * (F n h + (2*n-1))) ∧
  ∀ h : Nat, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
    ∀ n : Nat, 0 < n →
      (F n h : ℝ) ≤ a*(n : ℝ)^2 ∧
      a*(n : ℝ)^2 ≤ (F n h : ℝ) + (2*n-1 : Nat)) := by
  intro works
  obtain ⟨F, h1, h2, h3⟩ := K29D2432.D2416.main
  refine ⟨F, fun n h k hn => Iff.trans ?_ (h1 n h k hn), h2, h3⟩
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, fun I hI y hy D hD => ?_⟩
    refine le_trans (Finset.card_le_card ?_)
      (hP I hI y (fun i => (K29D2432.D2416.dec_c _).2 (hy i)))
    intro x hx
    obtain ⟨J, hJ, hJy, hne⟩ := hD x hx
    rw [K29D2432.D2416.mem_filter_g]
    exact ⟨Finset.mem_univ _, J, hJ,
      fun i => (K29D2432.D2416.dec_c _).2 (hJy i), hne⟩
  · rintro ⟨P, hP⟩
    refine ⟨P, fun I hI y hy => ?_⟩
    apply hP I hI y (fun i => (K29D2432.D2416.dec_c _).1 (hy i))
    intro x hx
    rw [K29D2432.D2416.mem_filter_g] at hx
    obtain ⟨_, J, hJ, hJy, hne⟩ := hx
    exact ⟨J, hJ, fun i => (K29D2432.D2416.dec_c _).1 (hJy i), hne⟩

-- L-lib-2431, flixen5, upstream PR #66241.

namespace K29D2432.D2431_aux

private def allHist : Nat → Finset (List Bool)
  | 0 => ∅
  | h + 1 => insert [] ((allHist h).image (List.cons false) ∪ (allHist h).image (List.cons true))

private lemma mem_allHist (h : Nat) (l : List Bool) : l ∈ allHist h ↔ l.length < h := by
  induction h generalizing l with
  | zero => simp [allHist]
  | succ h ih =>
    simp only [allHist, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    cases l with
    | nil => simp
    | cons b t =>
      cases b <;> simp [ih]

private lemma card_allHist (h : Nat) : (allHist h).card = 2 ^ h - 1 := by
  induction h with
  | zero => simp [allHist]
  | succ h ih =>
    have hnot : ([] : List Bool) ∉ (allHist h).image (List.cons false) ∪ (allHist h).image (List.cons true) := by
      simp
    have hdisj : Disjoint ((allHist h).image (List.cons false)) ((allHist h).image (List.cons true)) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp h2
      cases heq
    have h1 : ((allHist h).image (List.cons false)).card = (allHist h).card :=
      Finset.card_image_of_injective _ (fun _ _ heq => (List.cons.inj heq).2)
    have h2 : ((allHist h).image (List.cons true)).card = (allHist h).card :=
      Finset.card_image_of_injective _ (fun _ _ heq => (List.cons.inj heq).2)
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    simp only [allHist]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, h1, h2, ih]
    rw [Nat.pow_succ]
    omega

private lemma ideal_path_exists_iff {n h : Nat} (P : List Bool → Fin n × Fin n) (y : Fin h → Bool) :
    (∃ I : Finset (Fin n × Fin n),
      (∀ x u : Fin n × Fin n, x.1 ≤ u.1 → x.2 ≤ u.2 → u ∈ I → x ∈ I) ∧
      (∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ I))) ↔
    (∀ i j : Fin h, y i = false → y j = true →
      ¬ ((P ((List.ofFn y).take i.val)).1 ≤ (P ((List.ofFn y).take j.val)).1 ∧
         (P ((List.ofFn y).take i.val)).2 ≤ (P ((List.ofFn y).take j.val)).2)) := by
  let q : Fin h → Fin n × Fin n := fun i => P ((List.ofFn y).take i.val)
  constructor
  · rintro ⟨I, hideal, hpath⟩ i j hfi htj ⟨h1, h2⟩
    have hqi : q i ∉ I := by
      have hi := hpath i; rw [hfi] at hi; exact of_decide_eq_false hi.symm
    have hqj : q j ∈ I := by
      have hj := hpath j; rw [htj] at hj; exact of_decide_eq_true hj.symm
    exact hqi (hideal (q i) (q j) h1 h2 hqj)
  · intro hcons
    let Imin : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun x : Fin n × Fin n => ∃ j : Fin h, y j = true ∧ x.1 ≤ (q j).1 ∧ x.2 ≤ (q j).2)
    refine ⟨Imin, ?_, ?_⟩
    · intro x u h1 h2 hu
      simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨j, htj, hu1, hu2⟩ := hu
      exact ⟨j, htj, le_trans h1 hu1, le_trans h2 hu2⟩
    · intro i
      cases hy : y i
      · symm; rw [decide_eq_false_iff_not]
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨j, htj, h1, h2⟩
        exact hcons i j hy htj ⟨h1, h2⟩
      · symm; rw [decide_eq_true_iff]
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hy, le_refl _, le_refl _⟩

private lemma varying_cells_eq {n h : Nat} (P : List Bool → Fin n × Fin n)
    (I : Finset (Fin n × Fin n))
    (hI : ∀ x u : Fin n × Fin n, x.1 ≤ u.1 → x.2 ≤ u.2 → u ∈ I → x ∈ I)
    (y : Fin h → Bool)
    (hpath : ∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ I))
    (d : DecidablePred (fun x : Fin n × Fin n =>
      ∃ J : Finset (Fin n × Fin n),
        (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
        (∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ J)) ∧
        ¬ (x ∈ I ↔ x ∈ J))) :
    let q : Fin h → Fin n × Fin n := fun i => P ((List.ofFn y).take i.val)
    @Finset.filter (Fin n × Fin n) (fun x : Fin n × Fin n =>
      ∃ J : Finset (Fin n × Fin n),
        (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
        (∀ i : Fin h, y i = decide (q i ∈ J)) ∧
        ¬ (x ∈ I ↔ x ∈ J)) d Finset.univ =
    Finset.univ.filter (fun x : Fin n × Fin n =>
      ∀ i : Fin h, (y i = true → ¬ (x.1 ≤ (q i).1 ∧ x.2 ≤ (q i).2)) ∧
                   (y i = false → ¬ ((q i).1 ≤ x.1 ∧ (q i).2 ≤ x.2))) := by
  intro q
  have hcons : ∀ i j : Fin h, y i = false → y j = true →
      ¬ ((q i).1 ≤ (q j).1 ∧ (q i).2 ≤ (q j).2) :=
    (ideal_path_exists_iff P y).mp ⟨I, hI, hpath⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ, hpJ, hdiff⟩ i
    constructor
    · rintro hti ⟨h1, h2⟩
      have hqiI : q i ∈ I := of_decide_eq_true (by rw [← hpath i, hti])
      have hqiJ : q i ∈ J := of_decide_eq_true (by rw [← hpJ i, hti])
      exact hdiff ⟨fun _ => hJ x (q i) h1 h2 hqiJ, fun _ => hI x (q i) h1 h2 hqiI⟩
    · rintro hfi ⟨h1, h2⟩
      have hqiI : q i ∉ I := of_decide_eq_false (by rw [← hpath i, hfi])
      have hqiJ : q i ∉ J := of_decide_eq_false (by rw [← hpJ i, hfi])
      exact hdiff ⟨fun hxI => (hqiI (hI (q i) x h1 h2 hxI)).elim,
        fun hxJ => (hqiJ (hJ (q i) x h1 h2 hxJ)).elim⟩
  · intro hv
    by_cases hxI : x ∈ I
    · let Imin : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun u : Fin n × Fin n => ∃ j : Fin h, y j = true ∧ u.1 ≤ (q j).1 ∧ u.2 ≤ (q j).2)
      refine ⟨Imin, ?_, ?_, ?_⟩
      · intro a b h1 h2 hb
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        obtain ⟨j, htj, hb1, hb2⟩ := hb
        exact ⟨j, htj, le_trans h1 hb1, le_trans h2 hb2⟩
      · intro i
        cases hy : y i
        · symm; rw [decide_eq_false_iff_not]
          simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨j, htj, h1, h2⟩; exact hcons i j hy htj ⟨h1, h2⟩
        · symm; rw [decide_eq_true_iff]
          simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, hy, le_refl _, le_refl _⟩
      · intro hiff
        have hxMin := hiff.mp hxI
        simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at hxMin
        obtain ⟨j, htj, h1, h2⟩ := hxMin
        exact (hv j).1 htj ⟨h1, h2⟩
    · let Imax : Finset (Fin n × Fin n) :=
        Finset.univ.filter (fun u : Fin n × Fin n => ∀ j : Fin h, y j = false → ¬ ((q j).1 ≤ u.1 ∧ (q j).2 ≤ u.2))
      refine ⟨Imax, ?_, ?_, ?_⟩
      · intro a b h1 h2 hb
        simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        intro j hfj ⟨ha1, ha2⟩
        exact hb j hfj ⟨le_trans ha1 h1, le_trans ha2 h2⟩
      · intro i
        cases hy : y i
        · symm; rw [decide_eq_false_iff_not]
          simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hall; exact hall i hy ⟨le_refl _, le_refl _⟩
        · symm; rw [decide_eq_true_iff]
          simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hfj ⟨h1, h2⟩; exact hcons j i hfj hy ⟨h1, h2⟩
      · intro hiff
        have hxMax : x ∈ Imax := by
          simp only [Imax, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun j hfj => (hv j).2 hfj
        exact hxI (hiff.mpr hxMax)

private lemma nat_sum_le_iff_real {m : Nat} (P : Fin m → Fin m → Prop) [∀ a b, Decidable (P a b)]
    (r c : Fin m → Nat) (q : Nat) :
    (∑ a : Fin m, ∑ b : Fin m, if P a b then (r a : ℝ) * (c b : ℝ) else 0) ≤ (q : ℝ) ↔
    (∑ a : Fin m, ∑ b : Fin m, if P a b then r a * c b else 0) ≤ q := by
  have heq : (∑ a : Fin m, ∑ b : Fin m, if P a b then (r a : ℝ) * (c b : ℝ) else 0) =
      ((∑ a : Fin m, ∑ b : Fin m, if P a b then r a * c b else 0 : Nat) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp
  rw [heq]
  exact Nat.cast_le

private def bandOf {n k : Nat} (f : Fin k ↪o Fin n) (x : Fin n) : Fin (2 * k + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin k => f j < x)).card +
   (Finset.univ.filter (fun j : Fin k => f j ≤ x)).card, by
    have h1 : (Finset.univ.filter (fun j : Fin k => f j < x)).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    have h2 : (Finset.univ.filter (fun j : Fin k => f j ≤ x)).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    omega⟩

private lemma band_from_emb {n k : Nat} (f : Fin k ↪o Fin n) :
    (∀ x : Fin n, ∀ j : Fin k, x ≤ f j ↔ (bandOf f x).val ≤ 2 * j.val + 1) ∧
    (∀ x : Fin n, ∀ j : Fin k, f j ≤ x ↔ 2 * j.val + 1 ≤ (bandOf f x).val) ∧
    (∀ j : Fin k, (bandOf f (f j)).val = 2 * j.val + 1) := by
  let bFun := bandOf f
  have hlt_le : ∀ x : Fin n, ∀ j : Fin k, x ≤ f j →
      (Finset.univ.filter (fun t : Fin k => f t < x)).card ≤ j.val ∧
      (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card ≤ j.val + 1 := by
    intro x j hxj
    constructor
    · have hsub : Finset.univ.filter (fun t : Fin k => f t < x) ⊆
          Finset.univ.filter (fun t : Fin k => t.val < j.val) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hlt : f t < f j := lt_of_lt_of_le ht hxj
        exact f.lt_iff_lt.mp hlt
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val)).card = j.val := by
        let g : Fin j.val → Fin k := fun t => ⟨t.val, lt_trans t.isLt j.isLt⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    · have hsub : Finset.univ.filter (fun t : Fin k => f t ≤ x) ⊆
          Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hle : f t ≤ f j := le_trans ht hxj
        have htlt : t ≤ j := f.le_iff_le.mp hle
        exact Nat.lt_succ_of_le htlt
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val + 1)).card = j.val + 1 := by
        let g : Fin (j.val + 1) → Fin k := fun t => ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  have hgt_ge : ∀ x : Fin n, ∀ j : Fin k, f j < x →
      j.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => f t < x)).card ∧
      j.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card := by
    intro x j hfj
    have hsub1 : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) ⊆
        Finset.univ.filter (fun t : Fin k => f t < x) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hle : t ≤ j := Nat.le_of_lt_succ ht
      exact lt_of_le_of_lt (f.le_iff_le.mpr hle) hfj
    have hsub2 : Finset.univ.filter (fun t : Fin k => f t < x) ⊆
        Finset.univ.filter (fun t : Fin k => f t ≤ x) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp ht).2⟩
    have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val + 1)).card = j.val + 1 := by
      let g : Fin (j.val + 1) → Fin k := fun t => ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
      have him : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) = Finset.univ.image g := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩; exact u.isLt
      rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
      simp
    have h1 := le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub1)
    exact ⟨h1, le_trans h1 (Finset.card_le_card hsub2)⟩
  have hge_ge : ∀ x : Fin n, ∀ j : Fin k, f j ≤ x →
      j.val ≤ (Finset.univ.filter (fun t : Fin k => f t < x)).card ∧
      j.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card := by
    intro x j hfj
    constructor
    · have hsub : Finset.univ.filter (fun t : Fin k => t.val < j.val) ⊆
          Finset.univ.filter (fun t : Fin k => f t < x) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact lt_of_lt_of_le (f.lt_iff_lt.mpr ht) hfj
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val)).card = j.val := by
        let g : Fin j.val → Fin k := fun t => ⟨t.val, lt_trans t.isLt j.isLt⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
    · have hsub : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) ⊆
          Finset.univ.filter (fun t : Fin k => f t ≤ x) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact le_trans (f.le_iff_le.mpr (Nat.le_of_lt_succ ht)) hfj
      have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val + 1)).card = j.val + 1 := by
        let g : Fin (j.val + 1) → Fin k := fun t => ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩
        have him : Finset.univ.filter (fun t : Fin k => t.val < j.val + 1) = Finset.univ.image g := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          constructor
          · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
        simp
      exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
  have hlt_lt : ∀ x : Fin n, ∀ j : Fin k, x < f j →
      (Finset.univ.filter (fun t : Fin k => f t < x)).card ≤ j.val ∧
      (Finset.univ.filter (fun t : Fin k => f t ≤ x)).card ≤ j.val := by
    intro x j hxj
    have hsub : Finset.univ.filter (fun t : Fin k => f t ≤ x) ⊆
        Finset.univ.filter (fun t : Fin k => t.val < j.val) := by
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact f.lt_iff_lt.mp (lt_of_le_of_lt ht hxj)
    have hsub0 : Finset.univ.filter (fun t : Fin k => f t < x) ⊆
        Finset.univ.filter (fun t : Fin k => f t ≤ x) := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp ht).2⟩
    have hcard : (Finset.univ.filter (fun t : Fin k => t.val < j.val)).card = j.val := by
      let g : Fin j.val → Fin k := fun t => ⟨t.val, lt_trans t.isLt j.isLt⟩
      have him : Finset.univ.filter (fun t : Fin k => t.val < j.val) = Finset.univ.image g := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hlt; exact ⟨⟨t.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩; exact u.isLt
      rw [him, Finset.card_image_of_injective _ (fun u1 u2 h => Fin.ext (by simpa [g] using congrArg Fin.val h))]
      simp
    have h2 := le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    exact ⟨le_trans (Finset.card_le_card hsub0) h2, h2⟩
  have hle_iff : ∀ x : Fin n, ∀ j : Fin k, x ≤ f j ↔ (bFun x).val ≤ 2 * j.val + 1 := by
    intro x j
    constructor
    · intro h; obtain ⟨h1, h2⟩ := hlt_le x j h; dsimp [bFun, bandOf]; omega
    · intro h; by_contra hgt; push Not at hgt
      obtain ⟨h1, h2⟩ := hgt_ge x j hgt; dsimp [bFun, bandOf] at h; omega
  have hge_iff : ∀ x : Fin n, ∀ j : Fin k, f j ≤ x ↔ 2 * j.val + 1 ≤ (bFun x).val := by
    intro x j
    constructor
    · intro h; obtain ⟨h1, h2⟩ := hge_ge x j h; dsimp [bFun, bandOf]; omega
    · intro h; by_contra hlt; push Not at hlt
      obtain ⟨h1, h2⟩ := hlt_lt x j hlt; dsimp [bFun, bandOf] at h; omega
  refine ⟨hle_iff, hge_iff, fun j => ?_⟩
  have h1 := (hle_iff (f j) j).mp (le_refl _)
  have h2 := (hge_iff (f j) j).mp (le_refl _)
  dsimp [bFun] at h1 h2
  omega

private lemma expand_from_good {n k : Nat} (v : Fin (2 * k + 1) → Nat)
    (hsum : (∑ i : Fin (2 * k + 1), v i) = n)
    (hodd : ∀ i : Fin (2 * k + 1), i.val % 2 = 1 → v i = 1) :
    ∃ (bFun : Fin n → Fin (2 * k + 1)) (pt : Fin k → Fin n),
      (∀ a : Fin (2 * k + 1), (Finset.univ.filter (fun x : Fin n => bFun x = a)).card = v a) ∧
      (∀ x : Fin n, ∀ j : Fin k, x ≤ pt j ↔ (bFun x).val ≤ 2 * j.val + 1) ∧
      (∀ x : Fin n, ∀ j : Fin k, pt j ≤ x ↔ 2 * j.val + 1 ≤ (bFun x).val) ∧
      (∀ j : Fin k, (bFun (pt j)).val = 2 * j.val + 1) := by
  let off : Fin (2 * k + 1) → Nat := fun a =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val), v i
  have hoff_step : ∀ a : Fin (2 * k + 1), ∀ b : Fin (2 * k + 1), a.val < b.val →
      off a + v a ≤ off b := by
    intro a b hab
    have hsub : insert a (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val)) ⊆
        Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < b.val) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hlt; exact hab; exact lt_trans hlt hab
    have hnot : a ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) := by simp
    have hle := Finset.sum_le_sum_of_subset hsub (f := v)
    rw [Finset.sum_insert hnot] at hle
    dsimp [off]; omega
  have hoff_le_n : ∀ a : Fin (2 * k + 1), off a + v a ≤ n := by
    intro a
    have hsub : insert a (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnot : a ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) := by simp
    have hle := Finset.sum_le_sum_of_subset hsub (f := v)
    rw [Finset.sum_insert hnot, hsum] at hle
    dsimp [off]; omega
  have hex_band : ∀ x : Fin n, ∃ a : Fin (2 * k + 1), off a ≤ x.val ∧ x.val < off a + v a := by
    intro x
    let S : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun a => x.val < off a + v a)
    have hS_ne : S.Nonempty := by
      refine ⟨Fin.last (2 * k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have htot : off (Fin.last (2 * k)) + v (Fin.last (2 * k)) = n := by
        have hnot : Fin.last (2 * k) ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < 2 * k) := by
          simp [Fin.last]
        have hall : insert (Fin.last (2 * k))
            (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < 2 * k)) = Finset.univ := by
          ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.last, Fin.ext_iff]
          have := i.isLt; omega
        dsimp [off]
        rw [add_comm, ← Finset.sum_insert hnot, hall, hsum]
      rw [htot]; exact x.isLt
    let a := S.min' hS_ne
    have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
    have ha_lt : x.val < off a + v a := (Finset.mem_filter.mp ha_mem).2
    have ha_ge : off a ≤ x.val := by
      by_cases ha0 : a.val = 0
      · have hemp : Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) = ∅ := by
          ext i; simp [ha0]
        dsimp [off]; rw [hemp, Finset.sum_empty]; omega
      · let prev : Fin (2 * k + 1) := ⟨a.val - 1, by have := a.isLt; omega⟩
        have hprev_lt : prev < a := by change a.val - 1 < a.val; omega
        have hprev_not : prev ∉ S := fun hm => not_le_of_gt hprev_lt (Finset.min'_le S prev hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hprev_not
        have heq : off a = off prev + v prev := by
          have hnot : prev ∉ Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < prev.val) := by simp
          have hset : Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < a.val) =
              insert prev (Finset.univ.filter (fun i : Fin (2 * k + 1) => i.val < prev.val)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, prev]; omega
          dsimp [off]; rw [hset, Finset.sum_insert hnot]; ring
        omega
    exact ⟨a, ha_ge, ha_lt⟩
  have hband_uniq : ∀ (x : Fin n) (a1 a2 : Fin (2 * k + 1)),
      off a1 ≤ x.val → x.val < off a1 + v a1 → off a2 ≤ x.val → x.val < off a2 + v a2 → a1 = a2 := by
    intro x a1 a2 h1l h1u h2l h2u
    rcases lt_trichotomy a1.val a2.val with hlt | heq | hgt
    · have := hoff_step a1 a2 hlt; omega
    · exact Fin.ext heq
    · have := hoff_step a2 a1 hgt; omega
  let bFun : Fin n → Fin (2 * k + 1) := fun x => Classical.choose (hex_band x)
  have hbFun_spec : ∀ x : Fin n, off (bFun x) ≤ x.val ∧ x.val < off (bFun x) + v (bFun x) :=
    fun x => Classical.choose_spec (hex_band x)
  have hbFun_eq_iff : ∀ (x : Fin n) (a : Fin (2 * k + 1)),
      bFun x = a ↔ off a ≤ x.val ∧ x.val < off a + v a := by
    intro x a
    constructor
    · rintro rfl; exact hbFun_spec x
    · rintro ⟨hl, hu⟩; exact hband_uniq x (bFun x) a (hbFun_spec x).1 (hbFun_spec x).2 hl hu
  let pt : Fin k → Fin n := fun j =>
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    ⟨off idx, by
      have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
      have hle := hoff_le_n idx
      omega⟩
  refine ⟨bFun, pt, ?_, ?_, ?_, ?_⟩
  · intro a
    let g : Fin (v a) → Fin n := fun t => ⟨off a + t.val, by have := t.isLt; have := hoff_le_n a; omega⟩
    have him : Finset.univ.filter (fun x : Fin n => bFun x = a) = Finset.univ.image g := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbFun_eq_iff, Finset.mem_image, g]
      constructor
      · rintro ⟨hl, hu⟩; exact ⟨⟨x.val - off a, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨t, rfl⟩; dsimp only; have := t.isLt; omega
    rw [him, Finset.card_image_of_injective _ (fun t1 t2 h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [g] at this; omega))]
    simp
  · intro x j
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
    have hsp := hbFun_spec x
    constructor
    · intro hle
      by_contra hgt
      have hlt : idx.val < (bFun x).val := by dsimp [idx]; omega
      have hst := hoff_step idx (bFun x) hlt
      have hxv : x.val ≤ off idx := hle
      omega
    · intro hle
      by_cases heq : (bFun x).val = idx.val
      · have : bFun x = idx := Fin.ext heq
        rw [this] at hsp
        change x.val ≤ off idx; omega
      · have hlt : (bFun x).val < idx.val := by dsimp [idx] at *; omega
        have hst := hoff_step (bFun x) idx hlt
        change x.val ≤ off idx; omega
  · intro x j
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
    have hsp := hbFun_spec x
    constructor
    · intro hge
      by_contra hlt
      have hlt' : (bFun x).val < idx.val := by dsimp [idx]; omega
      have hst := hoff_step (bFun x) idx hlt'
      have hxv : off idx ≤ x.val := hge
      omega
    · intro hge
      by_cases heq : (bFun x).val = idx.val
      · have : bFun x = idx := Fin.ext heq
        rw [this] at hsp
        change off idx ≤ x.val; omega
      · have hlt : idx.val < (bFun x).val := by dsimp [idx] at *; omega
        have hst := hoff_step idx (bFun x) hlt
        change off idx ≤ x.val; omega
  · intro j
    let idx : Fin (2 * k + 1) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    have hv1 : v idx = 1 := hodd idx (by dsimp [idx]; omega)
    have hptv : (pt j).val = off idx := rfl
    have hmem : bFun (pt j) = idx := (hbFun_eq_iff (pt j) idx).mpr (by rw [hptv, hv1]; omega)
    rw [hmem]

private lemma fiber_card_prod {n m : Nat} (bRow bCol : Fin n → Fin m)
    (r c : Fin m → Nat)
    (hr : ∀ a : Fin m, (Finset.univ.filter (fun x : Fin n => bRow x = a)).card = r a)
    (hc : ∀ b : Fin m, (Finset.univ.filter (fun y : Fin n => bCol y = b)).card = c b)
    (Q : Fin m → Fin m → Prop) [∀ a b, Decidable (Q a b)] :
    (Finset.univ.filter (fun p : Fin n × Fin n => Q (bRow p.1) (bCol p.2))).card =
    ∑ a : Fin m, ∑ b : Fin m, if Q a b then r a * c b else 0 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => Q (bRow p.1) (bCol p.2))
  have hpart : S.card = ∑ ab : Fin m × Fin m, (S.filter (fun p => (bRow p.1, bCol p.2) = ab)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hp => ⟨(bRow p.1, bCol p.2), hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    · intro ab1 _ ab2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
  rw [hpart, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hQ : Q a b
  · rw [if_pos hQ]
    have hprod : S.filter (fun p => (bRow p.1, bCol p.2) = (a, b)) =
        (Finset.univ.filter (fun x : Fin n => bRow x = a)) ×ˢ
        (Finset.univ.filter (fun y : Fin n => bCol y = b)) := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_product]
      constructor
      · rintro ⟨_, hx, hy⟩; exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩; refine ⟨?_, hx, hy⟩; rw [hx, hy]; exact hQ
    rw [hprod, Finset.card_product, hr a, hc b]
  · rw [if_neg hQ]
    have hemp : S.filter (fun p => (bRow p.1, bCol p.2) = (a, b)) = ∅ := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.notMem_empty, iff_false]
      rintro ⟨h1, hx, hy⟩; rw [hx, hy] at h1; exact hQ h1
    rw [hemp, Finset.card_empty]

lemma main_2431 (n h q : Nat) (hn : 0 < n) (hh : 0 < h) :
    let works := fun (n h k : Nat) =>
      let X := Fin n × Fin n
      let U := Finset X
      let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
      ∃ P : List Bool → X,
        let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
          let hist := (List.ofFn y).take i.val
          y i = decide (P hist ∈ I)
        ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
          (@Finset.filter X (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
            ¬ (x ∈ I ↔ x ∈ J)) (fun _ => Classical.propDecidable _) Finset.univ).card ≤ k
    let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
    let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
        (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
      ∀ y : Fin h → Bool,
        let pt := fun i : Fin h =>
          let u := P ((List.ofFn y).take i.val)
          (2*u.1.val+1, 2*u.2.val+1)
        (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
          (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
            if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
                  (y i = false → ¬ below (pt i) (a.val,b.val))
            then r a * c b else 0) ≤ price
    let k := min n (2^h-1)
    let good := fun (v : Fin (2*k+1) → Nat) =>
      (∑ i, v i) = n ∧ ∀ i, i.val % 2 = 1 → v i = 1
    works n h q ↔ ∃ (r c : Fin (2*k+1) → Nat) (P : List Bool → Fin k × Fin k),
      good r ∧ good c ∧ masks k h P (fun i => (r i : ℝ)) (fun i => (c i : ℝ)) (q : ℝ) := by
  intro works below masks k good
  have hpow : 1 ≤ 2 ^ h - 1 := by
    have : 2 ≤ 2 ^ h := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hk_le_n : k ≤ n := Nat.min_le_left _ _
  constructor
  · rintro ⟨P, hP⟩
    let R0 : Finset (Fin n) := (allHist h).image (fun l => (P l).1)
    let C0 : Finset (Fin n) := (allHist h).image (fun l => (P l).2)
    have hR0_le : R0.card ≤ k := by
      have h1 : R0.card ≤ n := by
        calc R0.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have h2 : R0.card ≤ 2 ^ h - 1 := by
        calc R0.card ≤ (allHist h).card := Finset.card_image_le
          _ = 2 ^ h - 1 := card_allHist h
      dsimp [k]; omega
    have hC0_le : C0.card ≤ k := by
      have h1 : C0.card ≤ n := by
        calc C0.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have h2 : C0.card ≤ 2 ^ h - 1 := by
        calc C0.card ≤ (allHist h).card := Finset.card_image_le
          _ = 2 ^ h - 1 := card_allHist h
      dsimp [k]; omega
    have hpadR : k - R0.card ≤ (Finset.univ \ R0).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ R0), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨PR, hPR_sub, hPR_card⟩ := Finset.exists_subset_card_eq hpadR
    have hdisjR : Disjoint R0 PR := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp (hPR_sub hx2)).2 hx1
    let R : Finset (Fin n) := R0 ∪ PR
    have hR_card : R.card = k := by rw [Finset.card_union_of_disjoint hdisjR, hPR_card]; omega
    have hpadC : k - C0.card ≤ (Finset.univ \ C0).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C0), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨PC, hPC_sub, hPC_card⟩ := Finset.exists_subset_card_eq hpadC
    have hdisjC : Disjoint C0 PC := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp (hPC_sub hx2)).2 hx1
    let C : Finset (Fin n) := C0 ∪ PC
    have hC_card : C.card = k := by rw [Finset.card_union_of_disjoint hdisjC, hPC_card]; omega
    let fR : Fin k ↪o Fin n := R.orderEmbOfFin hR_card
    let fC : Fin k ↪o Fin n := C.orderEmbOfFin hC_card
    let bRow : Fin n → Fin (2 * k + 1) := bandOf fR
    let bCol : Fin n → Fin (2 * k + 1) := bandOf fC
    obtain ⟨hbR_le, hbR_ge, hbR_eq⟩ := band_from_emb fR
    obtain ⟨hbC_le, hbC_ge, hbC_eq⟩ := band_from_emb fC
    let r : Fin (2 * k + 1) → Nat := fun a => (Finset.univ.filter (fun x : Fin n => bRow x = a)).card
    let c : Fin (2 * k + 1) → Nat := fun b => (Finset.univ.filter (fun y : Fin n => bCol y = b)).card
    have hgood_r : good r := by
      refine ⟨?_, ?_⟩
      · have hpart := Finset.card_eq_sum_card_fiberwise (f := bRow) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [r] using hpart.symm
      · intro a ha
        let j : Fin k := ⟨a.val / 2, by have := a.isLt; omega⟩
        have haj : a.val = 2 * j.val + 1 := by dsimp [j]; omega
        have hsing : Finset.univ.filter (fun x : Fin n => bRow x = a) = {fR j} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hxa
            dsimp [bRow] at hxa
            have h1 : x ≤ fR j := (hbR_le x j).mpr (by rw [hxa, haj])
            have h2 : fR j ≤ x := (hbR_ge x j).mpr (by rw [hxa, haj])
            exact le_antisymm h1 h2
          · rintro rfl; apply Fin.ext; dsimp [bRow]; rw [hbR_eq j, haj]
        dsimp [r]; rw [hsing, Finset.card_singleton]
    have hgood_c : good c := by
      refine ⟨?_, ?_⟩
      · have hpart := Finset.card_eq_sum_card_fiberwise (f := bCol) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simpa [c] using hpart.symm
      · intro a ha
        let j : Fin k := ⟨a.val / 2, by have := a.isLt; omega⟩
        have haj : a.val = 2 * j.val + 1 := by dsimp [j]; omega
        have hsing : Finset.univ.filter (fun y : Fin n => bCol y = a) = {fC j} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hya
            dsimp [bCol] at hya
            have h1 : y ≤ fC j := (hbC_le y j).mpr (by rw [hya, haj])
            have h2 : fC j ≤ y := (hbC_ge y j).mpr (by rw [hya, haj])
            exact le_antisymm h1 h2
          · rintro rfl; apply Fin.ext; dsimp [bCol]; rw [hbC_eq j, haj]
        dsimp [c]; rw [hsing, Finset.card_singleton]
    have hmemR : ∀ l : List Bool, l.length < h → ∃ j : Fin k, fR j = (P l).1 := by
      intro l hl
      have hm : (P l).1 ∈ R := Finset.mem_union_left PR (Finset.mem_image.mpr ⟨l, (mem_allHist h l).mpr hl, rfl⟩)
      have hrng : (P l).1 ∈ Set.range fR := by rw [Finset.range_orderEmbOfFin]; exact hm
      exact hrng
    have hmemC : ∀ l : List Bool, l.length < h → ∃ j : Fin k, fC j = (P l).2 := by
      intro l hl
      have hm : (P l).2 ∈ C := Finset.mem_union_left PC (Finset.mem_image.mpr ⟨l, (mem_allHist h l).mpr hl, rfl⟩)
      have hrng : (P l).2 ∈ Set.range fC := by rw [Finset.range_orderEmbOfFin]; exact hm
      exact hrng
    let P' : List Bool → Fin k × Fin k := fun l =>
      if hl : l.length < h then (Classical.choose (hmemR l hl), Classical.choose (hmemC l hl))
      else (⟨0, hk_pos⟩, ⟨0, hk_pos⟩)
    have hP'_eq : ∀ l : List Bool, l.length < h → fR (P' l).1 = (P l).1 ∧ fC (P' l).2 = (P l).2 := by
      intro l hl
      dsimp [P']; rw [dif_pos hl]
      exact ⟨Classical.choose_spec (hmemR l hl), Classical.choose_spec (hmemC l hl)⟩
    refine ⟨r, c, P', hgood_r, hgood_c, ?_⟩
    intro y pt hcons'
    have hlen : ∀ i : Fin h, ((List.ofFn y).take i.val).length < h := by
      intro i; simp [List.length_take]
    have hcons : ∀ i j : Fin h, y i = false → y j = true →
        ¬ ((P ((List.ofFn y).take i.val)).1 ≤ (P ((List.ofFn y).take j.val)).1 ∧
           (P ((List.ofFn y).take i.val)).2 ≤ (P ((List.ofFn y).take j.val)).2) := by
      intro i j hfi htj ⟨h1, h2⟩
      apply hcons' i j hfi htj
      obtain ⟨eR1, eC1⟩ := hP'_eq _ (hlen i)
      obtain ⟨eR2, eC2⟩ := hP'_eq _ (hlen j)
      rw [← eR1, ← eR2] at h1; rw [← eC1, ← eC2] at h2
      have h1' : (P' ((List.ofFn y).take i.val)).1 ≤ (P' ((List.ofFn y).take j.val)).1 := fR.le_iff_le.mp h1
      have h2' : (P' ((List.ofFn y).take i.val)).2 ≤ (P' ((List.ofFn y).take j.val)).2 := fC.le_iff_le.mp h2
      dsimp [below, pt]; constructor <;> omega
    obtain ⟨I, hI, hpath⟩ := (ideal_path_exists_iff P y).mpr hcons
    have hcard_le := hP I hI y hpath
    rw [varying_cells_eq P I hI y hpath (fun _ => Classical.propDecidable _)] at hcard_le
    rw [nat_sum_le_iff_real]
    let Q : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun a b =>
      ∀ i : Fin h, (y i = true → ¬ below (a.val, b.val) (pt i)) ∧
                   (y i = false → ¬ below (pt i) (a.val, b.val))
    have hfilt_eq : Finset.univ.filter (fun x : Fin n × Fin n => Q (bRow x.1) (bCol x.2)) =
        Finset.univ.filter (fun x : Fin n × Fin n =>
          ∀ i : Fin h, (y i = true → ¬ (x.1 ≤ (P ((List.ofFn y).take i.val)).1 ∧ x.2 ≤ (P ((List.ofFn y).take i.val)).2)) ∧
                       (y i = false → ¬ ((P ((List.ofFn y).take i.val)).1 ≤ x.1 ∧ (P ((List.ofFn y).take i.val)).2 ≤ x.2))) := by
      ext ⟨x1, x2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, below, pt]
      apply forall_congr'; intro i
      obtain ⟨eR, eC⟩ := hP'_eq _ (hlen i)
      rw [← eR, ← eC, hbR_le, hbC_le, hbR_ge, hbC_ge]
    have hfib := fiber_card_prod bRow bCol r c (fun _ => rfl) (fun _ => rfl) Q
    rw [hfilt_eq] at hfib
    rw [← hfib]
    exact hcard_le
  · rintro ⟨r, c, P', hgr, hgc, hmasks⟩
    obtain ⟨bRow, ptR, hr_fib, hbR_le, hbR_ge, hbR_eq⟩ := expand_from_good r hgr.1 hgr.2
    obtain ⟨bCol, ptC, hc_fib, hbC_le, hbC_ge, hbC_eq⟩ := expand_from_good c hgc.1 hgc.2
    let P : List Bool → Fin n × Fin n := fun l => (ptR (P' l).1, ptC (P' l).2)
    refine ⟨P, fun I hI y hpath => ?_⟩
    have hcons : ∀ i j : Fin h, y i = false → y j = true →
        ¬ ((P ((List.ofFn y).take i.val)).1 ≤ (P ((List.ofFn y).take j.val)).1 ∧
           (P ((List.ofFn y).take i.val)).2 ≤ (P ((List.ofFn y).take j.val)).2) :=
      (ideal_path_exists_iff P y).mp ⟨I, hI, hpath⟩
    have hcons' : ∀ i j : Fin h, y i = false → y j = true →
        ¬ below (2 * (P' ((List.ofFn y).take i.val)).1.val + 1, 2 * (P' ((List.ofFn y).take i.val)).2.val + 1)
                (2 * (P' ((List.ofFn y).take j.val)).1.val + 1, 2 * (P' ((List.ofFn y).take j.val)).2.val + 1) := by
      intro i j hfi htj ⟨h1, h2⟩
      apply hcons i j hfi htj
      dsimp [P]
      constructor
      · rw [hbR_le, hbR_eq]; exact h1
      · rw [hbC_le, hbC_eq]; exact h2
    have hmask_y := hmasks y hcons'
    rw [nat_sum_le_iff_real] at hmask_y
    let Q : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun a b =>
      ∀ i : Fin h,
        (y i = true → ¬ below (a.val, b.val) (2 * (P' ((List.ofFn y).take i.val)).1.val + 1,
                                              2 * (P' ((List.ofFn y).take i.val)).2.val + 1)) ∧
        (y i = false → ¬ below (2 * (P' ((List.ofFn y).take i.val)).1.val + 1,
                                2 * (P' ((List.ofFn y).take i.val)).2.val + 1) (a.val, b.val))
    have hfilt_eq : Finset.univ.filter (fun x : Fin n × Fin n => Q (bRow x.1) (bCol x.2)) =
        Finset.univ.filter (fun x : Fin n × Fin n =>
          ∀ i : Fin h, (y i = true → ¬ (x.1 ≤ (P ((List.ofFn y).take i.val)).1 ∧ x.2 ≤ (P ((List.ofFn y).take i.val)).2)) ∧
                       (y i = false → ¬ ((P ((List.ofFn y).take i.val)).1 ≤ x.1 ∧ (P ((List.ofFn y).take i.val)).2 ≤ x.2))) := by
      ext ⟨x1, x2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, below, P]
      apply forall_congr'; intro i
      rw [hbR_le, hbC_le, hbR_ge, hbC_ge]
    have hfib := fiber_card_prod bRow bCol r c hr_fib hc_fib Q
    rw [varying_cells_eq P I hI y hpath (fun _ => Classical.propDecidable _), ← hfilt_eq, hfib]
    exact hmask_y

lemma main_2431_classical : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
    (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
  ∀ y : Fin h → Bool,
    let pt := fun i : Fin h =>
      let u := P ((List.ofFn y).take i.val)
      (2*u.1.val+1, 2*u.2.val+1)
    (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
      (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
        if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
              (y i = false → ¬ below (pt i) (a.val,b.val))
        then r a * c b else 0) ≤ price
∀ n h q : Nat, 0 < n → 0 < h →
  let k := min n (2^h-1)
  let good := fun (v : Fin (2*k+1) → Nat) =>
    (∑ i, v i) = n ∧ ∀ i, i.val % 2 = 1 → v i = 1
  works n h q ↔ ∃ (r c : Fin (2*k+1) → Nat) (P : List Bool → Fin k × Fin k),
    good r ∧ good c ∧ masks k h P (fun i => (r i : ℝ)) (fun i => (c i : ℝ)) (q : ℝ)) := by
  have hdec : ∀ {P : Prop} (d1 d2 : Decidable P), @decide P d1 = @decide P d2 :=
    fun d1 d2 => congrArg (fun d => @decide _ d) (Subsingleton.elim d1 d2)
  have hite : ∀ {α : Type} {P : Prop} (d1 d2 : Decidable P) (x y : α),
      @ite α P d1 x y = @ite α P d2 x y :=
    fun d1 d2 _ _ => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim d1 d2)
  have hfilt : ∀ {α : Type} {P : α → Prop} (d1 d2 : DecidablePred P) (s : Finset α),
      @Finset.filter α P d1 s = @Finset.filter α P d2 s :=
    fun d1 d2 s => by ext a; simp
  have h1 : ∀ (n : Nat) (x : Fin n × Fin n) (I : Finset (Fin n × Fin n)),
      @decide (x ∈ I) (Classical.propDecidable _) = decide (x ∈ I) := fun _ _ _ => hdec _ _
  have h3 : ∀ (P : Prop) [Decidable P] (x y : ℝ),
      @ite ℝ P (Classical.propDecidable _) x y = if P then x else y := fun _ _ _ _ => hite _ _ _ _
  intro works below masks n h q hn hh
  have hm := main_2431 n h q hn hh
  dsimp only [works, below, masks] at hm ⊢
  have hfilter_eq : ∀ (P : List Bool → Fin n × Fin n) (I : Finset (Fin n × Fin n)) (y : Fin h → Bool),
      (@Finset.filter (Fin n × Fin n)
        (fun x => ∃ J : Finset (Fin n × Fin n),
          (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
          (∀ i : Fin h, y i = @decide (P ((List.ofFn y).take i.val) ∈ J) (Classical.propDecidable _)) ∧
          ¬ (x ∈ I ↔ x ∈ J)) (fun _ => Classical.propDecidable _) Finset.univ).card =
      (@Finset.filter (Fin n × Fin n)
        (fun x => ∃ J : Finset (Fin n × Fin n),
          (∀ a b : Fin n × Fin n, a.1 ≤ b.1 → a.2 ≤ b.2 → b ∈ J → a ∈ J) ∧
          (∀ i : Fin h, y i = decide (P ((List.ofFn y).take i.val) ∈ J)) ∧
          ¬ (x ∈ I ↔ x ∈ J)) (fun _ => Classical.propDecidable _) Finset.univ).card := by
    intro P I y; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]
  simp only [hfilter_eq, h1, h3]
  exact hm

end K29D2432.D2431_aux

theorem K29D2432.D2431 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
    (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
  ∀ y : Fin h → Bool,
    let pt := fun i : Fin h =>
      let u := P ((List.ofFn y).take i.val)
      (2*u.1.val+1, 2*u.2.val+1)
    (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
      (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
        if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
              (y i = false → ¬ below (pt i) (a.val,b.val))
        then r a * c b else 0) ≤ price
∀ n h q : Nat, 0 < n → 0 < h →
  let k := min n (2^h-1)
  let good := fun (v : Fin (2*k+1) → Nat) =>
    (∑ i, v i) = n ∧ ∀ i, i.val % 2 = 1 → v i = 1
  works n h q ↔ ∃ (r c : Fin (2*k+1) → Nat) (P : List Bool → Fin k × Fin k),
    good r ∧ good c ∧ masks k h P (fun i => (r i : ℝ)) (fun i => (c i : ℝ)) (q : ℝ)) :=
  K29D2432.D2431_aux.main_2431_classical

namespace K29D2432

open scoped Classical

abbrev Ax (k : Nat) := Fin (2*k+1)
abbrev Word (h : Nat) := Fin h → Bool
abbrev Policy (k : Nat) := List Bool → Fin k × Fin k
abbrev Table (k h : Nat) := Word h → Fin h → Fin k × Fin k
abbrev Vec (k : Nat) := Ax k → ℝ
abbrev Pair (k : Nat) := Vec k × Vec k

def shape {k h : Nat} (P : Policy k) : Table k h :=
  fun y i => P ((List.ofFn y).take i.val)

def mass {k : Nat} (v : Vec k) : Prop :=
  (∑ i, v i) = 1 ∧ ∀ i, 0 ≤ v i ∧ (i.val % 2 = 1 → v i = 0)

def below (u v : Nat × Nat) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

private def site {k h : Nat} (t : Table k h) (y : Word h) (i : Fin h) : Nat × Nat :=
  (2*(t y i).1.val+1,2*(t y i).2.val+1)

private def ok {k h : Nat} (t : Table k h) (y : Word h) : Prop :=
  ∀ i j, y i = false → y j = true → ¬ below (site t y i) (site t y j)

private def remains {k h : Nat} (t : Table k h) (y : Word h) (a b : Ax k) : Prop :=
  ∀ i, (y i = true → ¬ below (a.val,b.val) (site t y i)) ∧
    (y i = false → ¬ below (site t y i) (a.val,b.val))

private noncomputable def bill {k h : Nat} (t : Table k h) (y : Word h) (v : Pair k) : ℝ :=
  ∑ a, ∑ b, if remains t y a b then v.1 a * v.2 b else 0

def masks {k h : Nat} (P : Policy k) (r c : Vec k) (z : ℝ) : Prop :=
  ∀ y : Word h, ok (shape P) y → bill (shape P) y (r,c) ≤ z

private theorem compactMass (k : Nat) : IsCompact {v : Vec k | mass v} := by
  have sumClosed : IsClosed {v : Vec k | (∑ i, v i) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have vClosed (i : Ax k) :
      IsClosed {v : Vec k | 0 ≤ v i ∧ (i.val % 2 = 1 → v i = 0)} := by
    by_cases hi : i.val % 2 = 1
    · simp only [hi, true_implies]
      change IsClosed ({v : Vec k | 0 ≤ v i} ∩ {v : Vec k | v i = 0})
      exact (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_apply i) (continuous_const (y := (0:ℝ))))
    · simpa only [hi, false_implies, and_true] using
        isClosed_le (continuous_const (y := (0:ℝ))) (continuous_apply i)
  have hc : IsClosed {v : Vec k | mass v} := by
    have he : {v : Vec k | mass v} = {v : Vec k | (∑ i, v i) = 1} ∩
        ⋂ i : Ax k, {v : Vec k | 0 ≤ v i ∧ (i.val % 2 = 1 → v i = 0)} := by
      ext v; simp [mass]
    rw [he]; exact sumClosed.inter (isClosed_iInter vClosed)
  apply (isCompact_Icc (a := (0 : Vec k)) (b := 1)).of_isClosed_subset hc
  intro v hv
  refine ⟨fun i => (hv.2 i).1, fun i => ?_⟩
  exact (Finset.single_le_sum (fun a _ => (hv.2 a).1) (Finset.mem_univ i)).trans_eq hv.1

private theorem massWitness (k : Nat) : ∃ v : Vec k, mass v := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
  · simp
  · intro i; by_cases hi : i = 0 <;> simp [hi]

private theorem bill_cont {k h : Nat} (t : Table k h) (y : Word h) :
    Continuous (bill t y) := by
  unfold bill
  apply continuous_finsetSum; intro a _
  apply continuous_finsetSum; intro b _
  by_cases he : remains t y a b
  · simp only [he,ite_true]
    exact ((continuous_apply a).comp (continuous_fst (X := Vec k) (Y := Vec k))).mul
      ((continuous_apply b).comp continuous_snd)
  · simpa only [he,ite_false] using (continuous_const (X := Pair k) (y := (0:ℝ)))

private noncomputable def leaves {k h : Nat} (t : Table k h) : Finset (Word h) :=
  Finset.univ.filter (ok t)

private theorem leaves_ne {k h : Nat} (t : Table k h) : (leaves t).Nonempty := by
  refine ⟨fun _ => false,?_⟩
  simp [leaves,ok]

private noncomputable def cost {k h : Nat} (t : Table k h) (v : Pair k) : ℝ :=
  (leaves t).sup' (leaves_ne t) (fun y => bill t y v)

private theorem sup_cont {α X : Type} [TopologicalSpace X] (f : α → X → ℝ)
    (hf : ∀ a, Continuous (f a)) (s : Finset α) (hs : s.Nonempty) :
    Continuous (fun v => s.sup' hs (fun a => f a v)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hf a
  | cons a s ha hs ih =>
    simpa only [Finset.cons_eq_insert,Finset.sup'_insert hs] using (hf a).max ih

private theorem masks_iff {k h : Nat} (P : Policy k) (r c : Vec k) (z : ℝ) :
    masks (h:=h) P r c z ↔ cost (shape P : Table k h) (r,c) ≤ z := by
  rw [cost, Finset.sup'_le_iff]
  simp [masks,leaves]

theorem finitePolicyMinimum {k h : Nat} (hk : 0 < k) :
    ∃ a : ℝ,
      (∀ z : ℝ, (∃ (r c : Vec k) (P : Policy k), mass r ∧ mass c ∧ masks (h:=h) P r c z) ↔ a ≤ z) ∧
      ∃ (r c : Vec k) (P : Policy k), mass r ∧ mass c ∧ masks (h:=h) P r c a := by
  classical
  let Tree := {t : Table k h // ∃ P : Policy k, shape P = t}
  let _ : Fintype Tree := Fintype.ofFinite Tree
  have anyTree : Nonempty Tree :=
    ⟨⟨shape (fun _ => (⟨0,hk⟩,⟨0,hk⟩)),_,rfl⟩⟩
  let dom := ({v : Vec k | mass v} ×ˢ {v : Vec k | mass v})
  have comp : IsCompact dom := (compactMass k).prod (compactMass k)
  obtain ⟨v,hv⟩ := massWitness k
  have each (t : Tree) : ∃ d ∈ dom, IsMinOn (cost t.val) dom d :=
    comp.exists_isMinOn ⟨(v,v),hv,hv⟩
      (sup_cont (bill t.val) (bill_cont t.val) _ (leaves_ne t.val)).continuousOn
  choose d hd hm using each
  obtain ⟨t0,_,ht0⟩ := Finset.exists_min_image (Finset.univ : Finset Tree)
    (fun t => cost t.val (d t)) (by obtain ⟨t⟩ := anyTree; exact ⟨t,Finset.mem_univ _⟩)
  obtain ⟨P0,hP0⟩ := t0.property
  have att : ∃ (r c : Vec k) (P : Policy k), mass r ∧ mass c ∧
      masks (h:=h) P r c (cost t0.val (d t0)) := by
    refine ⟨(d t0).1,(d t0).2,P0,(hd t0).1,(hd t0).2,?_⟩
    rw [masks_iff,hP0]
  refine ⟨_,?_,att⟩
  intro z; constructor
  · rintro ⟨r,c,P,hr,hc,hh⟩
    let t : Tree := ⟨shape P,P,rfl⟩
    exact (ht0 t (Finset.mem_univ _)).trans
      (((isMinOn_iff.mp (hm t)) (r,c) ⟨hr,hc⟩).trans ((masks_iff P r c z).mp hh))
  · intro hz; obtain ⟨r,c,P,hr,hc,hh⟩ := att
    exact ⟨r,c,P,hr,hc,(masks_iff P r c z).mpr (((masks_iff P r c _).mp hh).trans hz)⟩


private def line (k : Nat) (i : Ax k) : Nat := if i.val % 2 = 1 then 1 else 0
private def nLines (k : Nat) := ∑ i, line k i

def igood {k : Nat} (n : Nat) (w : Ax k → Nat) : Prop :=
  (∑ i, w i) = n ∧ ∀ i, i.val % 2 = 1 → w i = 1

private noncomputable def acc {k : Nat} (u : Vec k) (t : Nat) : ℝ :=
  ∑ j ∈ Finset.range t, u (Fin.ofNat (2*k+1) j)

private theorem acc_all {k : Nat} (u : Vec k) (hu : mass u) : acc u (2*k+1) = 1 := by
  rw [acc, Finset.sum_range]
  have H (i : Ax k) : Fin.ofNat (2*k+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [H] using hu.1

private theorem int_row {k : Nat} (u : Vec k) (hu : mass u) (N : Nat) :
    ∃ w : Ax k → Nat, igood (N+nLines k) w ∧ ∀ i, (w i : ℝ) ≤ N*u i+1 := by
  classical
  let B := 2*k+1
  let f (j : Nat) := ⌊(N:ℝ)*acc u j⌋₊
  let g (j : Nat) := f (j+1) - f j
  have hg0 (j : Nat) : 0 ≤ acc u j := Finset.sum_nonneg fun i _ => (hu.2 _).1
  have hadd (j : Nat) : acc u (j+1) = acc u j + u (Fin.ofNat B j) := by
    simp only [acc,Finset.sum_range_succ,B]
  have hmono (j : Nat) : f j ≤ f (j+1) := by
    apply Nat.floor_mono
    rw [hadd]; nlinarith [hu.2 (Fin.ofNat B j),mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (hu.2 (Fin.ofNat B j)).1]
  have hsum (j : Nat) : (∑ i ∈ Finset.range j, g i) = f j := by
    induction j with
    | zero => simp [f,acc]
    | succ j ih => rw [Finset.sum_range_succ,ih]; dsimp [g]; have := hmono j; omega
  have hfB : f B = N := by simp [f,B,acc_all u hu]
  have hId (i : Ax k) : Fin.ofNat B i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have sg : (∑ i : Ax k, g i.val) = N := by
    rw [Fin.sum_univ_eq_sum_range,hsum]; exact hfB
  refine ⟨fun i => g i.val + line k i, ⟨?_,?_⟩,?_⟩
  · rw [Finset.sum_add_distrib,sg]; rfl
  · intro i hi
    have e : f (i.val+1) = f i.val := by
      simp only [f,hadd,hId,(hu.2 i).2 hi, add_zero]
    simp [g,e,line,hi]
  · intro i
    by_cases hi : i.val % 2 = 1
    · have e : f (i.val+1) = f i.val := by simp only [f,hadd,hId,(hu.2 i).2 hi,add_zero]
      simp [g,e,line,hi,(hu.2 i).2 hi]
    · simp only [line,hi,ite_false, Nat.add_zero, g, Nat.cast_sub (hmono i.val)]
      have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (hg0 (i.val+1)))
      have h2 := Nat.lt_floor_add_one ((N:ℝ)*acc u i.val)
      dsimp only [f]
      rw [hadd,hId] at h1 ⊢
      nlinarith

private theorem from_int {k N : Nat} (hN : 0 < N) (w : Ax k → Nat) (hw : igood (N+nLines k) w) :
    ∃ r : Vec k, mass r ∧ ∀ i, 0 ≤ r i ∧ (N:ℝ)*r i ≤ w i := by
  classical
  let a (i : Ax k) := w i - line k i
  have hwa (i : Ax k) : w i = a i + line k i := by
    dsimp [a,line]; by_cases h : i.val % 2 = 1 <;> simp [h,hw.2 i]
  have HS : (∑ i, a i) = N := by
    have H := hw.1
    calc
      (∑ i, a i) = (∑ i, w i) - nLines k := by
        rw [show (∑ i, w i) = ∑ i, (a i + line k i) from Finset.sum_congr rfl (fun i _ => hwa i),Finset.sum_add_distrib]
        dsimp [nLines]; omega
      _ = N := by rw [H]; omega
  have hnR : (0:ℝ)<N := by exact_mod_cast hN
  refine ⟨fun i => (a i:ℝ)/N,⟨?_,?_⟩,?_⟩
  · simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Nat.cast_sum,HS]; field_simp
  · intro i; refine ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,fun ho => ?_⟩
    simp [a,line,ho,hw.2 i ho]
  · intro i; refine ⟨by positivity,?_⟩
    calc (N:ℝ) * ((a i:ℝ)/N) = a i := by field_simp
         _ ≤ (w i:ℝ) := by exact_mod_cast Nat.sub_le _ _


private theorem mass_le {k : Nat} {r : Vec k} (hr : mass r) (i : Ax k) : r i ≤ 1 :=
  (Finset.single_le_sum (fun a _ => (hr.2 a).1) (Finset.mem_univ i)).trans_eq hr.1

private theorem scale_lower {k h : Nat} (N : Nat) (t : Table k h) (y : Word h)
    (r c R C : Vec k)
    (hr : ∀ i, 0 ≤ r i ∧ (N:ℝ)*r i ≤ R i)
    (hc : ∀ i, 0 ≤ c i ∧ (N:ℝ)*c i ≤ C i) :
    (N:ℝ)^2 * bill t y (r,c) ≤ bill t y (R,C) := by
  classical
  unfold bill; simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
  by_cases hp : remains t y i j
  · simp only [hp,ite_true]
    calc (N:ℝ)^2 * (r i*c j) = ((N:ℝ)*r i)*((N:ℝ)*c j) := by ring
         _ ≤ R i*C j := mul_le_mul (hr i).2 (hc j).2
                    (mul_nonneg (Nat.cast_nonneg _) (hc j).1)
                    ((mul_nonneg (Nat.cast_nonneg _) (hr i).1).trans (hr i).2)
  · simp [hp]

private theorem round_bill {k h : Nat} (N : Nat) (t : Table k h) (y : Word h)
    (r c : Vec k) (hr : mass r) (hc : mass c) (R C : Ax k → Nat)
    (hR : ∀ i, (R i : ℝ) ≤ (N:ℝ)*r i+1) (hC : ∀ i, (C i : ℝ) ≤ (N:ℝ)*c i+1) :
    bill t y ((fun i => (R i : ℝ)),(fun i => (C i : ℝ))) ≤
      (N:ℝ)^2 * bill t y (r,c) + (2*(k:ℝ)+1)^2*(2*N+1) := by
  classical
  let f (i j : Ax k) : ℝ := if remains t y i j then r i*c j else 0
  have per (i j : Ax k) :
      (if remains t y i j then (R i : ℝ)*C j else 0) ≤ N^2*f i j + (2*N+1) := by
    by_cases hp : remains t y i j
    · simp only [f,hp,ite_true]
      have hb := mul_le_mul (hR i) (hC j) (Nat.cast_nonneg _)
        ((Nat.cast_nonneg (R i)).trans (hR i))
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sub_nonneg.mpr (mass_le hr i)),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sub_nonneg.mpr (mass_le hc j))]
    · simp [f,hp]; positivity
  calc
    _ ≤ ∑ i : Ax k, ∑ j : Ax k, (N^2*f i j + (2*N+1)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => per i j
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, bill, f, Ax]
      ring

private theorem leading_coeff {u v C D : ℝ} (k : Nat)
    (h : ∀ N : Nat, k ≤ N → u*(N:ℝ)^2 ≤ v*N^2+C*N+D) : u ≤ v := by
  by_contra! hbad
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (k:ℝ) |D|) ((C+1)/(u-v)))
  have kN : k ≤ N := by
    have hkn : (k:ℝ) < N := ((le_max_left (k:ℝ) |D|).trans (le_max_left _ _)).trans_lt hN
    exact_mod_cast hkn.le
  have dN : |D| < (N:ℝ) := ((le_max_right (k:ℝ) |D|).trans (le_max_left _ _)).trans_lt hN
  have npos := (abs_nonneg D).trans_lt dN
  have pN := (div_lt_iff₀ (show 0 < u-v by linarith)).mp ((le_max_right _ _).trans_lt hN)
  have hh := h N kN
  nlinarith [mul_lt_mul_of_pos_left pN npos,le_abs_self D]


theorem density_attained {k h : Nat} (hk : 0 < k) (F : Nat → Nat) (a : ℝ) (ha : 0 ≤ a)
    (estimate : ∀ n : Nat, 0 < n → (F n : ℝ) ≤ a*(n:ℝ)^2 ∧
      a*(n:ℝ)^2 ≤ F n + (2*n-1 : Nat))
    (compress : ∀ n q : Nat, 0 < n → k ≤ n →
      (F n ≤ q ↔ ∃ (R C : Ax k → Nat) (P : Policy k), igood n R ∧ igood n C ∧
        masks (h:=h) P (fun i => (R i:ℝ)) (fun i => (C i:ℝ)) (q:ℝ))) :
    (∀ z : ℝ, (∃ (r c : Vec k) (P : Policy k), mass r ∧ mass c ∧ masks (h:=h) P r c z) ↔ a ≤ z) ∧
      ∃ (r c : Vec k) (P : Policy k), mass r ∧ mass c ∧ masks (h:=h) P r c a := by
  classical
  obtain ⟨b,hb,wr,wc,wP,hwr,hwc,hwp⟩ := finitePolicyMinimum (h:=h) hk
  have hb0 : 0 ≤ b := by
    let y : Word h := fun _ => false
    have hi : ok (shape wP) y := by simp [y,ok]
    exact (show 0 ≤ bill (shape wP) y (wr,wc) by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      split_ifs
      · exact mul_nonneg (hwr.2 i).1 (hwc.2 j).1
      · exact le_rfl).trans (hwp y hi)
  let s := nLines k
  let B := 2*(k:ℝ)+1
  have ba : b ≤ a := by
    apply leading_coeff (C:=2*a*s) (D:=a*s^2) (k+1)
    intro N hNk
    let n := N+s
    have hN : 0 < N := by omega
    have hn : 0 < n := by dsimp [n]; omega
    have hkn : k ≤ n := by dsimp [n]; omega
    obtain ⟨R,C,P,hR,hC,hP⟩ := (compress n (F n) hn hkn).mp le_rfl
    obtain ⟨r,hr,hEr⟩ := from_int hN R hR
    obtain ⟨c,hc,hEc⟩ := from_int hN C hC
    have hpR : (0:ℝ)<N := by exact_mod_cast hN
    have Ffeas : masks (h:=h) P r c ((F n : ℝ)/N^2) := by
      intro y hy
      apply (le_div_iff₀ (sq_pos_of_pos hpR)).mpr
      rw [mul_comm]
      exact (scale_lower N (shape P) y r c (fun i => R i) (fun i => C i) hEr hEc).trans (hP y hy)
    have t := (le_div_iff₀ (sq_pos_of_pos hpR)).mp ((hb _).mp ⟨r,c,P,hr,hc,Ffeas⟩)
    have t' := t.trans (estimate n hn).1
    dsimp only [n] at t'; push_cast at t'; nlinarith
  have ab : a ≤ b := by
    apply leading_coeff (C:=2*B^2+2) (D:=B^2+1+2*s) (k+1)
    intro N hNk
    let n := N+s
    have hN : 0 < N := by omega
    have hn : 0 < n := by dsimp [n]; omega
    have hkn : k ≤ n := by dsimp [n]; omega
    obtain ⟨R,hR,hEr⟩ := int_row wr hwr N
    obtain ⟨C,hC,hEc⟩ := int_row wc hwc N
    let z : ℝ := (N:ℝ)^2*b + B^2*(2*N+1)
    let q := ⌈z⌉₊
    have hP : masks (h:=h) wP (fun i => (R i:ℝ)) (fun i => (C i:ℝ)) (q:ℝ) := by
      intro y hy
      apply le_trans (round_bill N (shape wP) y wr wc hwr hwc R C hEr hEc)
      apply le_trans _ (Nat.le_ceil z)
      exact add_le_add (mul_le_mul_of_nonneg_left (hwp y hy) (sq_nonneg _)) le_rfl
    have hnF := (compress n q hn hkn).mpr ⟨R,C,wP,hR,hC,hP⟩
    have hnFR : (F n:ℝ) ≤ q := by exact_mod_cast hnF
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hq : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
    have he := (estimate n hn).2
    have hsub : ((2*n-1 : Nat):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast Nat.sub_le (2*n) 1
    have hns : (N:ℝ) ≤ n := by exact_mod_cast Nat.le_add_right N s
    have hle : (N:ℝ)^2 ≤ n^2 := by gcongr
    have hle' := mul_le_mul_of_nonneg_left hle ha
    dsimp only [n] at he hsub hle'; push_cast at he hsub hle'
    dsimp only [z] at hq
    nlinarith
  have eq := le_antisymm ab ba
  rw [eq]; exact ⟨hb,wr,wc,wP,hwr,hwc,hwp⟩

end K29D2432

theorem K29D2432.realConclusion : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
    (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
  ∀ y : Fin h → Bool,
    let pt := fun i : Fin h =>
      let u := P ((List.ofFn y).take i.val)
      (2*u.1.val+1, 2*u.2.val+1)
    (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
      (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
        if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
              (y i = false → ¬ below (pt i) (a.val,b.val))
        then r a * c b else 0) ≤ price
∀ h : Nat, 0 < h →
  let k := 2^h-1
  let mass := fun (v : Fin (2*k+1) → ℝ) =>
    (∑ i, v i) = 1 ∧ ∀ i, 0 ≤ v i ∧ (i.val % 2 = 1 → v i = 0)
  ∃ (a : ℝ) (F : Nat → Nat),
    (∀ n q : Nat, 0 < n → (works n h q ↔ F n ≤ q)) ∧
    (∀ n : Nat, 0 < n → (F n : ℝ) ≤ a*(n : ℝ)^2 ∧
      a*(n : ℝ)^2 ≤ (F n : ℝ) + (2*n-1 : Nat)) ∧
    (∀ z : ℝ,
      (∃ (r c : Fin (2*k+1) → ℝ) (P : List Bool → Fin k × Fin k),
        mass r ∧ mass c ∧ masks k h P r c z) ↔ a ≤ z) ∧
    ∃ (r c : Fin (2*k+1) → ℝ) (P : List Bool → Fin k × Fin k),
      mass r ∧ mass c ∧ masks k h P r c a) := by
  classical
  intro works below0 masks0 h hh k mass0
  obtain ⟨G,hG,_,hd⟩ := K29D2432.D2416
  obtain ⟨a,ha0,_,ha⟩ := hd h
  have hk : 0 < k := by dsimp [k]; have H : 1 < 2^h := one_lt_pow₀ (by decide : 1 < (2:Nat)) (by omega); omega
  have GI : ∀ n q : Nat, 0 < n → k ≤ n →
      (G n h ≤ q ↔ ∃ (R C : K29D2432.Ax k → Nat) (P : K29D2432.Policy k),
      K29D2432.igood n R ∧ K29D2432.igood n C ∧
        K29D2432.masks (h:=h) P (fun i => (R i : ℝ)) (fun i => (C i : ℝ)) (q:ℝ)) := by
    intro n q hn hkn
    have comp := K29D2432.D2431 n h q hn hh
    change works n h q ↔ _ at comp
    dsimp only at comp
    rw [show min n (2^h-1) = k from Nat.min_eq_right hkn] at comp
    exact (hG n h q hn).symm.trans comp
  exact ⟨a,fun n => G n h,fun n q hn => hG n h q hn,ha,
    K29D2432.density_attained hk (fun n => G n h) a ha0 ha GI⟩



namespace K2432Singleton

open LeanEval.ProgramVerification.RealClosedFieldQE
open Polynomial Filter
open scoped Topology

private def env (t : ℝ) (i : ℕ) := if i = 0 then t else 0

private noncomputable def poly : Term → ℚ[X]
  | .var i => if i = 0 then X else 0
  | .const z => C (z : ℚ)
  | .add a b => poly a + poly b
  | .mul a b => poly a * poly b
  | .neg a => -poly a

private theorem poly_spec (a : Term) (t : ℝ) : aeval t (poly a) = a.eval (env t) := by
  induction a with
  | var i => by_cases hi : i = 0 <;> simp [poly, Term.eval, env, hi]
  | const z => simp [poly, Term.eval]
  | add a b ha hb => simp [poly, Term.eval, ha, hb]
  | mul a b ha hb => simp [poly, Term.eval, ha, hb]
  | neg a ha => simp [poly, Term.eval, ha]

private theorem trig (a : Term) : Continuous (fun t : ℝ => a.eval (env t)) := by
  induction a with
  | var i => by_cases hi : i = 0 <;> simp [Term.eval, env, hi, continuous_id', continuous_const]
  | const z => exact continuous_const
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | neg a ha => exact ha.neg

private theorem same_at_all {x : ℝ} (hx : ¬ IsAlgebraic ℚ x)
    (a b : Term) (hab : a.eval (env x) = b.eval (env x)) :
    ∀ t, a.eval (env t) = b.eval (env t) := by
  have he : poly a - poly b = 0 := by
    by_contra hn
    exact hx ⟨_, hn, by rw [map_sub, poly_spec, poly_spec, hab, sub_self]⟩
  intro t
  rw [← poly_spec, ← poly_spec, sub_eq_zero.mp he]

private theorem stable {x : ℝ} (hx : ¬ IsAlgebraic ℚ x) (f : Formula) (hf : f.IsQF) :
    ∀ᶠ t in 𝓝 x, f.Holds (env t) ↔ f.Holds (env x) := by
  induction f with
  | fals => exact .of_forall fun _ => Iff.rfl
  | all f ih => exact hf.elim
  | imp p q hp hq =>
    filter_upwards [hp hf.1, hq hf.2] with t h₁ h₂
    exact imp_congr h₁ h₂
  | lt a b =>
    rcases lt_trichotomy (a.eval (env x)) (b.eval (env x)) with h|h|h
    · filter_upwards [(trig a).continuousAt.eventually_lt (trig b).continuousAt h] with t ht
      exact iff_of_true ht h
    · exact .of_forall fun t => iff_of_false (not_lt_of_ge (same_at_all hx a b h t).ge) (not_lt_of_ge h.ge)
    · filter_upwards [(trig b).continuousAt.eventually_lt (trig a).continuousAt h] with t ht
      exact iff_of_false (not_lt_of_ge ht.le) (not_lt_of_ge h.le)
  | eq a b =>
    rcases lt_trichotomy (a.eval (env x)) (b.eval (env x)) with h|h|h
    · filter_upwards [(trig a).continuousAt.eventually_lt (trig b).continuousAt h] with t ht
      exact iff_of_false ht.ne h.ne
    · exact .of_forall fun t => iff_of_true (same_at_all hx a b h t) h
    · filter_upwards [(trig b).continuousAt.eventually_lt (trig a).continuousAt h] with t ht
      exact iff_of_false ht.ne' h.ne'

theorem one_alg (θ : Formula) (hq : θ.IsQF) (x : ℝ)
    (h : ∀ t : ℝ, θ.Holds (fun j => if j = 0 then t else 0) ↔ t = x) : IsAlgebraic ℚ x := by
  by_contra hx
  have he : ∀ᶠ t in 𝓝 x, t = x := (stable hx θ hq).mono fun t ht =>
    (h t).mp (ht.mpr ((h x).mpr rfl))
  have hl : ∀ᶠ t in 𝓝[>] x, t = x := he.filter_mono nhdsWithin_le_nhds
  have hr : ∀ᶠ t in 𝓝[>] x, x < t := self_mem_nhdsWithin
  obtain ⟨t, heq, hgt⟩ := (hl.and hr).exists
  exact hgt.ne' heq

end K2432Singleton


namespace K29D2432

/-- Compare one coordinate among the points agreeing on all preceding coordinates. -/
def prefixMinimum {d : Nat} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  v ∈ S ∧ ∀ (i : Fin d) (w : Fin d → ℝ), w ∈ S →
    (∀ j : Fin d, j < i → w j = v j) → v i ≤ w i

theorem uniquePrefixMinimum {d : Nat} (S : Set (Fin d → ℝ))
    (hc : IsCompact S) (hne : S.Nonempty) : ∃! v : Fin d → ℝ, prefixMinimum S v := by
  classical
  have step (t : Nat) (ht : t ≤ d) :
      ∃ v ∈ S, ∀ (i : Fin d), i.val < t → ∀ w ∈ S, (∀ j : Fin d, j < i → w j = v j) → v i ≤ w i := by
    induction t with
    | zero => obtain ⟨x,hx⟩ := hne; exact ⟨x,hx,fun i hi => by omega⟩
    | succ t ih =>
      obtain ⟨x,hx,hfirst⟩ := ih (by omega)
      let i : Fin d := ⟨t,by omega⟩
      let T := S ∩ ⋂ j : {j : Fin d // j < i}, {w : Fin d → ℝ | w j.val = x j.val}
      have hT : IsCompact T := hc.inter_right (isClosed_iInter fun j => isClosed_eq (continuous_apply j.val) continuous_const)
      have hxT : x ∈ T := ⟨hx, Set.mem_iInter.mpr fun _ => rfl⟩
      obtain ⟨y,hy,hymin⟩ := hT.exists_isMinOn ⟨x,hxT⟩ (continuous_apply i).continuousOn
      have heq (j : Fin d) (hj : j < i) : y j = x j := (Set.mem_iInter.mp hy.2 ⟨j,hj⟩)
      refine ⟨y,hy.1,?_⟩
      intro j hj w hw hwj
      by_cases hji : j < i
      · rw [heq j hji]
        exact hfirst j hji w hw fun u hu => (hwj u hu).trans (heq u (lt_trans hu hji))
      · have hji' : j=i := Fin.ext (by change ¬j.val<t at hji; change j.val=t; omega)
        subst j
        apply hymin
        refine ⟨hw, Set.mem_iInter.mpr fun u => ?_⟩
        exact (hwj u.val u.property).trans (heq u.val u.property)
  obtain ⟨v,hv,hmin⟩ := step d (by rfl)
  refine ⟨v, ⟨hv,fun i => hmin i i.isLt⟩, ?_⟩
  intro w hw
  have all : ∀ t : Nat, ∀ j : Fin d, j.val < t → w j = v j := by
    intro t
    induction t with
    | zero => intro j hj; omega
    | succ t ih =>
      intro j hj
      by_cases hlt : j.val < t
      · exact ih j hlt
      · have je : j.val=t := by omega
        have same (u : Fin d) (hu : u < j) : w u = v u := ih u (by change u.val < j.val at hu; omega)
        exact le_antisymm (hw.2 j v hv (fun u hu => (same u hu).symm))
          (hmin j j.isLt w hw.1 same)
  funext i
  exact all d i i.isLt

end K29D2432

namespace K29D2432

abbrev Dim (k : Nat) := ((2*k+1)+(2*k+1))+1

def Ridx {k : Nat} (i : Ax k) : Fin (Dim k) := (Fin.castAdd (2*k+1) i).castSucc

def Cidx {k : Nat} (i : Ax k) : Fin (Dim k) := (Fin.natAdd (2*k+1) i).castSucc

def Zidx (k : Nat) : Fin (Dim k) := Fin.last ((2*k+1)+(2*k+1))

def feasVector {k h : Nat} (P : Policy k) (v : Fin (Dim k) → ℝ) : Prop :=
  mass (fun i => v (Ridx i)) ∧ mass (fun i => v (Cidx i)) ∧
    masks (h:=h) P (fun i => v (Ridx i)) (fun i => v (Cidx i)) (v (Zidx k))

def optimalVector {k h : Nat} (P : Policy k) (v : Fin (Dim k) → ℝ) : Prop :=
  feasVector (h:=h) P v ∧ ∀ w, feasVector (h:=h) P w → v (Zidx k) ≤ w (Zidx k)


def packVector {k : Nat} (v : Pair k) (z : ℝ) : Fin (Dim k) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (Fin.append v.1 v.2) z

@[simp] theorem pack_R {k : Nat} (v : Pair k) (z : ℝ) (i : Ax k) :
    packVector v z (Ridx i) = v.1 i := by simp [packVector, Ridx]

@[simp] theorem pack_C {k : Nat} (v : Pair k) (z : ℝ) (i : Ax k) :
    packVector v z (Cidx i) = v.2 i := by simp only [packVector, Cidx,Fin.snoc_castSucc,Fin.append_right]

@[simp] theorem pack_Z {k : Nat} (v : Pair k) (z : ℝ) :
    packVector v z (Zidx k) = z := by simp [packVector, Zidx]

private theorem indexCases {k : Nat} (Q : Fin (Dim k) → Prop)
    (hr : ∀ i : Ax k, Q (Ridx i)) (hc : ∀ i : Ax k, Q (Cidx i)) (hz : Q (Zidx k)) :
    ∀ i, Q i :=
  Fin.lastCases hz (Fin.addCases hr hc)

private theorem continuousPack {k : Nat} (z : ℝ) :
    Continuous (fun v : Pair k => packVector v z) := by
  apply continuous_pi
  apply indexCases
  · intro i; simp only [pack_R]; exact (continuous_apply i).comp continuous_fst
  · intro i; simp only [pack_C]; exact (continuous_apply i).comp continuous_snd
  · simp only [pack_Z]; exact continuous_const

private theorem pack_separates {k : Nat} (v : Fin (Dim k) → ℝ) :
    packVector ((fun i => v (Ridx i)),(fun i => v (Cidx i))) (v (Zidx k)) = v := by
  funext i
  exact indexCases (fun j => _ = v j) (fun j => pack_R _ _ j) (fun j => pack_C _ _ j)
    (pack_Z _ _) i

private theorem compactAt {k h : Nat} (P : Policy k) (a : ℝ) :
    IsCompact {v : Pair k | mass v.1 ∧ mass v.2 ∧ masks (h:=h) P v.1 v.2 a} := by
  let t : Table k h := shape P
  let dom := ({u : Vec k | mass u} ×ˢ {u : Vec k | mass u})
  have cmp : IsCompact dom := (compactMass k).prod (compactMass k)
  have cc : Continuous (cost t) := sup_cont (bill t) (bill_cont t) _ (leaves_ne t)
  have eq : {v : Pair k | mass v.1 ∧ mass v.2 ∧ masks (h:=h) P v.1 v.2 a} =
      dom ∩ {v : Pair k | cost t v ≤ a} := by
    ext v
    change (mass v.1 ∧ mass v.2 ∧ masks (h:=h) P v.1 v.2 a) ↔
      (mass v.1 ∧ mass v.2) ∧ cost t v ≤ a
    rw [masks_iff]
    exact and_assoc.symm
  rw [eq]
  exact cmp.inter_right (isClosed_le cc continuous_const)

/-- At an attained policy minimum the last coordinate is fixed and the packed optimal set is compact. -/
theorem optimalVector_facts {k h : Nat} (P : Policy k) (a : ℝ)
    (hmin : ∀ (r c : Vec k) (z : ℝ), mass r → mass c → masks (h:=h) P r c z → a ≤ z)
    (hit : ∃ r c : Vec k, mass r ∧ mass c ∧ masks (h:=h) P r c a) :
    IsCompact {v | optimalVector (h:=h) P v} ∧
      {v | optimalVector (h:=h) P v}.Nonempty ∧
      ∀ v, optimalVector (h:=h) P v → v (Zidx k) = a := by
  classical
  obtain ⟨r,c,hr,hc,hm⟩ := hit
  have pack_feas (u : Pair k) (z : ℝ) :
      feasVector (h:=h) P (packVector u z) ↔ mass u.1 ∧ mass u.2 ∧ masks (h:=h) P u.1 u.2 z := by
    simp only [feasVector,pack_R,pack_C,pack_Z]
  have minimum (v) (hv : feasVector (h:=h) P v) : a ≤ v (Zidx k) :=
    hmin _ _ _ hv.1 hv.2.1 hv.2.2
  have att : feasVector (h:=h) P (packVector (r,c) a) :=
    (pack_feas _ _).2 ⟨hr,hc,hm⟩
  have hz (v) (hv : optimalVector (h:=h) P v) : v (Zidx k) = a :=
    le_antisymm (by simpa only [pack_Z] using hv.2 _ att) (minimum v hv.1)
  have he : {v | optimalVector (h:=h) P v} =
      (fun u : Pair k => packVector u a) '' {u | mass u.1 ∧ mass u.2 ∧ masks (h:=h) P u.1 u.2 a} := by
    ext v
    constructor
    · intro hv
      have z := hz v hv
      refine ⟨(fun i => v (Ridx i),fun i => v (Cidx i)),⟨hv.1.1,hv.1.2.1,?_⟩,?_⟩
      · rw [←z]; exact hv.1.2.2
      · rw [←z]; exact pack_separates v
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(pack_feas _ _).2 hu,fun w hw => by simpa only [pack_Z] using minimum w hw⟩
  refine ⟨he ▸ (compactAt (h:=h) P a).image (continuousPack a),?_,hz⟩
  exact ⟨packVector (r,c) a,att,fun w hw => by simpa only [pack_Z] using minimum w hw⟩

theorem policyLexAt {k h : Nat} (P : Policy k) (a : ℝ)
    (hmin : ∀ (r c : Vec k) (z : ℝ), mass r → mass c → masks (h:=h) P r c z → a ≤ z)
    (hit : ∃ r c : Vec k, mass r ∧ mass c ∧ masks (h:=h) P r c a) :
    (∃! v, prefixMinimum {w | optimalVector (h:=h) P w} v) ∧
      ∀ v, prefixMinimum {w | optimalVector (h:=h) P w} v →
        v (Zidx k) = a ∧ feasVector (h:=h) P v := by
  obtain ⟨hc,hn,hz⟩ := optimalVector_facts P a hmin hit
  exact ⟨uniquePrefixMinimum _ hc hn, fun v hv => ⟨hz v hv.1,hv.1.1⟩⟩

end K29D2432

namespace K29D2432
open LeanEval.ProgramVerification.RealClosedFieldQE

def FO (P : (Nat → ℝ) → Prop) : Prop := ∃ φ : Formula, ∀ e, φ.Holds e ↔ P e

def kPush {n : Nat} (v : Fin n → ℝ) (e : Nat → ℝ) (j : Nat) : ℝ :=
  if hj : j < n then v ⟨j,hj⟩ else e (j-n)

@[simp] theorem kPush_at {n : Nat} (v : Fin n → ℝ) (e : Nat → ℝ) (i : Fin n) :
    kPush v e i.val = v i := by simp [kPush, i.isLt]

@[simp] theorem kPush_after {n : Nat} (v : Fin n → ℝ) (e : Nat → ℝ) (j : Nat) :
    kPush v e (n+j) = e j := by simp [kPush]

private theorem kPush_cons {n : Nat} (v : Fin n → ℝ) (x : ℝ) (e : Nat → ℝ) :
    kPush (Fin.cons x v) e = cons x (kPush v e) := by
  funext j
  cases j with
  | zero => simp [kPush, cons]
  | succ j =>
    by_cases h : j < n
    · have hj : j+1 < n+1 := by omega
      simp [kPush, cons, hj,h,Fin.cons]
    · have hj : ¬ j+1 < n+1 := by omega
      simp [kPush, cons,hj,h]

private def allN : Nat → Formula → Formula
  | 0, φ => φ
  | n+1, φ => allN n (.all φ)

private theorem holds_allN (n : Nat) (φ : Formula) (e : Nat → ℝ) :
    (allN n φ).Holds e ↔ ∀ v : Fin n → ℝ, φ.Holds (kPush v e) := by
  induction n generalizing φ with
  | zero =>
    have hh (v : Fin 0 → ℝ) : kPush v e = e := by funext j; simp [kPush]
    simp [allN,hh]
  | succ n ih =>
    rw [allN,ih]
    change (∀ w : Fin n → ℝ, ∀ x : ℝ, φ.Holds (cons x (kPush w e))) ↔ _
    constructor
    · intro h v
      have he : Fin.cons (v 0) (fun i => v i.succ) = v := by
        funext j; exact Fin.cases (by simp) (fun i => by simp) j
      rw [← he,kPush_cons]
      exact h _ _
    · intro h w x
      simpa only [kPush_cons] using h (Fin.cons x w)

theorem FO_allVec {P : (Nat → ℝ) → Prop} (h : FO P) (n : Nat) :
    FO (fun e => ∀ v : Fin n → ℝ, P (kPush v e)) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨allN n φ,fun e => (holds_allN n φ e).trans (forall_congr' fun v => hφ _)⟩

theorem FO_exVec {P : (Nat → ℝ) → Prop} (h : FO P) (n : Nat) :
    FO (fun e => ∃ v : Fin n → ℝ, P (kPush v e)) := by
  classical
  obtain ⟨φ,hφ⟩ := h
  refine ⟨(allN n φ.not).not,?_⟩
  intro e
  change (¬ (allN n φ.not).Holds e) ↔ _
  rw [holds_allN]
  simp only [Formula.not, Formula.Holds, hφ, imp_false, not_forall, not_not]

end K29D2432

namespace K29D2432

open LeanEval.ProgramVerification.RealClosedFieldQE

abbrev FEnv := Nat → ℝ
def FTerm (f : FEnv → ℝ) : Prop := ∃ t : Term, ∀ e, t.eval e = f e

theorem foCongr {P Q : FEnv → Prop} (hp : FO P) (hq : ∀ e, P e ↔ Q e) : FO Q := by
  obtain ⟨φ,hφ⟩ := hp
  exact ⟨φ,fun e => (hφ e).trans (hq e)⟩

theorem foImp {P Q : FEnv → Prop} (hp : FO P) (hq : FO Q) : FO (fun e => P e → Q e) := by
  obtain ⟨φ,hφ⟩ := hp; obtain ⟨ψ,hψ⟩ := hq
  exact ⟨.imp φ ψ,fun e => imp_congr (hφ e) (hψ e)⟩

theorem foFalse : FO (fun _ => False) := ⟨.fals, fun _ => Iff.rfl⟩

theorem foConst (c : Prop) : FO (fun _ => c) := by
  classical
  by_cases H : c
  · exact foCongr (foImp foFalse foFalse) (fun _ => by tauto)
  · exact foCongr foFalse (fun _ => by tauto)

theorem foAnd {P Q : FEnv → Prop} (hp : FO P) (hq : FO Q) : FO (fun e => P e ∧ Q e) :=
  foCongr (foImp (foImp hp (foImp hq foFalse)) foFalse) (fun _ => by tauto)

theorem foAllFinite {ι : Type} [Fintype ι] (P : ι → FEnv → Prop)
    (hp : ∀ i, FO (P i)) : FO (fun e => ∀ i, P i e) := by
  classical
  have H (s : Finset ι) : FO (fun e => ∀ i ∈ s, P i e) := by
    induction s using Finset.induction_on with
    | empty => exact foCongr (foConst True) (fun _ => by simp)
    | insert a s _ ih => exact foCongr (foAnd (hp a) ih) (fun e => by simp)
  exact foCongr (H .univ) (fun e => by simp)

theorem ftVar (j : Nat) : FTerm (fun e => e j) := ⟨.var j,fun _ => rfl⟩
theorem ftInt (i : Int) : FTerm (fun _ => (i:ℝ)) := ⟨.const i,fun _ => rfl⟩
theorem ftZero : FTerm (fun _ => (0:ℝ)) := ⟨.const 0,fun _ => rfl⟩
theorem ftOne : FTerm (fun _ => (1:ℝ)) := ⟨.const 1,fun _ => rfl⟩

theorem ftAdd {f g : FEnv → ℝ} (hf : FTerm f) (hg : FTerm g) :
    FTerm (fun e => f e + g e) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  exact ⟨.add a b,fun e => congrArg₂ (· + ·) (ha e) (hb e)⟩

theorem ftMul {f g : FEnv → ℝ} (hf : FTerm f) (hg : FTerm g) :
    FTerm (fun e => f e * g e) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  exact ⟨.mul a b,fun e => congrArg₂ (· * ·) (ha e) (hb e)⟩

theorem ftSum {ι : Type} (s : Finset ι) (f : ι → FEnv → ℝ) (hf : ∀ i, FTerm (f i)) :
    FTerm (fun e => ∑ i ∈ s, f i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ftZero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using ftAdd (hf i) ih

theorem foTermEq {f g : FEnv → ℝ} (hf : FTerm f) (hg : FTerm g) : FO (fun e => f e = g e) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  exact ⟨.eq a b, fun e => by change a.eval e = b.eval e ↔ _; rw [ha,hb]⟩

theorem foTermLe {f g : FEnv → ℝ} (hf : FTerm f) (hg : FTerm g) : FO (fun e => f e ≤ g e) := by
  obtain ⟨a,ha⟩ := hf; obtain ⟨b,hb⟩ := hg
  exact ⟨.imp (.lt b a) .fals, fun e => by
    change (b.eval e < a.eval e → False) ↔ _; rw [ha,hb]; exact not_lt⟩

theorem foVarsLe (i j : Nat) : FO (fun e => e i ≤ e j) := foTermLe (ftVar _) (ftVar _)
theorem foVarsEq (i j : Nat) : FO (fun e => e i = e j) := foTermEq (ftVar _) (ftVar _)

end K29D2432


namespace K29D2432

theorem foMass {k : Nat} (g : Ax k → Nat) : FO (fun e => mass (fun i => e (g i))) := by
  apply foAnd (foTermEq (ftSum _ _ (fun i => ftVar (g i))) ftOne)
  apply foAllFinite
  intro i
  exact foAnd (foTermLe ftZero (ftVar (g i)))
    (foImp (foConst (i.val % 2 = 1)) (foTermEq (ftVar (g i)) ftZero))

theorem foMasks {k h : Nat} (P : Policy k) (gR gC : Ax k → Nat) (z : Nat) :
    FO (fun e => masks (h:=h) P (fun i => e (gR i)) (fun i => e (gC i)) (e z)) := by
  classical
  apply foAllFinite
  intro y
  apply foImp (foConst _)
  apply foTermLe _ (ftVar z)
  apply ftSum
  intro i; apply ftSum; intro j
  by_cases hh : remains (shape P) y i j
  · simpa only [hh,ite_true] using ftMul (ftVar (gR i)) (ftVar (gC j))
  · simpa only [hh,ite_false] using ftZero

theorem foFeas {k h : Nat} (P : Policy k) (g : Fin (Dim k) → Nat) :
    FO (fun e => feasVector (h:=h) P (fun i => e (g i))) := by
  exact foAnd (foMass (fun i => g (Ridx i)))
    (foAnd (foMass (fun i => g (Cidx i)))
      (foMasks (h:=h) P (fun i => g (Ridx i)) (fun i => g (Cidx i)) (g (Zidx k))))

theorem foOptimal {k h : Nat} (P : Policy k) (g : Fin (Dim k) → Nat) :
    FO (fun e => optimalVector (h:=h) P (fun i => e (g i))) := by
  apply foAnd (foFeas P g)
  have inst := foImp (foFeas (h:=h) P Fin.val)
    (foVarsLe (Dim k+g (Zidx k)) (Zidx k).val)
  apply foCongr (FO_allVec inst (Dim k))
  intro e
  simp only [kPush_at,kPush_after]

end K29D2432

namespace K29D2432
open LeanEval.ProgramVerification.RealClosedFieldQE

theorem foPrefix {d : Nat} (S : Set (Fin d → ℝ))
    (hS : ∀ g : Fin d → Nat, FO (fun e => (fun j => e (g j)) ∈ S))
    (g : Fin d → Nat) : FO (fun e => prefixMinimum S (fun i => e (g i))) := by
  classical
  apply foAnd (hS g)
  apply foAllFinite _
  intro i
  let G : Fin d → Nat := fun j => d + g j
  have pre : FO (fun e => ∀ j : {j : Fin d // j < i}, e j.val.val = e (G j.val)) :=
    foAllFinite _ fun j => foVarsEq j.val.val (G j.val)
  have inside := foImp (hS Fin.val) (foImp pre (foVarsLe (G i) i.val))
  apply foCongr (FO_allVec inside d)
  intro e
  simp only [G,kPush_at,kPush_after,Subtype.forall]

theorem foPrefixCoordinate {d : Nat} (S : Set (Fin d → ℝ))
    (hS : ∀ g : Fin d → Nat, FO (fun e => (fun j => e (g j)) ∈ S))
    (i : Fin d) : FO (fun e => ∃ v, prefixMinimum S v ∧ v i = e 0) := by
  have H := FO_exVec (foAnd (foPrefix S hS Fin.val) (foVarsEq i.val (d+0))) d
  apply foCongr H
  intro e
  simp only [kPush_at,kPush_after]

end K29D2432


namespace K29D2432

theorem algebraicWitness {k h : Nat} (P : Policy k) (a : ℝ)
    (hmin : ∀ r c : Vec k, ∀ z : ℝ, mass r → mass c → masks (h:=h) P r c z → a ≤ z)
    (hit : ∃ r c : Vec k, mass r ∧ mass c ∧ masks (h:=h) P r c a) :
    IsAlgebraic ℚ a ∧
    ∃ r c : Vec k, mass r ∧ mass c ∧ masks (h:=h) P r c a ∧
      ∀ i, IsAlgebraic ℚ (r i) ∧ IsAlgebraic ℚ (c i) := by
  classical
  let S := {w | optimalVector (h:=h) P w}
  have hS (g : Fin (Dim k) → Nat) : FO (fun e => (fun j => e (g j)) ∈ S) :=
    foOptimal P g
  obtain ⟨⟨v,hv,uniq⟩,hr⟩ := policyLexAt P a hmin hit
  obtain ⟨hz,hfeas⟩ := hr v hv
  have all_alg (i : Fin (Dim k)) : IsAlgebraic ℚ (v i) := by
    obtain ⟨φ,hφ⟩ := foPrefixCoordinate S hS i
    let θ := Submission.LeanEval.ProgramVerification.RealClosedFieldQE.qe φ
    apply K2432Singleton.one_alg θ (Submission.LeanEval.ProgramVerification.RealClosedFieldQE.isQF_qe φ)
    intro t
    rw [show θ = _ from rfl,Submission.LeanEval.ProgramVerification.RealClosedFieldQE.holds_qe,hφ]
    constructor
    · rintro ⟨w,hw,hwi⟩
      have hsub : w = v := uniq w hw
      simpa [hsub] using hwi.symm
    · intro h
      exact ⟨v,hv,by simp [h]⟩
  refine ⟨hz ▸ all_alg (Zidx k),fun i => v (Ridx i),fun i => v (Cidx i),hfeas.1,hfeas.2.1,?_,?_⟩
  · rw [← hz]; exact hfeas.2.2
  · exact fun i => ⟨all_alg _,all_alg _⟩

end K29D2432


end PEqualNP.Outside.L_lib_2432_aux

open PEqualNP.Outside.L_lib_2432_aux

theorem PEqualNP.Outside.L_lib_2432 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let works := fun (n h k : Nat) =>
  let X := Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 → y ∈ I → x ∈ I
  ∃ P : List Bool → X,
    let path := fun (I : U) (y : Fin h → Bool) => ∀ i : Fin h,
      let hist := (List.ofFn y).take i.val
      y i = decide (P hist ∈ I)
    ∀ I : U, ideal I → ∀ y : Fin h → Bool, path I y →
      (Finset.univ.filter (fun x : X => ∃ J : U, ideal J ∧ path J y ∧
        ¬ (x ∈ I ↔ x ∈ J))).card ≤ k
let below := fun (u v : Nat × Nat) => u.1 ≤ v.1 ∧ u.2 ≤ v.2
let masks := fun (k h : Nat) (P : List Bool → Fin k × Fin k)
    (r c : Fin (2*k+1) → ℝ) (price : ℝ) =>
  ∀ y : Fin h → Bool,
    let pt := fun i : Fin h =>
      let u := P ((List.ofFn y).take i.val)
      (2*u.1.val+1, 2*u.2.val+1)
    (∀ i j, y i = false → y j = true → ¬ below (pt i) (pt j)) →
      (∑ a : Fin (2*k+1), ∑ b : Fin (2*k+1),
        if ∀ i : Fin h, (y i = true → ¬ below (a.val,b.val) (pt i)) ∧
              (y i = false → ¬ below (pt i) (a.val,b.val))
        then r a * c b else 0) ≤ price
∀ h : Nat, 0 < h →
  let k := 2^h-1
  let mass := fun (v : Fin (2*k+1) → ℝ) =>
    (∑ i, v i) = 1 ∧ ∀ i, 0 ≤ v i ∧ (i.val % 2 = 1 → v i = 0)
  ∃ (a : ℝ) (F : Nat → Nat),
    (∀ n q : Nat, 0 < n → (works n h q ↔ F n ≤ q)) ∧
    (∀ n : Nat, 0 < n → (F n : ℝ) ≤ a*(n : ℝ)^2 ∧
      a*(n : ℝ)^2 ≤ (F n : ℝ) + (2*n-1 : Nat)) ∧
    IsAlgebraic ℚ a ∧
    (∀ z : ℝ,
      (∃ (r c : Fin (2*k+1) → ℝ) (P : List Bool → Fin k × Fin k),
        mass r ∧ mass c ∧ masks k h P r c z) ↔ a ≤ z) ∧
    ∃ (r c : Fin (2*k+1) → ℝ) (P : List Bool → Fin k × Fin k),
      mass r ∧ mass c ∧ masks k h P r c a ∧
        ∀ i, IsAlgebraic ℚ (r i) ∧ IsAlgebraic ℚ (c i)) := by
  classical
  intro works below0 masks0 h hh k mass0
  obtain ⟨a,F,hF,ha,hl,wr,wc,P,hr,hc,hm⟩ := K29D2432.realConclusion h hh
  have ht : ∀ r c : K29D2432.Vec k, ∀ z : ℝ,
      K29D2432.mass r → K29D2432.mass c → K29D2432.masks (h:=h) P r c z → a ≤ z := by
    intro r c z h1 h2 h3
    exact (hl z).mp ⟨r,c,P,h1,h2,h3⟩
  obtain ⟨hAlg,r,c,hr',hc',hm',hw'⟩ := K29D2432.algebraicWitness P a ht ⟨wr,wc,hr,hc,hm⟩
  exact ⟨a,F,hF,ha,hAlg,hl,r,c,P,hr',hc',hm',hw'⟩
