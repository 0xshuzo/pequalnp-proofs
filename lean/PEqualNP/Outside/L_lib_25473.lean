import PEqualNP.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Bool.AllAny
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_25473_aux.T
namespace Lib
abbrev CPTs (f : List Bool → List Bool) : Prop := PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f
end Lib
section
namespace Lib.Machines
open Turing
theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab
section pushes
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0
theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]
end pushes
noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)
theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this
theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega
theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]
theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]
theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def pushList : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _ => a) (pushList l)
def constListProg (l : List Bool) : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit Bool :=
  fun _ => .pop () (fun _ o => o.isSome)
    (.branch (fun s => s)
      (.load (fun _ => false) (.goto fun _ => ()))
      (pushList l.reverse))
def constList (l : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constListProg l
abbrev CLCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool
theorem update_unit (S T : List Bool) :
    Function.update (fun _ : Unit => S) () T = fun _ => T := by
  funext k
  simp
theorem pushList_stepAux (l : List Bool) (v : Bool) (S : List Bool) :
    TM2.stepAux (pushList l) v (fun _ : Unit => S) =
      (⟨none, v, fun _ => l.reverse ++ S⟩ : CLCfg) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [pushList, TM2.stepAux]
    rw [update_unit, ih]
    simp
theorem constList_cons (l : List Bool) (x : Bool) (a : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => x :: a⟩ : CLCfg) =
      some ⟨some (), false, fun _ => a⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp
theorem constList_nil (l : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => []⟩ : CLCfg) =
      some ⟨none, false, fun _ => l⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
  rw [pushList_stepAux]
  simp
theorem constList_loop (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (⟨some (), false, fun _ => a⟩ : CLCfg)) =
      some ⟨none, false, fun _ => l⟩ := by
  induction a with
  | nil => exact constList_nil l
  | cons x a ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (constListProg l))
        (some (⟨some (), false, fun _ => x :: a⟩ : CLCfg)) =
        some ⟨some (), false, fun _ => a⟩ := constList_cons l x a
    rw [e, ih]
theorem constList_run (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (initList (constList l) a)) = some (haltList (constList l) l) := by
  refine (congrArg (fun c => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some c)) (initList_eq (constList l) a)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (constList l) l)).symm)
  show (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some (⟨some (), false, Function.update (fun _ => []) () a⟩ : CLCfg)) =
    some (⟨none, false, Function.update (fun _ => []) () l⟩ : CLCfg)
  rw [update_unit, update_unit]
  exact constList_loop l a
theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) :=
  ⟨{
    tm := constList l
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun a =>
      { steps := a.length + 1
        evals_in_steps := by
          have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
          exact (congrArg (fun x => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
            (some (initList (constList l) x))) (hm a)).trans
            ((constList_run l a).trans
              (congrArg (fun x => some (haltList (constList l) x)) (hm l).symm))
        steps_le_m := by simp } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem update3_fst (E : ∀ i, β i) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z := by
  rw [Function.update_comm hac.symm, Function.update_comm hab.symm, Function.update_idem]
theorem update3_snd (E : ∀ i, β i) {a b c : ι} (hbc : b ≠ c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]
end update
variable (M1 M2 : FinTM2)
abbrev CK : Type := Option (M1.K ⊕ M2.K)
abbrev CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k
abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool
abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}
def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))
def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt
variable (M1 M2)
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))
def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
  haveI := M1.kFin
  haveI := M2.kFin
  haveI := M1.ΛFin
  haveI := M2.ΛFin
  haveI := M1.σFin
  haveI := M2.σFin
  haveI := M2.Γk₀Fin
  { K := CK M1 M2
    k₀ := some (Sum.inl M1.k₀)
    k₁ := some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main := Sum.inl M1.main
    σ := Cσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := prog M1 M2 φ d }
variable {M1 M2}
def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []
def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k
theorem embStk1_update (S : ∀ k, List (M1.Γ k)) (k : M1.K) (x : List (M1.Γ k)) :
    (embStk1 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk1 S) (some (Sum.inl k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
theorem embStk2_update (S : ∀ k, List (M2.Γ k)) (k : M2.K) (x : List (M2.Γ k)) :
    (embStk2 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk2 S) (some (Sum.inr k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
theorem embStk1_nil :
    (embStk1 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl
theorem embStk2_nil :
    (embStk2 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl
def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩
def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (u, c.var, b), embStk2 c.stk⟩
theorem sim1 (w : M2.σ × Option (M2.Γ M2.k₀)) (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ)
    (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v, w) : Cσ M1 M2) (embStk1 S) = emb1 w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk1_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk1_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem sim2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ)
    (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u, v, b) : Cσ M1 M2) (embStk2 S) = emb2 u b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk2_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk2_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))
theorem step1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h : TM2.step M1.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c) = some (emb1 w c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)
theorem step2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h : TM2.step M2.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c) = some (emb2 u b c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)
def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u
theorem st_fst (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
theorem st_snd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) none = t := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_self]
theorem st_thd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) = u := by
  unfold st
  rw [Function.update_self]
theorem st_set_fst (l l' : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l' = st l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _
theorem st_set_snd (l : List (M1.Γ M1.k₁)) (t t' u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) none t' = st l t' u :=
  update3_snd _ (by simp) _ _ _ _
theorem st_set_thd (l : List (M1.Γ M1.k₁)) (t u u' : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u' = st l t u' :=
  Function.update_idem _ _ _
theorem st_start (l : List (M1.Γ M1.k₁)) :
    (st l [] [] : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l := by
  unfold st
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
theorem st_end (u : List (M2.Γ M2.k₀)) :
    (st [] [] u : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u := by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
theorem stepA_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M1.Γ M1.k₁) (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some]
  rw [st_set_fst, st_snd, st_set_snd]
theorem stepA_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] t u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
  rw [st_set_fst]
theorem stepB_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M2.Γ M2.k₀) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
  rw [st_set_snd, st_thd, st_set_thd]
theorem stepB_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] [] u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] u⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]
theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact stepA_nil φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ :=
      stepA_cons φ dd v1 v2 b x l t u
    rw [e, ih]
    simp
theorem loopB (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t u : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length + 1]
          (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] (t.reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact stepB_nil φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ :=
      stepB_cons φ dd v1 v2 b x t u
    rw [e, ih]
    simp
theorem transfer (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (v1 : M1.σ) (v2 : M2.σ) (o : List (M1.Γ M1.k₁)) :
    ∃ n, n ≤ 2 * o.length + 2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, none),
            Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩ := by
  cases d with
  | none =>
    have := hd rfl
    have ho : o = [] := by
      cases o with
      | nil => rfl
      | cons x _ => exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1, by omega, ?_⟩
    show some _ = some _
    simp only [prog, tA, TM2.stepAux, List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse ++ []).length + 1 + (o.length + 1), by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, ← st_start, loopA, loopB, ← st_end]
    simp
theorem emb1_init (d : Option (M2.Γ M2.k₀)) (i : List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState, none) (initList M1 i) = initList (comp M1 M2 φ d) i := by
  rw [initList_eq]
  refine Eq.trans ?_ (initList_eq (comp M1 M2 φ d) i).symm
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl
theorem emb1_halt (w : M2.σ × Option (M2.Γ M2.k₀)) (o : List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)), (M1.initialState, w),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2) := by
  rw [haltList_eq]
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl
theorem emb2_init (u : M1.σ) (i : List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl
theorem emb2_halt (d : Option (M2.Γ M2.k₀)) (o : List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o) = haltList (comp M1 M2 φ d) o := by
  rw [haltList_eq]
  refine Eq.trans ?_ (haltList_eq (comp M1 M2 φ d) o).symm
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl
theorem comp_run (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (i : List (M1.Γ M1.k₀)) (o1 : List (M1.Γ M1.k₁)) (o2 : List (M2.Γ M2.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind (TM2.step M1.m))^[s1] (some (initList M1 i)) = some (haltList M1 o1))
    (h2 : (flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n, n ≤ s1 + (2 * o1.length + 2) + s2 ∧ o1.length ≤ i.length + maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2) := by
  have p1 := simulate (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState, none)) (step1 φ d _) s1 _ _ h1
  rw [emb1_init φ d, emb1_halt] at p1
  obtain ⟨nt, hnt, pt⟩ := transfer φ d hd M1.initialState M2.initialState o1
  have p2 := simulate (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [emb2_init, emb2_halt φ d] at p2
  refine ⟨s2 + (nt + s1), by omega, ?_, ?_⟩
  · have := run_length M1 M1.k₁ s1 _ _ h1
    rw [haltList_eq, initList_eq] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h : M1.k₁ = M1.k₀
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; simp
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, p1, pt, p2]
    rfl
theorem comp_polyTime {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time)
  have key : ∀ a, ∃ n, n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    have b3 : Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length + maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time := eval_mono _ (by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {Γ₀ Γ₁ : Type}
abbrev FΓ (Γ₀ Γ₁ : Type) : Option Bool → Type
  | some false => Γ₀
  | none => Option Γ₀
  | some true => Γ₁
def fmProg (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push none (fun s => s) (.goto fun _ => false))
        (.goto fun _ => true))
  | true =>
    .pop none (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.branch (fun s => (s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s => (s.bind φ).getD dd) (.goto fun _ => true)
            | none => .goto fun _ => true)
          (.goto fun _ => true))
        .halt)
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := Option Bool
  k₀ := some false
  k₁ := some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main := false
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := fmProg φ d
def fst3 (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some false) l) none t) (some true) u
theorem fst3_fst (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some false) = l := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
theorem fst3_snd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u none = t := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_self]
theorem fst3_thd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some true) = u := by
  unfold fst3
  rw [Function.update_self]
theorem fst3_set_fst (l l' : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) (some false) l' = fst3 l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _
theorem fst3_set_snd (l : List Γ₀) (t t' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) none t' = fst3 l t' u :=
  update3_snd _ (by simp) _ _ _ _
theorem fst3_set_thd (l : List Γ₀) (t : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (fst3 l t u) (some true) u' = fst3 l t u' :=
  Function.update_idem _ _ _
theorem fst3_start (l : List Γ₀) :
    (fst3 l [] [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some false) l := by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
theorem fst3_end (u : List Γ₁) :
    (fst3 [] [] u : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some true) u := by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
abbrev FCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
variable (φ : Γ₀ → Option Γ₁) (d : Option Γ₁)
theorem fmA_cons (b : Option Γ₀) (x : Γ₀) (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some false, some x, fst3 l (some x :: t) u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
  rw [fst3_set_fst, fst3_snd, fst3_set_snd]
theorem fmA_nil (b : Option Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 [] t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, none, fst3 [] t u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [fst3_set_fst]
theorem fmB_cons (hd : d = none → ∀ x, φ x = none) (b : Option Γ₀) (x : Γ₀)
    (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] (some x :: t) u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, some x, fst3 [] t ((φ x).toList ++ u)⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_cons, List.tail_cons, Option.join_some, Option.isSome_some,
    Bool.cond_true, Option.bind_some]
  rw [fst3_set_snd]
  cases hφ : φ x with
  | none => simp
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some, Bool.cond_true, TM2.stepAux,
        Option.toList_some, List.singleton_append]
      rw [fst3_thd, fst3_set_thd]
      simp [hφ]
theorem fmB_nil (b : Option Γ₀) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] [] u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨none, none, fst3 [] [] u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none,
    Bool.cond_false]
  rw [fst3_set_snd]
theorem fmLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Option Γ₀)) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length + 1]
          (some (⟨some false, b, fst3 l t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, none, fst3 [] (l.reverse.map some ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact fmA_nil φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some false, some x, fst3 l (some x :: t) u⟩ := fmA_cons φ d b x l t u
    rw [e, ih]
    simp
theorem fmLoopB (hd : d = none → ∀ x, φ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length + 1]
          (some (⟨some true, b, fst3 [] (t.map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨none, none, fst3 [] [] ((t.filterMap φ).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact fmB_nil φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some true, b, fst3 [] ((x :: t).map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, some x, fst3 [] (t.map some) ((φ x).toList ++ u)⟩ :=
      fmB_cons φ d hd b x (t.map some) u
    rw [e, ih]
    cases hφ : φ x <;> simp [hφ]
theorem fm_run [Fintype Γ₀] (hd : d = none → ∀ x, φ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
        (some (initList (fm φ d) l)) = some (haltList (fm φ d) (l.filterMap φ)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some c)) (initList_eq (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some (⟨some false, none, Function.update (fun _ => []) (some false) l⟩ : FCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some true) (l.filterMap φ)⟩ : FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply, ← fst3_start, fmLoopA, ← fst3_end]
  have := fmLoopB φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this
theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := fm φ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := fm_run φ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (fmProg φ d)))^[(ea a).length + 1 +
            ((ea a).length + 1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq
instance : Fintype TPK :=
  Fintype.ofList [.inp, .t1, .t2, .t3, .out] (fun x => by cases x <;> simp)
inductive TPL : Type
  | a | b | c | e
  deriving DecidableEq
instance : Fintype TPL :=
  Fintype.ofList [.a, .b, .c, .e] (fun x => by cases x <;> simp)
variable {Γ₀ Γ₁ : Type}
abbrev TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | .inp => Γ₀
  | .t1 => Option Γ₀
  | .t2 => Option Γ₀
  | .t3 => Option Γ₀
  | .out => Γ₁
def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .t1 (fun s => s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t2 (fun s => s) (tpWrite φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t3 (fun s => s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d .e)
        .halt)
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d
def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | .inp => l
  | .t1 => a
  | .t2 => b
  | .t3 => c
  | .out => u
theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .inp l' = st5 l' a b c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t1 a' = st5 l a' b c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t2 b' = st5 l a b' c u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t3 c' = st5 l a b c' u := by
  funext k; cases k <;> simp [st5]
theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) .out u' = st5 l a b c u' := by
  funext k; cases k <;> simp [st5]
theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .inp l := by
  funext k; cases k <;> simp [st5]
theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .out u := by
  funext k; cases k <;> simp [st5]
abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)
theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]
theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]
theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2,
        st5_set_out, hφ]
theorem tpB_nil (s : Option Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]
theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]
theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]
theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, st5_set_out, hφ]
theorem tpE_nil (s : Option Γ₀) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]
theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some .a, s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp
theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .b, s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b, s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]
theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .c, s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c, s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp
theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .e, s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e, s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
      tpE_cons φ₁ φ₂ d hd s x (t.map some) u
    rw [e, ih]
    cases hφ : φ₁ x <;> simp [hφ]
theorem tp_run [Fintype Γ₀] (hd₁ : d = none → ∀ x, φ₁ x = none)
    (hd₂ : d = none → ∀ x, φ₂ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
        (l.length + 1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 +
    (l.length + 1) + (l.length + 1) + (l.length + 1)]
    (some c)) (initList_eq (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (haltList_eq (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
      (l.length + 1)]
    (some (⟨some .a, none, Function.update (fun _ => []) .inp l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) .out
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .a, none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]
theorem twoPass_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length + 1 +
            ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive FX
  | I | W | T | O
  deriving DecidableEq
instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.T, FX.O] (fun x => by cases x <;> simp)
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)
variable (M : FinTM2)
abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => Bool ⊕ Bool
  | Sum.inr FX.W => Bool
  | Sum.inr FX.T => Bool
  | Sum.inr FX.O => Bool ⊕ Bool
abbrev FstΛ : Type := M.Λ ⊕ FL
abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)
def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b
def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false
variable {M}
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)
variable (M)
def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)
def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }
variable {M}
def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.T => t
  | Sum.inr FX.O => o
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x = fstk (Function.update S k x) i w t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i' = fstk S i' w t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w' = fstk S i w' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t' = fstk S i w t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o' = fstk S i w t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end fstk
abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)
def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w t o⟩
theorem simF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF q) ((v, b) : Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepF (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) (b : Option (Bool ⊕ Bool))
    (i : List (Bool ⊕ Bool)) (w t : List Bool) (o : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M e₀ e₁) (embF b i w t o c) = some (embF b i w t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr FX.T) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr FX.O) = o := rfl
end fstk
variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))
theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]
theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]
theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]
theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]
theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]
theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp
theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]
theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]
theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp
theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]
theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]
theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp
theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]
theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]
theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp
end Lib.Machines
end
section
namespace Lib.Machines
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)
theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl
theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])
theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [fstk_nil])
theorem embF_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (l : List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w t o⟩ : FCfg1 M) := by
  rw [initList_eq]; rfl
theorem embF_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (m : List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl
theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem encodePair_left (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]
theorem encodePair_right (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]
theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length := by
  simp [encodePair]
theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M e₀ e₁) (encodePair (m.map e₁, w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [encodePair_length, List.length_reverse, List.length_map]
  omega
theorem first_polyTime (f : List Bool → List Bool)
    (c : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p.1, p.2))) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1, p.2))) := by
    rintro ⟨x, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps, (c.outputsFun x).steps_le_m, (c.outputsFun x).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run e₀ e₁ x w _ s h
    have hm : (List.map c.outputAlphabet.invFun (f x)).map e₁ = f x := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, encodePair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1, p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩
end Lib.Machines
end
section
namespace Lib.Machines.Iter
open Turing
inductive IX
  | I | C | T | O
  deriving DecidableEq
instance : Fintype IX :=
  Fintype.ofList [IX.I, IX.C, IX.T, IX.O] (fun x => by cases x <;> simp)
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance : Fintype IL :=
  Fintype.ofList [IL.l1, IL.l2, IL.l3, IL.l4, IL.l5, IL.l6] (fun x => by cases x <;> simp)
variable (M : FinTM2)
abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr IX.I => Bool ⊕ Bool
  | Sum.inr IX.C => Bool
  | Sum.inr IX.T => Bool
  | Sum.inr IX.O => Bool
abbrev ItΛ : Type := M.Λ ⊕ IL
abbrev Itσ : Type := M.σ × Option (Bool ⊕ Bool)
variable {M}
def trI : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trI q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr IL.l4)
variable (M)
def iterProg (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l => trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l1)))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr IL.l2))
        (.goto fun _ => Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.goto fun _ => Sum.inl M.main)
        (.goto fun _ => Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l4))
        (.goto fun _ => Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o => (s.1, o.map fun y => Sum.inl (d₀ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l5))
        (.goto fun _ => Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr IX.O) (fun s => bit s.2) (.goto fun _ => Sum.inr IL.l6))
        .halt)
def iterM (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ IX
    k₀ := Sum.inr IX.I
    k₁ := Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main := Sum.inr IL.l1
    σ := Itσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := iterProg M e₀ d₀ e₁ }
variable {M}
def istk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    ∀ k, List (ItΓ M k)
  | Sum.inl k => S k
  | Sum.inr IX.I => i
  | Sum.inr IX.C => cn
  | Sum.inr IX.T => t
  | Sum.inr IX.O => o
section istk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
@[simp] theorem istk_M (k : M.K) : istk S i cn t o (Sum.inl k) = S k := rfl
@[simp] theorem istk_I : istk S i cn t o (Sum.inr IX.I) = i := rfl
@[simp] theorem istk_C : istk S i cn t o (Sum.inr IX.C) = cn := rfl
@[simp] theorem istk_T : istk S i cn t o (Sum.inr IX.T) = t := rfl
@[simp] theorem istk_O : istk S i cn t o (Sum.inr IX.O) = o := rfl
theorem istk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x = istk (Function.update S k x) i cn t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl
theorem istk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i' = istk S i' cn t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_C (cn' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn' = istk S i cn' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_T (t' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t' = istk S i cn t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
theorem istk_set_O (o' : List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o' = istk S i cn t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
end istk
abbrev ICfg (M : FinTM2) : Type := TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
def embI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c : TM2.Cfg M.Γ M.Λ M.σ) : ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl), (c.var, b), istk c.stk i cn t o⟩
theorem simI (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trI q) ((v, b) : Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← istk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← istk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl
theorem stepI (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
    (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (iterProg M e₀ d₀ e₁) (embI b i cn t o c) = some (embI b i cn t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)
theorem embI_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (l : List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₀ l) i cn t o⟩ : ICfg M) := by
  rw [initList_eq]; rfl
theorem embI_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool)
    (m : List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4), (M.initialState, b),
        istk (Function.update (fun _ => []) M.k₁ m) i cn t o⟩ : ICfg M) := by
  rw [haltList_eq]; rfl
theorem istk_nil : (istk (fun _ => []) [] [] [] [] : ∀ k, List (ItΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl
theorem istk_nil_I (i : List (Bool ⊕ Bool)) :
    (istk (fun _ => []) i [] [] [] : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.I) i :=
  (istk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [istk_nil])
theorem istk_nil_O (o : List Bool) :
    (istk (fun _ => []) [] [] [] o : ∀ k, List (ItΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (ItΓ M k)) (Sum.inr IX.O) o :=
  (istk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [istk_nil])
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
variable (v : M.σ) (S : ∀ k, List (M.Γ k))
theorem i1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_T, isFst, bit]
theorem i1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I, istk_set_C, isFst, bit]
theorem i1_nil (b : Option (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1), (v, b), istk S [] cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk S [] cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_I]
theorem iloop1 (o : List Bool) :
    ∀ (i : List (Bool ⊕ Bool)) (cn t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[i.length + 1]
        (some (⟨some (Sum.inr IL.l1), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk S [] ((i.filterMap Sum.getRight?).reverse ++ cn)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro cn t b; exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inl a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inl a)), istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1), (v, b), istk S (Sum.inr a :: i) cn t o⟩ : ICfg M)) =
          some ⟨some (Sum.inr IL.l1), (v, some (Sum.inr a)), istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e, ih]; simp [List.filterMap_cons]
theorem i2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i2_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l3), (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]
theorem iloop2 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨some (Sum.inr IL.l3), (v, none),
        istk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) i cn [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l2), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l2), (v, some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      i2_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp
theorem i3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i (a :: cn) t o⟩ : ICfg M) =
      some ⟨some (Sum.inl M.main), (v, some (Sum.inl a)), istk S i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]
theorem i3_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3), (v, b), istk S i [] t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, none), istk S i [] t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_C]
theorem i4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i4_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l2), (v, none), istk (Function.update S M.k₁ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]
theorem iloop4 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr IL.l4), (v, b), istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2), (v, none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l4), (v, b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l4), (v, some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      i4_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp
theorem i5_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₀) (m : List (M.Γ M.k₀))
    (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_M, bit]
theorem i5_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ []) i cn t o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, none), istk (Function.update S M.k₀ []) i cn t o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_M]
theorem iloop5 (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    ∀ (m : List (M.Γ M.k₀)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[m.length + 1]
        (some (⟨some (Sum.inr IL.l5), (v, b), istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6), (v, none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l5), (v, b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (v, some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      i5_cons e₀ d₀ e₁ v S b y m i cn t o
    rw [e, ih]; simp
theorem i6_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool))
    (cn t o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M) =
      some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T, istk_set_O, bit]
theorem i6_nil (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (cn o : List Bool) :
    TM2.step (iterProg M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6), (v, b), istk S i cn [] o⟩ : ICfg M) =
      some ⟨none, (v, none), istk S i cn [] o⟩ := by
  simp [TM2.step, iterProg, TM2.stepAux, istk_set_T]
theorem iloop6 (i : List (Bool ⊕ Bool)) (cn : List Bool) :
    ∀ (t o : List Bool) (b : Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[t.length + 1]
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn t o⟩ : ICfg M)) =
      some ⟨none, (v, none), istk S i cn [] (t.reverse ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : (flip bind (TM2.step (iterProg M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l6), (v, b), istk S i cn (a :: t) o⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l6), (v, some (Sum.inl a)), istk S i cn t (a :: o)⟩ :=
      i6_cons e₀ d₀ e₁ v S b a i cn t o
    rw [e, ih]; simp
theorem update_nil_nil (k : M.K) :
    Function.update (fun _ => [] : ∀ k, List (M.Γ k)) k [] = fun _ => [] :=
  Function.update_eq_self k (fun _ => [] : ∀ k, List (M.Γ k))
theorem main_loop (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)), z.length + k * cn.length ≤ L →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    simp only [List.length_reverse, List.length_map, List.length_nil] at hL ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hgz : (g z).length ≤ z.length + k := hk z
    have hkk : k * (cn.length + 1) = k * cn.length + k := Nat.mul_succ _ _
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (by omega)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega
theorem iter_run (g : List Bool → List Bool) (k : ℕ) (p : Polynomial ℕ)
    (hk : ∀ y : List Bool, (g y).length ≤ y.length + k)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : y.length + k * u.length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop e₀ d₀ e₁ g k p hk hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega
theorem iter_polyTime (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (k : ℕ) (hk : ∀ y : List Bool, (g y).length ≤ y.length + k) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ := Polynomial.X + Polynomial.C k * Polynomial.X
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hku : k * u.length ≤ k * (y.length + u.length) := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨n, hn, hr⟩ := iter_run e₀ d₀ e₁ g k c.time hk hd hrun y u
      (y.length + u.length + k * (y.length + u.length)) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    have hmul : u.length * (Polynomial.eval (y.length + u.length + k * (y.length + u.length))
          c.time + 2 * (y.length + u.length + k * (y.length + u.length)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          (y.length + u.length + k * (y.length + u.length)) c.time +
            2 * (y.length + u.length + k * (y.length + u.length)) + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    generalize k * (y.length + u.length) = B at hmul ⊢
    omega
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (d₀ : M.Γ M.k₀ → Bool) (e₁ : M.Γ M.k₁ → Bool)
theorem main_loop_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z) :
    ∀ (cn z : List Bool) (L : ℕ) (b : Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length, (g^[j] z).length ≤ L) →
      ∃ n, n ≤ cn.length * (p.eval L + 2 * L + 3) + 2 * L + 3 ∧
        ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
              istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] cn [] []⟩ : ICfg M)) =
          some ⟨none, (M.initialState, none),
            istk (fun _ => []) [] [] [] (g^[cn.length] z)⟩ := by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz : ((z.map e₀).reverse.map d₀).reverse = z := by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      conv_rhs => rw [← List.map_id z]
      exact List.map_congr_left fun a _ => hd a
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ : ICfg M)) =
        some ⟨some (Sum.inr IL.l5), (M.initialState, none),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2 := iloop5 e₀ d₀ e₁ M.initialState (fun _ => []) [] [] [] (z.map e₀) [] none
    rw [update_nil_nil, List.append_nil] at q2
    have q3 := iloop6 e₀ d₀ e₁ M.initialState (fun _ => []) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil, hz] at q3
    refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3⟩
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    simp only [List.length_reverse, List.length_map, List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s, m, hs, hm, hmg⟩ := hrun z
    rw [List.length_cons] at hL
    have hz0 : z.length ≤ L := hL 0 (Nat.zero_le _)
    have hgz : (g z).length ≤ L := hL 1 (by omega)
    have hml : m.length = (g z).length := by rw [← hmg, List.length_map]
    have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3), (M.initialState, b),
          istk (Function.update (fun _ => []) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩ : ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))) := by
      rw [embI_init]
      exact i3_cons e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2 := simulate (TM2.step M.m) (TM2.step (iterProg M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [embI_halt] at q2
    have q3 := iloop4 e₀ d₀ e₁ M.initialState (fun _ => []) [] cn [] m [] (some (Sum.inl a))
    rw [update_nil_nil, List.append_nil, List.map_reverse, hmg] at q3
    have q4 := iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _ => []) none
    rw [List.append_nil, List.reverse_reverse] at q4
    obtain ⟨n, hn, q5⟩ := ih (g z) L none (fun j hj => by
      have := hL (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : g^[(a :: cn).length] z = g^[cn.length] (g z) := Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3) q4) q5⟩
    have hp : p.eval z.length ≤ p.eval L := eval_mono p (by omega)
    rw [List.length_reverse, List.length_cons, Nat.succ_mul]
    generalize cn.length * (p.eval L + 2 * L + 3) = A at hn ⊢
    omega
theorem iter_run_bdd (g : List Bool → List Bool) (p : Polynomial ℕ)
    (hd : ∀ a, d₀ (e₀ a) = a)
    (hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (M.Γ M.k₁)), s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀))) = some (haltList M m) ∧
        m.map e₁ = g z)
    (y u : List Bool) (L : ℕ) (hL : ∀ j ≤ u.length, (g^[j] y).length ≤ L) :
    ∃ n, n ≤ u.length * (p.eval L + 2 * L + 3) + 2 * L + 2 * y.length + u.length + 5 ∧
      ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) := by
  have q1 : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y, u)))) =
      some (⟨some (Sum.inr IL.l2), (M.initialState, none),
        istk (fun _ => []) [] u.reverse y.reverse []⟩ : ICfg M) := by
    have := iloop1 e₀ d₀ e₁ M.initialState (fun _ => []) [] (encodePair (y, u)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, istk_nil_I] at this
    exact (congrArg (fun c => ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[(encodePair (y, u)).length + 1] (some c))
      (initList_eq (iterM M e₀ d₀ e₁) (encodePair (y, u)))).trans this
  have q2 := iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _ => []) none
  rw [List.append_nil, List.reverse_reverse] at q2
  obtain ⟨n, hn, q3⟩ := main_loop_bdd e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse]; exact hL)
  rw [List.length_reverse] at hn q3
  rw [istk_nil_O] at q3
  have q3' : ((flip bind (TM2.step (iterProg M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3), (M.initialState, none),
        istk (Function.update (fun _ => []) M.k₀ (y.map e₀)) [] u.reverse [] []⟩ : ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (haltList_eq (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_, ?_, iter_trans _ (iter_trans _ q1 q2) q3'⟩
  rw [encodePair_length, List.length_reverse]
  omega
theorem iterate_length_measure (g : List Bool → List Bool) (m : List Bool → ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y) (y : List Bool) :
    ∀ j : ℕ, m (g^[j] y) ≤ m y ∧ (g^[j] y).length ≤ y.length + j * m y := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    have h1 := hm (g^[j] y)
    have h2 := hg (g^[j] y)
    obtain ⟨i1, i2⟩ := ih
    generalize j * m y = A at i2 ⊢
    exact ⟨by omega, by omega⟩
theorem measure_arith (A B L V y u : ℕ) (hLV : L ≤ V) (hAB : A ≤ B) :
    A + 2 * L + 2 * y + u + 5 ≤ B + 2 * V + 3 * (y + u) + 5 := by
  omega
theorem iter_polyTime_measure (g : List Bool → List Bool)
    (c : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y : List Bool, m (g y) ≤ m y)
    (hg : ∀ y : List Bool, (g y).length ≤ y.length + m y)
    (ha : ∀ y : List Bool, m y ≤ a * y.length + a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => g^[p.2.length] p.1)) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let d₀ : c.tm.Γ c.tm.k₀ → Bool := c.inputAlphabet
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let W : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C a)
  let T : Polynomial ℕ :=
    Polynomial.X * (c.time.comp W + Polynomial.C 2 * W + Polynomial.C 3) +
      Polynomial.C 2 * W + Polynomial.C 3 * Polynomial.X + Polynomial.C 5
  have hd : ∀ a, d₀ (e₀ a) = a := fun a => c.inputAlphabet.right_inv a
  have hrun : ∀ z : List Bool, ∃ (s : ℕ) (m : List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m) ∧ m.map e₁ = g z := by
    intro z
    refine ⟨(c.outputsFun z).steps, List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m, (c.outputsFun z).evals_in_steps, ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
  have key : ∀ q : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)) := by
    rintro ⟨y, u⟩
    have hL : ∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length + u.length * (a * y.length + a) := by
      intro j hj
      have h1 := (iterate_length_measure g m hm hg y j).2
      have h2 : j * m y ≤ u.length * (a * y.length + a) := Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n, hn, hr⟩ := iter_run_bdd e₀ d₀ e₁ g c.time hd hrun y u
      (y.length + u.length * (a * y.length + a)) hL
    have hLV : y.length + u.length * (a * y.length + a) ≤
        (y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp := eval_mono c.time hLV
    have hmul : u.length * (Polynomial.eval (y.length + u.length * (a * y.length + a)) c.time +
          2 * (y.length + u.length * (a * y.length + a)) + 3) ≤
        (y.length + u.length) * (Polynomial.eval
          ((y.length + u.length) + (y.length + u.length) * (a * (y.length + u.length) + a))
            c.time +
            2 * ((y.length + u.length) +
              (y.length + u.length) * (a * (y.length + u.length) + a)) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n, hn.trans ?_, hr⟩
    simp only [T, W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, encodePair_length]
    exact measure_arith _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm := iterM c.tm e₀ d₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun q =>
      { steps := Classical.choose (key q)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (iterProg c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l => some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m := (Classical.choose_spec (key q)).1 } }⟩
end Lib.Machines.Iter
end
section
namespace Lib.Machines
open PEqualNP.Library
open Turing
inductive MulK
  | I | A | B | C | O
  deriving DecidableEq
instance : Fintype MulK :=
  Fintype.ofList [.I, .A, .B, .C, .O] (fun x => by cases x <;> simp)
inductive MulL
  | split | outer | copy | back | clean
  deriving DecidableEq
instance : Fintype MulL :=
  Fintype.ofList [.split, .outer, .copy, .back, .clean] (fun x => by cases x <;> simp)
abbrev MulΓ : MulK → Type
  | .I => Bool ⊕ Bool
  | .A => Bool
  | .B => Bool
  | .C => Bool
  | .O => Bool
def mulProg : MulL → TM2.Stmt MulΓ MulL (Option Bool)
  | .split =>
    .pop .I (fun _ o => o.map Sum.isLeft)
      (.branch (fun s => s.isSome)
        (.branch (fun s => s == some true)
          (.push .A (fun _ => true) (.goto fun _ => .split))
          (.push .B (fun _ => true) (.goto fun _ => .split)))
        (.goto fun _ => .outer))
  | .outer =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .copy)
        (.goto fun _ => .clean))
  | .copy =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .C (fun _ => true) (.push .O (fun _ => true) (.goto fun _ => .copy)))
        (.goto fun _ => .back))
  | .back =>
    .pop .C (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))
  | .clean =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .clean)
        .halt)
def mulTM : FinTM2 where
  K := MulK
  k₀ := .I
  k₁ := .O
  Γ := MulΓ
  Λ := MulL
  main := .split
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := mulProg
def mstk (i : List (Bool ⊕ Bool)) (a b c o : List Bool) : ∀ k, List (MulΓ k)
  | .I => i
  | .A => a
  | .B => b
  | .C => c
  | .O => o
@[simp] theorem mstk_I (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .I = i := rfl
@[simp] theorem mstk_A (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .A = a := rfl
@[simp] theorem mstk_B (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .B = b := rfl
@[simp] theorem mstk_C (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .C = c := rfl
@[simp] theorem mstk_O (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .O = o := rfl
@[simp] theorem mstk_set_I (i i' : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    Function.update (mstk i a b c o) .I i' = mstk i' a b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_A (i : List (Bool ⊕ Bool)) (a a' b c o : List Bool) :
    Function.update (mstk i a b c o) .A a' = mstk i a' b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_B (i : List (Bool ⊕ Bool)) (a b b' c o : List Bool) :
    Function.update (mstk i a b c o) .B b' = mstk i a b' c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_C (i : List (Bool ⊕ Bool)) (a b c c' o : List Bool) :
    Function.update (mstk i a b c o) .C c' = mstk i a b c' o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_O (i : List (Bool ⊕ Bool)) (a b c o o' : List Bool) :
    Function.update (mstk i a b c o) .O o' = mstk i a b c o' := by
  funext k; cases k <;> simp [mstk]
theorem mstk_start (i : List (Bool ⊕ Bool)) :
    mstk i [] [] [] [] = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .I i := by
  funext k; cases k <;> simp [mstk]
theorem mstk_end (o : List Bool) :
    mstk [] [] [] [] o = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .O o := by
  funext k; cases k <;> simp [mstk]
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)
theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem split_inr (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inr y :: i) a b c o⟩) =
      some ⟨some .split, some false, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem split_nil (s : Option Bool) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk [] a b c o⟩) =
      some ⟨some .outer, none, mstk [] a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem outer_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i (y :: a) b c o⟩) =
      some ⟨some .copy, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem outer_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i [] b c o⟩) =
      some ⟨some .clean, none, mstk i [] b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem copy_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .copy, some y, mstk i a b (true :: c) (true :: o)⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem copy_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a [] c o⟩) =
      some ⟨some .back, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem back_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b (y :: c) o⟩) =
      some ⟨some .back, some y, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem back_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a b o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b [] o⟩) =
      some ⟨some .outer, none, mstk i a b [] o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem clean_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .clean, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
theorem clean_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a [] c o⟩) =
      some ⟨none, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]
abbrev rep (n : ℕ) : List Bool := List.replicate n true
theorem rep_succ (n : ℕ) : true :: rep n = rep (n + 1) := rfl
theorem splitLoopW (a : List Bool) :
    ∀ (w : List Bool) (b : ℕ) (s : Option Bool),
      mulStep^[w.length + 1] (some ⟨some .split, s, mstk (w.map Sum.inr) a (rep b) [] []⟩) =
        some ⟨some .outer, none, mstk [] a (rep (w.length + b)) [] []⟩ := by
  intro w
  induction w with
  | nil => intro b s; simpa using split_nil s a (rep b) [] []
  | cons y w ih =>
    intro b s
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, split_inr, rep_succ, ih]
    rw [show w.length + (b + 1) = w.length + 1 + b from by omega]
theorem splitLoopX (w : List Bool) :
    ∀ (x : List Bool) (a : ℕ) (s : Option Bool),
      mulStep^[x.length + (w.length + 1)]
          (some ⟨some .split, s, mstk (x.map Sum.inl ++ w.map Sum.inr) (rep a) [] [] []⟩) =
        some ⟨some .outer, none, mstk [] (rep (x.length + a)) (rep w.length) [] []⟩ := by
  intro x
  induction x with
  | nil =>
    intro a s
    simpa using splitLoopW (rep a) w 0 s
  | cons y x ih =>
    intro a s
    rw [List.length_cons, show x.length + 1 + (w.length + 1) = (x.length + (w.length + 1)) + 1
      from by omega, Function.iterate_succ_apply, List.map_cons, List.cons_append, split_inl,
      rep_succ, ih]
    rw [show x.length + (a + 1) = x.length + 1 + a from by omega]
theorem copyLoop (a : List Bool) :
    ∀ (b c o : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .copy, s, mstk [] a (rep b) (rep c) (rep o)⟩) =
        some ⟨some .back, none, mstk [] a [] (rep (b + c)) (rep (b + o))⟩ := by
  intro b
  induction b with
  | zero => intro c o s; simpa using copy_nil s [] a (rep c) (rep o)
  | succ b ih =>
    intro c o s
    rw [Function.iterate_succ_apply, ← rep_succ b, copy_cons, rep_succ, rep_succ, ih]
    rw [show b + (c + 1) = b + 1 + c from by omega, show b + (o + 1) = b + 1 + o from by omega]
theorem backLoop (a o : List Bool) :
    ∀ (c b : ℕ) (s : Option Bool),
      mulStep^[c + 1] (some ⟨some .back, s, mstk [] a (rep b) (rep c) o⟩) =
        some ⟨some .outer, none, mstk [] a (rep (c + b)) [] o⟩ := by
  intro c
  induction c with
  | zero => intro b s; simpa using back_nil s [] a (rep b) o
  | succ c ih =>
    intro b s
    rw [Function.iterate_succ_apply, ← rep_succ c, back_cons, rep_succ, ih]
    rw [show c + (b + 1) = c + 1 + b from by omega]
theorem outerLoop (b : ℕ) :
    ∀ (a o : ℕ) (s : Option Bool),
      mulStep^[a * (2 * b + 3) + 1] (some ⟨some .outer, s, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .clean, none, mstk [] [] (rep b) [] (rep (a * b + o))⟩ := by
  intro a
  induction a with
  | zero => intro o s; simpa using outer_nil s [] (rep b) [] (rep o)
  | succ a ih =>
    intro o s
    rw [show (a + 1) * (2 * b + 3) + 1 = (a * (2 * b + 3) + 1) + ((b + 1) + ((b + 1) + 1))
      from by ring, Function.iterate_add_apply mulStep (a * (2 * b + 3) + 1),
      Function.iterate_add_apply mulStep (b + 1) ((b + 1) + 1),
      Function.iterate_succ_apply mulStep (b + 1), ← rep_succ a, outer_cons]
    have h1 : mulStep^[b + 1]
        (some ⟨some .copy, some true, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩ :=
      copyLoop (rep a) b 0 o (some true)
    rw [h1]
    have h2 : mulStep^[b + 1]
        (some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩) =
        some ⟨some .outer, none, mstk [] (rep a) (rep b) [] (rep (b + o))⟩ :=
      backLoop (rep a) (rep (b + o)) b 0 none
    rw [h2, ih]
    rw [show a * b + (b + o) = (a + 1) * b + o from by ring]
theorem cleanLoop (o : List Bool) :
    ∀ (b : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .clean, s, mstk [] [] (rep b) [] o⟩) =
        some ⟨none, none, mstk [] [] [] [] o⟩ := by
  intro b
  induction b with
  | zero => intro s; simpa using clean_nil s [] [] [] o
  | succ b ih =>
    intro s
    rw [Function.iterate_succ_apply, ← rep_succ b, clean_cons, ih]
def mulSteps (x w : ℕ) : ℕ := (w + 1) + ((x * (2 * w + 3) + 1) + (x + (w + 1)))
theorem mul_run (x w : List Bool) :
    (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
        (some (initList mulTM (x.map Sum.inl ++ w.map Sum.inr))) =
      some (haltList mulTM (rep (x.length * w.length))) := by
  refine (congrArg (fun c => (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
    (some c)) (initList_eq mulTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq mulTM _)).symm)
  show mulStep^[mulSteps x.length w.length]
    (some (⟨some .split, none, Function.update (fun _ => []) .I
      (x.map Sum.inl ++ w.map Sum.inr)⟩ : MulCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (rep (x.length * w.length))⟩ : MulCfg)
  rw [← mstk_start, ← mstk_end, mulSteps, Function.iterate_add_apply mulStep (w.length + 1),
    Function.iterate_add_apply mulStep (x.length * (2 * w.length + 3) + 1)]
  have h1 : mulStep^[x.length + (w.length + 1)]
      (some ⟨some .split, none, mstk (x.map Sum.inl ++ w.map Sum.inr) [] [] [] []⟩) =
      some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩ :=
    splitLoopX w x 0 none
  rw [h1]
  have h2 : mulStep^[x.length * (2 * w.length + 3) + 1]
      (some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩) =
      some ⟨some .clean, none, mstk [] [] (rep w.length) [] (rep (x.length * w.length))⟩ :=
    outerLoop w.length x.length 0 none
  rw [h2, cleanLoop]
theorem mul_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)) := by
  exact ⟨{
    tm := mulTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := mulSteps p.1.length p.2.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := mul_run p.1 p.2
          exact (congrArg (fun l => (flip bind (TM2.step mulProg))^[mulSteps p.1.length
            p.2.length] (some (initList mulTM l))) (hm _ (encodePair p))).trans
            (this.trans (congrArg (fun l => some (haltList mulTM l)) (hm Bool _).symm))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow, encodePair, List.length_append,
            List.length_map, mulSteps]
          nlinarith [Nat.zero_le (p.1.length * p.1.length),
            Nat.zero_le (p.2.length * p.2.length), Nat.zero_le (p.1.length * p.2.length)] } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open PEqualNP.Library
private theorem filterMap_map_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]
private theorem filterMap_map_none {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2
theorem cpt_swap :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.2, p.1)) := by
  refine twoPass_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ Sum.inl (fun _ => rfl) w,
    filterMap_map_some Sum.inl _ Sum.inr (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp
theorem cpt_dup :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (x, x)) := by
  refine twoPass_polyTime _ _ _
    (fun b : Bool => some (Sum.inl b)) (fun b : Bool => some (Sum.inr b)) ?_
  intro x
  have h1 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) x
  have h2 := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]
theorem cpt_fst :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_none Sum.inr _ (fun _ => rfl) w]
  simp
theorem cpt_snd :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp
theorem cpt_append :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_some Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp
theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c
theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap
theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)
theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm
end Lib.Machines
end
section
namespace Lib.Machines
open Turing PEqualNP.Library
theorem output_length_poly (f : List Bool → List Bool)
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  obtain ⟨c⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (maxPush c.tm) * c.time, fun x => ?_⟩
  obtain ⟨⟨steps, hev⟩, hle⟩ := c.outputsFun x
  have hev' : (flip bind (TM2.step c.tm.m))^[steps]
      (some (⟨some c.tm.main, c.tm.initialState, Function.update (fun _ => []) c.tm.k₀
        (List.map c.inputAlphabet.invFun x)⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)) =
      some (⟨none, c.tm.initialState, Function.update (fun _ => []) c.tm.k₁
        (List.map c.outputAlphabet.invFun (f x))⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ) := by
    rw [← initList_eq, ← haltList_eq]; exact hev
  have key := run_length c.tm c.tm.k₁ steps _ _ hev'
  simp only [Function.update_self, List.length_map] at key
  have hin : ((Function.update (fun _ => ([] : List _)) c.tm.k₀
      (List.map c.inputAlphabet.invFun x) : ∀ k, List (c.tm.Γ k)) c.tm.k₁).length ≤ x.length := by
    by_cases hk : c.tm.k₁ = c.tm.k₀
    · rw [hk]; simp
    · rw [Function.update_of_ne hk]; simp
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  calc (f x).length ≤ x.length + maxPush c.tm * steps := key.trans (by omega)
    _ ≤ x.length + maxPush c.tm * c.time.eval x.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l
def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l
theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]
inductive TrK : Type
  | inp | tmp | out
  deriving DecidableEq
instance : Fintype TrK :=
  Fintype.ofList [.inp, .tmp, .out] (fun x => by cases x <;> simp)
variable {Γ₀ Γ₁ Q : Type}
abbrev TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | .inp => Γ₀
  | .tmp => Q × Option Γ₀
  | .out => Γ₁
abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList
def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
  | q, [] => [(q, none)]
  | q, a :: l => (q, some a) :: trTrace δ (δ q a).1 l
theorem trTrace_length (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q : Q) (l : List Γ₀) :
    (trTrace δ q l).length = l.length + 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [trTrace, ih]
theorem trTrace_out (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q : Q)
    (l : List Γ₀) : (trTrace δ q l).flatMap (trOut δ fin) = fstRun2 δ fin q l := by
  induction l generalizing q with
  | nil => simp [trTrace, trOut, trO1, trO2, fstRun2]
  | cons a l ih => simp [trTrace, trOut, trO1, trO2, fstRun2, ih]
def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push .out (fun s => (o s).getD dd) next
      | none => next)
    next
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push .tmp (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push .tmp (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop .tmp (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d
def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | .inp => l
  | .tmp => t
  | .out => u
theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .inp l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]
theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .tmp t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]
theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) .out u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]
theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .inp l := by
  funext k; cases k <;> simp [trSt]
theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .out u := by
  funext k; cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)
theorem trA_cons (s : TrS Γ₀ Q) (a : Γ₀) (l : List Γ₀) (t : List (Q × Option Γ₀))
    (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]
theorem trA_nil (s : TrS Γ₀ Q) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (q₀, none, false), trSt [] ((s.1, none) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]
theorem trB_cons (hd : ∀ _ : Γ₁, d ≠ none) (s : TrS Γ₀ Q) (e : Q × Option Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ := by
  simp only [TM2.step, trProg, TM2.stepAux]
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .tmp = e :: t := rfl
  rw [e1]
  simp only [List.head?_cons, List.tail_cons, Bool.cond_true]
  rw [trSt_set_tmp, trWrite_stepAux _ _ hd, trWrite_stepAux _ _ hd]
  simp [TM2.stepAux, trOut]
theorem trB_nil (s : TrS Γ₀ Q) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] [] u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨none, (q₀, none, false), trSt [] [] u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_tmp]
theorem trLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Q × Option Γ₀)) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
          (some (⟨some false, s, trSt l t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (q₀, none, false), trSt [] ((trTrace δ s.1 l).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t s; exact trA_nil δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ :=
      trA_cons δ fin q₀ d s a l t u
    rw [e, ih]
    simp [trTrace]
theorem trLoopB (hd : ∀ _ : Γ₁, d ≠ none) :
    ∀ (t : List (Q × Option Γ₀)) (u : List Γ₁) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length + 1]
          (some (⟨some true, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none, (q₀, none, false), trSt [] [] (t.reverse.flatMap (trOut δ fin) ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact trB_nil δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e' : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ :=
      trB_cons δ fin q₀ d hd s e t u
    rw [e', ih]
    simp [List.flatMap_append]
theorem trM_run [Fintype Γ₀] [Fintype Q] (hd : ∀ _ : Γ₁, d ≠ none) (l : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 +
    (l.length + 1)] (some c)) (initList_eq (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
      (some (⟨some false, (q₀, none, false), trSt l [] []⟩ : TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ := by
    have := trLoopA δ fin q₀ d [] l [] (q₀, none, false)
    rw [List.append_nil] at this
    exact this
  have hB : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1]
      (some (⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none, (q₀, none, false), trSt [] [] (fstRun2 δ fin q₀ l)⟩ := by
    have := trLoopB δ fin q₀ d hd (trTrace δ q₀ l).reverse [] (q₀, none, false)
    rw [List.length_reverse, trTrace_length, List.reverse_reverse, trTrace_out,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply, ← trSt_start, hA, hB, trSt_end]
theorem fst2_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))
end Lib.Machines
end
section
namespace Lib.Machines
open PEqualNP.Library
private theorem cpt_mul {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate ((f x).length * (g x).length) true) :=
  cpt_comp (cpt_pair hf hg) mul_polyTime
private theorem pow_polyTime
    (hconst : ∀ l : List Bool, PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) (fun _ : List Bool => l))
    (n : ℕ) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (x.length ^ n) true) := by
  induction n with
  | zero => simpa using hconst [true]
  | succ n ih =>
    have h := cpt_mul cpt_id ih
    have e : (fun x : List Bool =>
        List.replicate (x.length * (List.replicate (x.length ^ n) true).length) true) =
        (fun x : List Bool => List.replicate (x.length ^ (n + 1)) true) := by
      funext x
      rw [List.length_replicate, pow_succ, Nat.mul_comm]
    rw [← e]
    exact h
theorem clock_polyTime
    (hconst : ∀ l : List Bool, PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) (fun _ : List Bool => l))
    (p : Polynomial ℕ) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (p.eval x.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := cpt_comp (cpt_pair hp hq) cpt_append
    have e : (fun x : List Bool => List.replicate (p.eval x.length) true ++
        List.replicate (q.eval x.length) true) =
        (fun x : List Bool => List.replicate ((p + q).eval x.length) true) := by
      funext x
      rw [Polynomial.eval_add, List.replicate_add]
    rw [← e]
    exact h
  | monomial n a =>
    have h := cpt_mul (hconst (List.replicate a true)) (pow_polyTime hconst n)
    have e : (fun x : List Bool => List.replicate ((List.replicate a true).length *
        (List.replicate (x.length ^ n) true).length) true) =
        (fun x : List Bool =>
          List.replicate ((Polynomial.monomial n a).eval x.length) true) := by
      funext x
      rw [List.length_replicate, List.length_replicate, Polynomial.eval_monomial]
    rw [← e]
    exact h
end Lib.Machines
end
section
theorem Lib.L055 : ∀ p : Polynomial ℕ,
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (p.eval x.length) true) :=
  fun p => Lib.Machines.clock_polyTime
    (fun l => Lib.Machines.constList_polyTime l) p
end
section
namespace Lib.Universal
inductive Instr
  | push (k : ℕ) (tbl : List ℕ) (next : ℕ)
  | pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | load (tbl : List ℕ) (next : ℕ)
  | branch (tbl : List ℕ) (next₁ next₂ : ℕ)
  | goto (tbl : List ℕ)
  | halt
  deriving DecidableEq, Repr
structure Cfg where
  pc : Option ℕ
  state : ℕ
  stk : List (List ℕ)
  deriving DecidableEq, Repr
def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1
def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | .push k tbl next => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | .pop k tbl w next =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | .peek k tbl w next => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | .load tbl next => ⟨some next, tbl.getD v 0, S⟩
  | .branch tbl next₁ next₂ => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | .goto tbl => ⟨some (tbl.getD v 0), v, S⟩
  | .halt => ⟨none, v, S⟩
def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk
structure Code where
  prog : List Instr
  nstk : ℕ
  pc₀ : ℕ
  state₀ : ℕ
  kin : ℕ
  kout : ℕ
  deriving DecidableEq, Repr
def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩
def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)
def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out
end Lib.Universal
end
section
namespace Lib.Universal
def un (n : ℕ) : List Bool := List.replicate n true
def pairB (a b : List Bool) : List Bool := un a.length ++ false :: (a ++ b)
def unpairB (s : List Bool) : List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b : List Bool) : unpairB (pairB a b) = (a, b) := by
  have h1 : (pairB a b).takeWhile id = un a.length := by
    simp [pairB, un]
  have h2 : (pairB a b).dropWhile id = false :: (a ++ b) := by
    simp [pairB, un]
  simp [unpairB, h1, h2, un]
end Lib.Universal
end
section
namespace Lib.Universal
open Turing
def symIn : Bool ⊕ Bool → ℕ
  | Sum.inl false => 0 | Sum.inl true => 1 | Sum.inr false => 2 | Sum.inr true => 3
def bitCode (b : Bool) : ℕ := if b then 1 else 0
def symOut : ℕ → Bool ⊕ Bool
  | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true
theorem symOut_symIn (x : Bool ⊕ Bool) : symOut (symIn x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl
theorem symIn_lt (x : Bool ⊕ Bool) : symIn x < 4 := by
  rcases x with (_ | _) | (_ | _) <;> simp [symIn]
theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]
theorem step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]
theorem iterate_step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) (t : ℕ) :
    (step P)^[t] c = c :=
  Function.iterate_fixed (step_of_pc_none P c h) t
theorem Code.outputsWithin_mono (c : Code) (input : List ℕ) {t t' : ℕ} (h : t ≤ t')
    (out : List ℕ) : c.outputsWithin input t out → c.outputsWithin input t' out := by
  intro ho
  have hrun : c.run input t' = c.run input t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ ho.1 s
  unfold Code.outputsWithin
  rw [hrun]
  exact ho
section Flatten
variable {K : Type} {Γ : K → Type} {Λ σ : Type}
def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]
theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)
def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p
theorem Placed.get {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : L[p]? = some q := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := subs_head q
  rw [ht]
  simp
theorem Placed.le {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : p + (subs q).length ≤ L.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega
theorem Placed.sub {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q r : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) (X Y : List (TM2.Stmt Γ Λ σ)) (hq : subs q = q :: (X ++ subs r ++ Y)) :
    Placed L (p + 1 + X.length) r := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  refine ⟨A ++ q :: X, Y ++ B, ?_, ?_⟩
  · rw [hq]; simp
  · simp; omega
theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.tail l₂.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2
theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {l₁ : List α} {y : β}
    (h : List.Forall₂ R l₁ [y]) : ∃ s, l₁ = [s] ∧ R s y := by
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩
theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩
end Flatten
structure Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) where
  M : Λ → TM2.Stmt Γ Λ σ
  nσ : ℕ
  nσ_pos : 0 < nσ
  num : σ → ℕ
  σof : ℕ → σ
  σof_num : ∀ v, σof (num v) = v
  num_lt : ∀ v, num v < nσ
  nK : ℕ
  numK : K → ℕ
  numK_lt : ∀ k, numK k < nK
  numK_inj : Function.Injective numK
  L : List (TM2.Stmt Γ Λ σ)
  start : Λ → ℕ
  placed_start : ∀ l, Placed L (start l) (M l)
  k₀ : K
  inSym : ℕ → Γ k₀
  k₁ : K
  outBit : Γ k₁ → ℕ
namespace Env
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)
def W : ℕ := 4 + E.nσ * E.L.length + 1
theorem W_pos : 0 < E.W := by unfold W; omega
def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none
def decode (k : K) (s : ℕ) : Option (Γ k) :=
  match E.decS s with
  | some ⟨k', y⟩ => if h : k' = k then some (h ▸ y) else none
  | none => none
theorem decode_of_decS {k : K} {s : ℕ} {y : Γ k} (h : E.decS s = some ⟨k, y⟩) :
    E.decode k s = some y := by
  simp [decode, h]
theorem decode_in {s : ℕ} (h : s < 4) : E.decode E.k₀ s = some (E.inSym s) :=
  E.decode_of_decS (by simp [decS, h])
theorem decode_push {p : ℕ} {k : K} {f : σ → Γ k} {r : TM2.Stmt Γ Λ σ}
    (h : E.L[p]? = some (.push k f r)) {a : ℕ} (ha : a < E.nσ) :
    E.decode k (4 + (a + E.nσ * p)) = some (f (E.σof a)) := by
  apply E.decode_of_decS
  unfold decS
  have e : 4 + (a + E.nσ * p) - 4 = a + E.nσ * p := by omega
  have h4 : ¬ (4 + (a + E.nσ * p) < 4) := by omega
  simp only [h4, ↓reduceIte]
  rw [e, Nat.add_mul_div_left _ _ E.nσ_pos, Nat.div_eq_of_lt ha, zero_add, h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
theorem decode_lt {k : K} {s : ℕ} {y : Γ k} (h : E.decode k s = some y) : s + 1 < E.W := by
  by_contra hc
  unfold W at hc
  have hd : E.decS s = none := by
    unfold decS
    have h1 : E.L.length ≤ (s - 4) / E.nσ := by
      rw [Nat.le_div_iff_mul_le E.nσ_pos, Nat.mul_comm]
      omega
    have h4 : ¬ (s < 4) := by omega
    simp only [h4, ↓reduceIte]
    rw [List.getElem?_eq_none h1]
  simp [decode, hd] at h
def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s
theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩
def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g
def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)
theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]
theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := by ring
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]
def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length
def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
  | .push k _ _ => .push (E.numK k) (E.tbl1 fun a => 4 + (a + E.nσ * p)) (p + 1)
  | .peek k f _ =>
    .peek (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .pop k f _ =>
    .pop (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .load f _ => .load (E.tbl1 fun a => E.num (f (E.σof a))) (p + 1)
  | .branch f q₁ _ =>
    .branch (E.tbl1 fun a => if f (E.σof a) then 1 else 0) (p + 1) (p + 1 + (subs q₁).length)
  | .goto f => .goto (E.tbl1 fun a => E.start (f (E.σof a)))
  | .halt => .branch [] E.L.length E.L.length
def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0
def P : List Instr :=
  E.L.mapIdx E.instrOf ++
    [.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
     .push (E.numK E.k₁) [0, 1] (E.L.length + 2),
     .halt]
theorem step_at {p : ℕ} {q : TM2.Stmt Γ Λ σ} (h : E.L[p]? = some q) (a : ℕ)
    (T : List (List ℕ)) : step E.P ⟨some p, a, T⟩ = exec (E.instrOf p q) a T := by
  have hp : p < E.L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have : E.P[p]? = some (E.instrOf p q) := by
    unfold P
    rw [List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx, h]
    rfl
  simp [step, this]
theorem step_fin (i : ℕ) (I : Instr)
    (h : [Instr.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
      Instr.push (E.numK E.k₁) [0, 1] (E.L.length + 2), Instr.halt][i]? = some I)
    (a : ℕ) (T : List (List ℕ)) : step E.P ⟨some (E.L.length + i), a, T⟩ = exec I a T := by
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]
def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
  T.length = E.nK ∧
    ∀ k, List.Forall₂ (fun s y => E.decode k s = some y) (T.getD (E.numK k) []) (S k)
variable {E}
theorem StkRel.set {T : List (List ℕ)} {S : ∀ k, List (Γ k)} (h : E.StkRel T S) (k : K)
    {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel (T.set (E.numK k) ns) (Function.update S k ys) := by
  refine ⟨by simp [h.1], fun k' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    have hlt : E.numK k' < T.length := by rw [h.1]; exact E.numK_lt k'
    simpa [List.getD_eq_getElem?_getD, hlt] using h2
  · have hne : E.numK k ≠ E.numK k' := fun e => hk (E.numK_inj e).symm
    rw [Function.update_of_ne hk]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne] using h.2 k'
theorem StkRel.init (k : K) {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel ((List.replicate E.nK []).set (E.numK k) ns)
      (Function.update (fun _ => []) k ys) := by
  refine StkRel.set ⟨by simp, fun k' => ?_⟩ k h2
  simp [List.getD_eq_getElem?_getD, E.numK_lt k']
variable (E)
theorem sim_stmt (q : TM2.Stmt Γ Λ σ) : ∀ (p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (T : List (List ℕ)), Placed E.L p q → E.StkRel T S →
    ∃ t ≤ (subs q).length, ∃ T', (step E.P)^[t] ⟨some p, E.num v, T⟩ =
        ⟨some (E.pcOf (TM2.stepAux q v S).l), E.num (TM2.stepAux q v S).var, T'⟩ ∧
      E.StkRel T' (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    have hd := E.decode_push hp.get (E.num_lt v)
    rw [E.σof_num] at hd
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) v (Function.update S k (f v :: S k)) _
      (hp.sub [] [] (by simp [subs])) (hr.set k (List.Forall₂.cons hd (hr.2 k)))
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v)] using h
  | peek k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) S T
      (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | pop k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    have htail : List.Forall₂ (fun s y => E.decode k s = some y)
        (T.getD (E.numK k) []).tail (S k).tail := by
      exact forall₂_tail (hr.2 k)
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) (Function.update S k (S k).tail) _
      (hp.sub [] [] (by simp [subs])) (hr.set k htail)
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | load a q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (a v) S T (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num] using h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    cases hf : f v
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₂ (p + 1 + (subs q₁).length) v S T
        (hp.sub (subs q₁) [] (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₁ (p + 1) v S T
        (hp.sub [] (subs q₂) (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
  | goto f =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, pcOf]
  | halt =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, pcOf]
def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
  X.pc = some (E.pcOf c.l) ∧ X.state = E.num c.var ∧ E.StkRel X.stk c.stk
theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
theorem sim_run : ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ) (X : Cfg),
    (flip bind (TM2.step E.M))^[n] (some c) = some c' → E.Rel c X →
    ∃ t ≤ E.L.length * n, E.Rel c' ((step E.P)^[t] X) := by
  intro n
  induction n with
  | zero =>
    intro c c' X h hr
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hr⟩
  | succ n ih =>
    intro c c' X h hr
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    obtain ⟨pc, a, T⟩ := X
    obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    subst h1 h2
    cases l with
    | none =>
      have : flip bind (TM2.step E.M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have : flip bind (TM2.step E.M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
          some (TM2.stepAux (E.M l) v S) := rfl
      rw [this] at h
      obtain ⟨t₁, ht₁, T', hs, hr'⟩ := E.sim_stmt (E.M l) (E.start l) v S T (E.placed_start l) h3
      have hle := (E.placed_start l).le
      obtain ⟨t₂, ht₂, hfin⟩ := ih _ c' ((step E.P)^[t₁] ⟨some (E.start l), E.num v, T⟩) h
        (by rw [hs]; exact ⟨rfl, rfl, hr'⟩)
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply]; exact hfin
theorem sim_fin (a : ℕ) (ha : a < E.nσ) (T : List (List ℕ)) (hT : T.length = E.nK) (s : ℕ)
    (y : Γ E.k₁) (hs : T.getD (E.numK E.k₁) [] = [s]) (hy : E.decode E.k₁ s = some y)
    (hb : E.outBit y ≤ 1) :
    ∃ T', (step E.P)^[3] ⟨some E.L.length, a, T⟩ = ⟨none, E.outBit y, T'⟩ ∧
      T'.getD (E.numK E.k₁) [] = [E.outBit y] := by
  have hlt : E.numK E.k₁ < T.length := by rw [hT]; exact E.numK_lt _
  have e1 := E.step_fin 0 _ rfl a T
  have e2 := E.step_fin 1 _ rfl
  have e3 := E.step_fin 2 _ rfl
  have hget : E.finTbl.getD (a * E.W + (s + 1)) 0 = E.outBit y := by
    unfold finTbl
    rw [List.getD_eq_getElem?_getD, E.tbl2_get _ ha (E.decode_lt hy)]
    simp [arg, hy]
  have hpush : [0, 1].getD (E.outBit y) 0 = E.outBit y := by
    generalize E.outBit y = c at hb
    interval_cases c <;> rfl
  refine ⟨(T.set (E.numK E.k₁) []).set (E.numK E.k₁) [E.outBit y], ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero, id, Nat.add_zero] at e1 ⊢
    rw [e1]
    simp only [exec, hs, topIndex, hget, List.tail_cons]
    rw [e2]
    simp only [exec, hpush]
    rw [e3]
    simp [exec, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getD_eq_getElem?_getD, hlt]
end Env
section Compile
variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin
noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin
noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten
theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)
noncomputable def envOf : Env tm.K tm.Γ tm.Λ tm.σ where
  M := tm.m
  nσ := @Fintype.card tm.σ tm.σFin
  nσ_pos := @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩
  num v := (σEquiv tm v).val
  σof n := if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState
  σof_num v := by simp
  num_lt v := (σEquiv tm v).isLt
  nK := @Fintype.card tm.K tm.kFin
  numK k := (kEquiv tm k).val
  numK_lt k := (kEquiv tm k).isLt
  numK_inj := fun a b h => (kEquiv tm).injective (Fin.ext h)
  L := flatList tm
  start l := Classical.choose (flatList_placed tm l)
  placed_start l := Classical.choose_spec (flatList_placed tm l)
  k₀ := tm.k₀
  inSym n := eIn.symm (symOut n)
  k₁ := tm.k₁
  outBit y := bitCode (eOut y)
theorem compile :
    ∃ (c : Code) (d : ℕ), ∀ (l : List (Bool ⊕ Bool)) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map symIn) (d * n + d) [bitCode b] := by
  let E := envOf tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩
  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y) (l.map symIn)
      (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have := E.decode_in (symIn_lt x)
    simpa [E, envOf, symOut_symIn] using this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map symIn)⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel
  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by simp [E, envOf]
  obtain ⟨T', hfin, hT'⟩ := E.sim_fin a (by rw [hst]; exact E.num_lt _) T hsr.1 s
    (eOut.invFun b) hs hy (by rw [hbit]; exact bitCode_le b)
  have hpc' : pc = some E.L.length := hpc
  subst hpc'
  rw [← hX, ← Function.iterate_add_apply, hbit] at hfin
  rw [hbit] at hT'
  refine Code.outputsWithin_mono _ _ (t := 3 + t) ?_ _ ?_
  · have : E.L.length * n ≤ (E.L.length + 3) * n := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold Code.outputsWithin Code.run Code.init
    simp only
    rw [hfin]
    exact ⟨rfl, hT'⟩
end Compile
end Lib.Universal
end
section
namespace Lib.Universal
def bflag (b : Bool) : List Bool := if b then [true] else []
@[simp] theorem un_zero : un 0 = [] := rfl
@[simp] theorem un_length (n : ℕ) : (un n).length = n := List.length_replicate
theorem un_succ (n : ℕ) : un (n + 1) = true :: un n := rfl
theorem un_inj {a b : ℕ} (h : un a = un b) : a = b := by
  have := congrArg List.length h
  simpa [un] using this
def hd (s : List Bool) : List Bool := s.takeWhile id
def dropN (s : List Bool) : List Bool := (s.dropWhile id).tail
def sel (f a b : List Bool) : List Bool := if f = [] then a else b
def mulU (u v : List Bool) : List Bool := un (u.length * v.length)
def spread (s : List Bool) : List Bool := s.flatMap fun b => if b then [true, false] else [false]
def blank (s : List Bool) : List Bool := s.map fun _ => false
theorem sel_append_left (f p a b : List Bool) : sel f (p ++ a) (p ++ b) = p ++ sel f a b := by
  unfold sel; split_ifs <;> rfl
theorem hd_length (s : List Bool) : (hd s).length ≤ s.length :=
  List.IsPrefix.length_le (List.takeWhile_prefix id)
theorem dropN_length (s : List Bool) : (dropN s).length ≤ s.length := by
  have h1 := List.IsSuffix.length_le (List.dropWhile_suffix (p := id) (l := s))
  simp only [dropN, List.length_tail]
  omega
theorem iter_length (g : List Bool → List Bool) (hg : ∀ s, (g s).length ≤ s.length) (k : ℕ) :
    ∀ s, (g^[k] s).length ≤ s.length := by
  induction k with
  | zero => intro s; exact le_rfl
  | succ k ih => intro s; rw [Function.iterate_succ_apply]; exact (ih _).trans (hg s)
theorem sel_length (f a b : List Bool) (N : ℕ) (ha : a.length ≤ N) (hb : b.length ≤ N) :
    (sel f a b).length ≤ N := by
  unfold sel; split_ifs <;> assumption
theorem unpairB_length (s : List Bool) :
    2 * (unpairB s).1.length + (unpairB s).2.length ≤ s.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := id) (l := s))
  simp only [List.length_append] at h
  simp only [unpairB, List.length_take, List.length_drop, List.length_tail]
  omega
theorem pairB_length (a b : List Bool) : (pairB a b).length = 2 * a.length + b.length + 1 := by
  simp [pairB]; omega
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private theorem fm_elim {A B C : Type} (φl : A → Option C) (φr : B → Option C) (x : List A)
    (w : List B) :
    (x.map Sum.inl ++ w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl ++ w.filterMap φr := by
  have h1 : ∀ x : List A, (x.map Sum.inl).filterMap (Sum.elim φl φr) = x.filterMap φl := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  have h2 : ∀ w : List B, (w.map Sum.inr).filterMap (Sum.elim φl φr) = w.filterMap φr := by
    intro w; induction w with
    | nil => rfl
    | cons a l ih => simp [List.filterMap_cons, ih]
  rw [List.filterMap_append, h1, h2]
private theorem fm_some {A C : Type} (g : A → C) (l : List A) :
    l.filterMap (fun a => some (g a)) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
private theorem fm_none {A C : Type} (l : List A) :
    l.filterMap (fun _ : A => (none : Option C)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp
theorem cpt_pairB :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pairB p.1 p.2) := by
  have hA : ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, p.1 ++ p.2)) := by
    refine twoPass_polyTime _ _ _
      (Sum.elim (fun b : Bool => some (Sum.inl b)) (fun _ : Bool => none))
      (Sum.elim (fun b : Bool => some (Sum.inr b)) (fun b : Bool => some (Sum.inr b))) ?_
    rintro ⟨x, w⟩
    simp only [encodePair]
    rw [fm_elim, fm_elim, fm_some, fm_some, fm_some, fm_none]
    simp
  have hU : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun a : List Bool => a.map (fun _ => true) ++ [false]) := by
    refine fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some true))
      (fun _ => some false) () ?_
    intro a
    induction a with
    | nil => rfl
    | cons b l ih =>
      simp only [fstRun, List.map_cons, List.cons_append, Option.toList_some] at ih ⊢
      rw [← ih]; rfl
  refine cpt_congr (cpt_comp (cpt_comp hA (cpt_first hU)) cpt_append) ?_
  rintro ⟨x, w⟩
  simp [pairB, un]
theorem cpt_ifEmpty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then p.2 else []) := by
  obtain ⟨c⟩ := constList_polyTime []
  have hI := Iter.iter_polyTime (fun _ : List Bool => ([] : List Bool)) c 0 (by simp)
  refine cpt_congr (cpt_comp cpt_swap hI) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp [Function.iterate_succ_apply']
theorem cpt_ifNonempty :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => if p.1 = [] then [] else p.2) := by
  have hneg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => if x = [] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (constList_polyTime [true])) cpt_ifEmpty
  refine cpt_congr (cpt_comp (cpt_first hneg) cpt_ifEmpty) ?_
  rintro ⟨x, w⟩
  cases x with
  | nil => simp
  | cons b l => simp
theorem cpt_bitFlag {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x : List Bool => x) (fun a => if f a then [true] else []) := by
  have h : ComputableInPolyTime Computability.encodeBool (fun x : List Bool => x)
      (fun b : Bool => if b then [true] else []) := by
    refine filterMap_polyTime _ _ _ (fun b : Bool => if b then some true else none) ?_
    intro b
    cases b <;> simp [Computability.encodeBool]
  exact cpt_comp hf h
private def encT (u : List Bool) : List Bool := u.flatMap (fun b => [true, b])
private def encF (v : List Bool) : List Bool := v.flatMap (fun b => [false, b])
private def twD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)
private theorem twD_run (l : List Bool) :
    fstRun twD (fun _ => none) false l = [] ∧
      fstRun twD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, twD, ih.1, ih.2]
private def e0D : Bool → Bool → Bool × Option Bool × Option Bool
  | false, true => (false, none, none)
  | false, false => (true, none, none)
  | true, b => (true, some false, some b)
private theorem e0D_run_true (l : List Bool) :
    fstRun2 e0D (fun _ => none) true l = encF l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun2, e0D, encF, ih]
private theorem e0D_run_false (l : List Bool) :
    fstRun2 e0D (fun _ => none) false l = encF (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, e0D, ih, e0D_run_true]
private def mkD : Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d, false), t => ((d || !t, true), some (t || !d))
  | (d, true), b => ((d, false), some b)
private def mk (l : List Bool) : List Bool := fstRun mkD (fun _ => none) (false, false) l
private theorem mkD_length (q : Bool × Bool) (l : List Bool) :
    (fstRun mkD (fun _ => none) q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => obtain ⟨d, ph⟩ := q; cases ph <;> simp [fstRun, mkD, ih]
private theorem mkD_done (v : List Bool) :
    fstRun mkD (fun _ => none) (true, false) (encF v) = encF v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, mkD, encF] at ih ⊢; exact ih
private theorem mkD_marked (u r : List Bool) :
    fstRun mkD (fun _ => none) (false, false) (encT u ++ r) =
      encT u ++ fstRun mkD (fun _ => none) (false, false) r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, mkD, encT] at ih ⊢; exact ih
private theorem mk_nil (u : List Bool) : mk (encT u ++ encF []) = encT u ++ encF [] := by
  unfold mk; rw [mkD_marked]; rfl
private theorem mk_cons (u : List Bool) (b : Bool) (v : List Bool) :
    mk (encT u ++ encF (b :: v)) = encT (u ++ [b]) ++ encF v := by
  unfold mk
  rw [mkD_marked]
  have h : fstRun mkD (fun _ => none) (false, false) (encF (b :: v)) =
      true :: b :: encF v := by
    have h' := mkD_done v
    simp [fstRun, mkD, encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]
private theorem mk_iter (k : ℕ) : ∀ u t : List Bool,
    mk^[k] (encT u ++ encF t) = encT (u ++ t.take k) ++ encF (t.drop k) := by
  induction k with
  | zero => intro u t; simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => rw [mk_nil, ih]; simp
    | cons b t => rw [mk_cons, ih]; simp
private def dcD : Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none, t => (some t, none)
  | some t, b => (none, some (if t then Sum.inl b else Sum.inr b))
private theorem dcD_F (v : List Bool) :
    fstRun dcD (fun _ => none) none (encF v) = v.map Sum.inr := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [fstRun, dcD, encF] at ih ⊢; exact ih
private theorem dcD_T (u r : List Bool) :
    fstRun dcD (fun _ => none) none (encT u ++ r) =
      u.map Sum.inl ++ fstRun dcD (fun _ => none) none r := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun, dcD, encT] at ih ⊢; exact ih
private def rawDec (l : List (Bool ⊕ Bool)) : List Bool × List Bool :=
  (l.filterMap Sum.getLeft?, l.filterMap Sum.getRight?)
private theorem rawDec_tagged (u v : List Bool) :
    rawDec (u.map Sum.inl ++ v.map Sum.inr) = (u, v) := by
  have h1 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  have h2 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h3 : ∀ x : List Bool, (x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = [] := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact ih
  have h4 : ∀ x : List Bool, (x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x := by
    intro x; induction x with
    | nil => rfl
    | cons a l ih => exact congrArg (a :: ·) ih
  simp only [rawDec, List.filterMap_append, h1, h2, h3, h4, List.append_nil, List.nil_append]
theorem cpt_unpairB :
    ComputableInPolyTime (fun x : List Bool => x) encodePair unpairB := by
  have hTw : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _ => none) true (fun s => (twD_run s).2.symm)
  have hE0 : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _ => none) false (fun s => (e0D_run_false s).symm)
  have hMk : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) mk :=
    fst_polyTime _ _ _ mkD (fun _ => none) (false, false) (fun _ => rfl)
  obtain ⟨cMk⟩ := hMk
  have hIt := Iter.iter_polyTime mk cMk 0 (fun y => by simp [mk, mkD_length])
  have hDc : ComputableInPolyTime (fun x : List Bool => x) (fun l : List (Bool ⊕ Bool) => l)
      (fun l : List Bool => fstRun dcD (fun _ => none) none l) :=
    fst_polyTime _ _ _ dcD (fun _ => none) none (fun _ => rfl)
  have hRaw : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) encodePair rawDec := by
    refine twoPass_polyTime _ _ _
      (fun s : Bool ⊕ Bool => (Sum.getLeft? s).map Sum.inl)
      (fun s : Bool ⊕ Bool => (Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec, encodePair, List.map_filterMap]
  refine cpt_congr (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h := mk_iter (s.takeWhile id).length [] (s.dropWhile id).tail
  have e : encT [] ++ encF (s.dropWhile id).tail = encF (s.dropWhile id).tail := rfl
  rw [e] at h
  simp only [h, List.nil_append]
  rw [dcD_T, dcD_F, rawDec_tagged]
  rfl
theorem cpt_iterB (g : List Bool → List Bool)
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y, m (g y) ≤ m y) (hgl : ∀ y, (g y).length ≤ y.length + m y)
    (ha : ∀ y, m y ≤ a * y.length + a) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => g^[(unpairB s).2.length] (unpairB s).1) := by
  obtain ⟨c⟩ := hg
  exact cpt_comp cpt_unpairB (Iter.iter_polyTime_measure g c m a hm hgl ha)
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h
private def hdD : Bool → Bool → Bool × Option Bool
  | true, true => (true, some true)
  | _, _ => (false, none)
private theorem hdD_run (l : List Bool) :
    fstRun hdD (fun _ => none) false l = [] ∧
      fstRun hdD (fun _ => none) true l = l.takeWhile id := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons b l ih => cases b <;> simp [fstRun, hdD, ih.1, ih.2]
theorem cpt_hd :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) hd :=
  fst_polyTime _ _ _ hdD (fun _ => none) true (fun s => (hdD_run s).2.symm)
private def dnD : Bool → Bool → Bool × Option Bool
  | false, true => (false, none)
  | false, false => (true, none)
  | true, b => (true, some b)
private theorem dnD_true (l : List Bool) : fstRun dnD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, dnD, ih]
private theorem dnD_false (l : List Bool) :
    fstRun dnD (fun _ => none) false l = (l.dropWhile id).tail := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun, dnD, ih, dnD_true]
theorem cpt_dropN :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) dropN :=
  fst_polyTime _ _ _ dnD (fun _ => none) false (fun s => (dnD_false s).symm)
private def tlD : Bool → Bool → Bool × Option Bool
  | false, _ => (true, none)
  | true, b => (true, some b)
private theorem tlD_true (l : List Bool) : fstRun tlD (fun _ => none) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, tlD, ih]
private theorem tlD_false (l : List Bool) : fstRun tlD (fun _ => none) false l = l.tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [fstRun, tlD, tlD_true]
theorem cpt_tail :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => s.tail) :=
  fst_polyTime _ _ _ tlD (fun _ => none) false (fun s => (tlD_false s).symm)
private theorem blank_run (l : List Bool) :
    fstRun (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) () l = blank l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, blank] at ih ⊢; exact ih
theorem cpt_blank :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) blank :=
  fst_polyTime _ _ _ (fun (_ : Unit) (_ : Bool) => ((), some false)) (fun _ => none) ()
    (fun s => (blank_run s).symm)
private def spD : Unit → Bool → Unit × Option Bool × Option Bool
  | _, true => ((), some true, some false)
  | _, false => ((), some false, none)
private theorem spD_run (l : List Bool) : fstRun2 spD (fun _ => none) () l = spread l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [fstRun2, spD, spread] at ih ⊢ <;> exact ih
theorem cpt_spread :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) spread :=
  fst2_polyTime _ _ _ spD (fun _ => none) () (fun s => (spD_run s).symm)
theorem cpt_const (l : List Bool) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun _ : List Bool => l) :=
  constList_polyTime l
theorem cpt_mulU :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => mulU p.1 p.2) :=
  cptc mul_polyTime (fun _ => rfl)
theorem cpt_unpairB1 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).1) :=
  cptc (cpt_comp cpt_unpairB cpt_fst) (fun _ => rfl)
theorem cpt_unpairB2 :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => (unpairB s).2) :=
  cptc (cpt_comp cpt_unpairB cpt_snd) (fun _ => rfl)
theorem cpt_app2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => u s ++ v s) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_append) (fun _ => rfl)
theorem cpt_pairB2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_pairB) (fun _ => rfl)
theorem cpt_mulU2 {u v : List Bool → List Bool}
    (hu : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) u)
    (hv : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) v) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => mulU (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) cpt_mulU) (fun _ => rfl)
theorem cpt_sel {f a b : List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f)
    (ha : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) a)
    (hb : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) b) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => sel (f s) (a s) (b s)) := by
  have h1 := cpt_comp (cpt_pair hf ha) cpt_ifEmpty
  have h2 := cpt_comp (cpt_pair hf hb) cpt_ifNonempty
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h : f s = [] <;> simp [sel, h]
theorem cpt_iterLen {g cnt arg : List Bool → List Bool}
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (hgl : ∀ s, (g s).length ≤ s.length)
    (hcnt : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) cnt)
    (harg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) arg) :
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  have hI : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c 0 (fun y => by simpa using hgl y)
  exact cptc (cpt_comp (cpt_pair harg hcnt) hI) (fun _ => rfl)
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
private theorem cptE_mini {f f' : List Bool → List Bool} (h : Lib.CPTs f) (e : ∀ a, f a = f' a) : Lib.CPTs f' := by
  obtain rfl : f = f' := funext e; exact h
theorem cpt_hd1 {f : List Bool → List Bool} (hf : Lib.CPTs f) : Lib.CPTs (fun y => hd (f y)) :=
  cpt_comp hf cpt_hd
theorem cpt_dropN1 {f : List Bool → List Bool} (hf : Lib.CPTs f) : Lib.CPTs (fun y => dropN (f y)) :=
  cpt_comp hf cpt_dropN
theorem cpt_tail1 {f : List Bool → List Bool} (hf : Lib.CPTs f) : Lib.CPTs (fun y => (f y).tail) :=
  cpt_comp hf cpt_tail
theorem cpt_unpairB1_1 {f : List Bool → List Bool} (hf : Lib.CPTs f) :
    Lib.CPTs (fun y => (unpairB (f y)).1) := cpt_comp (g := fun s => (unpairB s).1) hf cpt_unpairB1
theorem cpt_unpairB2_1 {f : List Bool → List Bool} (hf : Lib.CPTs f) :
    Lib.CPTs (fun y => (unpairB (f y)).2) := cpt_comp (g := fun s => (unpairB s).2) hf cpt_unpairB2
theorem cpt_cons1 (b : Bool) {f : List Bool → List Bool} (hf : Lib.CPTs f) :
    Lib.CPTs (fun y => b :: f y) :=
  cptE_mini (cpt_app2 (cpt_const [b]) hf) (fun _ => rfl)
theorem cpt_iterGrow {g cnt arg : List Bool → List Bool} (hg : Lib.CPTs g) (k : ℕ)
    (hgl : ∀ y, (g y).length ≤ y.length + k) (hcnt : Lib.CPTs cnt) (harg : Lib.CPTs arg) :
    Lib.CPTs (fun s => g^[(cnt s).length] (arg s)) := by
  obtain ⟨c⟩ := hg
  exact cptE_mini (cpt_comp (cpt_pair harg hcnt) (Iter.iter_polyTime g c k hgl)) (fun _ => rfl)
end Lib.Universal
end
section
namespace Lib.Extra
open PEqualNP.Library Lib.Machines Lib.Universal
def tk (p w : List Bool) : List Bool := (unpairB (mulU p [true] ++ false :: w)).1
theorem tk_eq (p w : List Bool) : tk p w = w.take p.length := by
  have h1 : (mulU p [true] ++ false :: w).takeWhile id = un p.length := by
    simp [mulU, un]
  have h2 : (mulU p [true] ++ false :: w).dropWhile id = false :: w := by
    simp [mulU, un]
  simp [tk, unpairB, h1, h2, un]
theorem tk_length (p w : List Bool) : (tk p w).length ≤ p.length := by
  rw [tk_eq, List.length_take]
  exact Nat.min_le_left _ _
theorem cpt_tk {p w : List Bool → List Bool} (hp : Lib.CPTs p) (hw : Lib.CPTs w) :
    Lib.CPTs (fun s => tk (p s) (w s)) :=
  cpt_unpairB1_1 (cpt_app2 (cpt_mulU2 hp (cpt_const [true])) (cpt_cons1 false hw))
theorem neS_true (l : List Bool) :
    fstRun (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool))) (fun q => some q) true l = [true] := by
  induction l with | nil => rfl | cons b l ih => simp [fstRun, ih]
theorem cpt_neS :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun l : List Bool => !l.isEmpty) :=
  fst_polyTime _ _ _ (fun (_ : Bool) (_ : Bool) => (true, (none : Option Bool)))
    (fun q => some q) false (fun l => by
      cases l with | nil => rfl | cons b l => simp [fstRun, neS_true, Computability.encodeBool])
end Lib.Extra
end
section
open PEqualNP.Library PEqualNP.Search Lib.Machines Lib.Universal Lib.Extra
abbrev CPTs (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f
lemma cpt_ext {f g : List Bool → List Bool} (hf : CPTs f) (h : ∀ s, f s = g s) : CPTs g := by
  obtain rfl : f = g := funext h
  exact hf
def toUnary (s : List Bool) : List Bool := un s.length
lemma cpt_toUnary : CPTs toUnary := by
  refine fst_polyTime (Q := Unit) _ _ toUnary
    (fun _ _ => ((), some true)) (fun _ => none) () (fun s => ?_)
  induction s with
  | nil => rfl
  | cons _ l ih =>
    change true :: toUnary l = true :: fstRun
      (fun _ _ => ((), some true)) (fun _ => none) () l
    rw [ih]
lemma cpt_toUnary1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun s => toUnary (f s)) :=
  cpt_comp hf cpt_toUnary
def hasFalse (s : List Bool) : List Bool :=
  bflag (decide (false ∈ s))
lemma fstRun_hasFalse (q : Bool) (s : List Bool) :
    fstRun (fun (st : Bool) (b : Bool) => (st || !b, none))
      (fun st => if st then some true else none) q s =
    bflag (q || decide (false ∈ s)) := by
  induction s generalizing q with
  | nil =>
    cases q <;> rfl
  | cons b l ih =>
    simp only [fstRun, ih]
    cases q <;> cases b <;> simp [bflag]
lemma cpt_hasFalse : CPTs hasFalse :=
  fst_polyTime (Q := Bool) _ _ hasFalse
    (fun st b => (st || !b, none)) (fun st => if st then some true else none) false
    (fun s => by simpa [hasFalse] using (fstRun_hasFalse false s).symm)
lemma cpt_hasFalse1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun s => hasFalse (f s)) :=
  cpt_comp hf cpt_hasFalse
def andF (a b : List Bool) : List Bool :=
  sel a [] (sel b [] [true])
def orF (a b : List Bool) : List Bool :=
  sel a (sel b [] [true]) [true]
def notF (a : List Bool) : List Bool :=
  sel a [true] []
def xorF (a b : List Bool) : List Bool :=
  sel a
    (sel b [] [true])
    (sel b [true] [])
def eqF (a b : List Bool) : List Bool :=
  bflag (decide (a = b))
def leU (u v : List Bool) : List Bool :=
  eqF (tk u v) u
def ltU (u v : List Bool) : List Bool := leU (true :: u) v
def dropK (k s : List Bool) : List Bool := List.tail^[k.length] s
def getBit (idx bits : List Bool) : List Bool :=
  hd
    (tk [true] (dropK idx bits))
def parityRun : Bool → List Bool → Bool
  | q, [] => q
  | q, b :: l => parityRun (xor q b) l
def parityF (s : List Bool) : List Bool :=
  bflag (parityRun false s)
lemma andF_bflag (a b : Bool) :
    andF (bflag a)
         (bflag b) =
    bflag (a && b) := by
  cases a <;> cases b <;> rfl
lemma orF_bflag (a b : Bool) :
    orF (bflag a)
        (bflag b) =
    bflag (a || b) := by
  cases a <;> cases b <;> rfl
lemma notF_bflag (a : Bool) :
    notF (bflag a) =
    bflag (!a) := by
  cases a <;> rfl
lemma xorF_bflag (a b : Bool) :
    xorF (bflag a)
         (bflag b) =
    bflag (xor a b) := by
  cases a <;> cases b <;> rfl
lemma leU_un (a b : ℕ) :
    leU (un a) (un b) =
    bflag (decide (a ≤ b)) := by
  unfold leU eqF
  rw [tk_eq, un_length]
  simp only [un, List.take_replicate]
  congr 1
  simp only [decide_eq_decide]
  constructor
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro h
    rw [Nat.min_eq_left h]
lemma ltU_un (a b : ℕ) :
    ltU (un a) (un b) =
    bflag (decide (a < b)) := by
  unfold ltU
  rw [← un_succ, leU_un]
  congr 1
lemma tail_iter_eq_drop (k : ℕ) (s : List Bool) : List.tail^[k] s = s.drop k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases s with
    | nil => simp
    | cons a l => simp
lemma dropK_eq (k s : List Bool) : dropK k s = s.drop k.length := tail_iter_eq_drop k.length s
lemma getBit_eq (idx bits : List Bool) :
    getBit idx bits = bflag (bits.getD idx.length false) := by
  unfold getBit
  rw [tk_eq, dropK_eq]
  simp only [List.length_singleton]
  by_cases h : idx.length < bits.length
  · have hdrop : bits.drop idx.length = bits[idx.length] :: bits.drop (idx.length + 1) :=
      List.drop_eq_getElem_cons h
    rw [hdrop, List.take_succ_cons, List.take_zero]
    rw [List.getD_eq_getElem _ _ h]
    cases bits[idx.length] <;> rfl
  · have hge : bits.length ≤ idx.length := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.take_nil, List.getD_eq_default _ _ hge]
    rfl
lemma cpt_andF {u v : List Bool → List Bool} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => andF (u s) (v s)) :=
  cpt_sel hu (cpt_const [])
    (cpt_sel hv (cpt_const [])
      (cpt_const [true]))
lemma cpt_orF {u v : List Bool → List Bool} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => orF (u s) (v s)) :=
  cpt_sel hu
    (cpt_sel hv (cpt_const [])
      (cpt_const [true]))
    (cpt_const [true])
lemma cpt_notF {u : List Bool → List Bool} (hu : CPTs u) : CPTs (fun s => notF (u s)) :=
  cpt_sel hu (cpt_const [true])
    (cpt_const [])
lemma cpt_xorF {u v : List Bool → List Bool} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => xorF (u s) (v s)) :=
  cpt_sel hu
    (cpt_sel hv (cpt_const [])
      (cpt_const [true]))
    (cpt_sel hv (cpt_const [true])
      (cpt_const []))
def headTrueF (s : List Bool) : List Bool :=
  Lib.Machines.fstRun (fun (q : Bool) (b : Bool) => (true, if !q && b then some true else none))
    (fun _ => none) false s
def headFalseF (s : List Bool) : List Bool :=
  Lib.Machines.fstRun (fun (q : Bool) (b : Bool) => (true, if !q && !b then some true else none))
    (fun _ => none) false s
lemma fstRun_headTrue_true (l : List Bool) :
    Lib.Machines.fstRun (fun (q : Bool) (b : Bool) => (true, if !q && b then some true else none))
      (fun _ => none) true l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => dsimp only [Lib.Machines.fstRun]; exact ih
lemma fstRun_headFalse_true (l : List Bool) :
    Lib.Machines.fstRun (fun (q : Bool) (b : Bool) => (true, if !q && !b then some true else none))
      (fun _ => none) true l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => dsimp only [Lib.Machines.fstRun]; exact ih
lemma headTrueF_eq (s : List Bool) : headTrueF s = bflag (decide (s.head? = some true)) := by
  cases s with
  | nil => rfl
  | cons b l =>
    cases b
    · dsimp only [headTrueF, Lib.Machines.fstRun, bflag]; exact fstRun_headTrue_true l
    · dsimp only [headTrueF, Lib.Machines.fstRun, bflag]; exact congrArg (true :: ·) (fstRun_headTrue_true l)
lemma headFalseF_eq (s : List Bool) : headFalseF s = bflag (decide (s.head? = some false)) := by
  cases s with
  | nil => rfl
  | cons b l =>
    cases b
    · dsimp only [headFalseF, Lib.Machines.fstRun, bflag]; exact congrArg (true :: ·) (fstRun_headFalse_true l)
    · dsimp only [headFalseF, Lib.Machines.fstRun, bflag]; exact fstRun_headFalse_true l
lemma cpt_headTrueF : CPTs headTrueF :=
  Lib.Machines.fst_polyTime (Q := Bool) _ _ headTrueF _ _ false (fun _ => rfl)
lemma cpt_headFalseF : CPTs headFalseF :=
  Lib.Machines.fst_polyTime (Q := Bool) _ _ headFalseF _ _ false (fun _ => rfl)
def eqStep (y : List Bool) : List Bool :=
  let ab := (unpairB y).1
  let bad := (unpairB y).2
  let a := (unpairB ab).1
  let b := (unpairB ab).2
  let same := orF (andF (notF a) (notF b))
    (orF (andF (headTrueF a) (headTrueF b)) (andF (headFalseF a) (headFalseF b)))
  pairB (pairB a.tail b.tail) (sel same (true :: bad) bad)
lemma eqStep_length (y : List Bool) : (eqStep y).length ≤ y.length + 4 := by
  have h1 := unpairB_length y
  have h2 := unpairB_length (unpairB y).1
  unfold eqStep
  have hs := sel_length
    (orF (andF (notF (unpairB (unpairB y).1).1) (notF (unpairB (unpairB y).1).2))
      (orF (andF (headTrueF (unpairB (unpairB y).1).1) (headTrueF (unpairB (unpairB y).1).2))
        (andF (headFalseF (unpairB (unpairB y).1).1) (headFalseF (unpairB (unpairB y).1).2))))
    (true :: (unpairB y).2) (unpairB y).2 ((unpairB y).2.length + 1)
    (by simp) (by omega)
  have ht1 : (unpairB (unpairB y).1).1.tail.length ≤ (unpairB (unpairB y).1).1.length := by simp
  have ht2 : (unpairB (unpairB y).1).2.tail.length ≤ (unpairB (unpairB y).1).2.length := by simp
  rw [pairB_length, pairB_length]
  omega
lemma cpt_eqStep : CPTs eqStep := by
  have hab := cpt_unpairB1
  have hbad := cpt_unpairB2
  have ha := cpt_unpairB1_1 hab
  have hb := cpt_unpairB2_1 hab
  have hsame := cpt_orF (cpt_andF (cpt_notF ha) (cpt_notF hb))
    (cpt_orF (cpt_andF (cpt_comp ha cpt_headTrueF) (cpt_comp hb cpt_headTrueF))
      (cpt_andF (cpt_comp ha cpt_headFalseF) (cpt_comp hb cpt_headFalseF)))
  exact cpt_pairB2 (cpt_pairB2 (cpt_tail1 ha) (cpt_tail1 hb))
    (cpt_sel hsame (cpt_cons1 true hbad) hbad)
lemma eqStep_pair (a b bad : List Bool) :
    eqStep (pairB (pairB a b) bad) =
      pairB (pairB a.tail b.tail) (if a.head? = b.head? then bad else true :: bad) := by
  unfold eqStep
  simp only [unpairB_pairB, headTrueF_eq, headFalseF_eq]
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => cases y <;> rfl
  | cons x xs =>
    cases b with
    | nil => cases x <;> rfl
    | cons y ys => cases x <;> cases y <;> rfl
lemma eqStep_iter (k : ℕ) : ∀ a b bad : List Bool, ∃ bad' : List Bool,
    eqStep^[k] (pairB (pairB a b) bad) = pairB (pairB (a.drop k) (b.drop k)) bad' ∧
      (bad' = [] ↔ bad = [] ∧ ∀ j < k, (a.drop j).head? = (b.drop j).head?) := by
  induction k with
  | zero => intro a b bad; exact ⟨bad, rfl, by simp⟩
  | succ k ih =>
    intro a b bad
    obtain ⟨bad', h1, h2⟩ := ih a.tail b.tail (if a.head? = b.head? then bad else true :: bad)
    have hd1 : a.tail.drop k = a.drop (k + 1) := by cases a <;> simp
    have hd2 : b.tail.drop k = b.drop (k + 1) := by cases b <;> simp
    refine ⟨bad', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, eqStep_pair, h1, hd1, hd2]
    · rw [h2]
      have hiff : (if a.head? = b.head? then bad else true :: bad) = [] ↔ bad = [] ∧ a.head? = b.head? := by
        split_ifs with h <;> simp [h]
      rw [hiff]
      constructor
      · rintro ⟨⟨hb, h0⟩, hrest⟩
        refine ⟨hb, fun j hj => ?_⟩
        cases j with
        | zero => simpa using h0
        | succ j' =>
          have h' := hrest j' (by omega)
          have ha : a.tail.drop j' = a.drop (j' + 1) := by cases a <;> simp
          have hb' : b.tail.drop j' = b.drop (j' + 1) := by cases b <;> simp
          rwa [ha, hb'] at h'
      · rintro ⟨hb, hall⟩
        refine ⟨⟨hb, by simpa using hall 0 (by omega)⟩, fun j hj => ?_⟩
        have h' := hall (j + 1) (by omega)
        have ha : a.tail.drop j = a.drop (j + 1) := by cases a <;> simp
        have hb' : b.tail.drop j = b.drop (j + 1) := by cases b <;> simp
        rwa [ha, hb']
lemma list_eq_of_drop_head (a b : List Bool)
    (h : ∀ j < (a ++ b).length + 1, (a.drop j).head? = (b.drop j).head?) : a = b := by
  induction a generalizing b with
  | nil =>
    have h0 := h 0 (by simp)
    cases b with | nil => rfl | cons y ys => simp at h0
  | cons x xs ih =>
    have h0 := h 0 (by simp)
    cases b with
    | nil => simp at h0
    | cons y ys =>
      simp only [List.drop_zero, List.head?_cons, Option.some.injEq] at h0
      subst h0
      congr 1
      apply ih ys
      intro j hj
      have := h (j + 1) (by simp at hj ⊢; omega)
      simpa using this
lemma cpt_eqF' {u v : List Bool → List Bool} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => eqF (u s) (v s)) := by
  have hit := cpt_iterGrow cpt_eqStep 4 eqStep_length
    (cpt_cons1 true (cpt_app2 hu hv))
    (cpt_pairB2 (cpt_pairB2 hu hv) (cpt_const []))
  refine cpt_ext (cpt_notF (cpt_unpairB2_1 hit)) (fun s => ?_)
  obtain ⟨bad', h1, h2⟩ := eqStep_iter (true :: (u s ++ v s)).length (u s) (v s) []
  rw [h1, unpairB_pairB]
  unfold notF sel eqF bflag
  by_cases hbad : bad' = []
  · simp only [hbad, ↓reduceIte]
    have hall := (h2.mp hbad).2
    have heq : u s = v s := list_eq_of_drop_head (u s) (v s) (by simpa using hall)
    simp [heq]
  · simp only [hbad, ↓reduceIte]
    have hne : u s ≠ v s := by
      intro heq; apply hbad; rw [h2]; exact ⟨rfl, fun j _ => by rw [heq]⟩
    simp [hne]
lemma cpt_leU {u v : List Bool → List Bool} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => leU (u s) (v s)) :=
  cpt_eqF' (cpt_tk hu hv) hu
lemma cpt_ltU {u v : List Bool → List Bool} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => ltU (u s) (v s)) :=
  cpt_leU (cpt_cons1 true hu) hv
lemma cpt_dropK {k u : List Bool → List Bool} (hk : CPTs k) (hu : CPTs u) :
    CPTs (fun s => dropK (k s) (u s)) :=
  cpt_iterLen cpt_tail
    (fun s => by cases s <;> simp) hk hu
lemma cpt_getBit {idx bits : List Bool → List Bool} (hi : CPTs idx) (hb : CPTs bits) :
    CPTs (fun s => getBit (idx s) (bits s)) :=
  cpt_hd1
    (cpt_tk
      (cpt_const [true]) (cpt_dropK hi hb))
lemma fstRun_parity (q : Bool) (s : List Bool) :
    fstRun (fun (st : Bool) (b : Bool) => (xor st b, none))
      (fun st => if st then some true else none) q s =
    bflag (parityRun q s) := by
  induction s generalizing q with
  | nil => cases q <;> rfl
  | cons b l ih =>
    dsimp only [fstRun, parityRun]
    exact ih (xor q b)
lemma cpt_parityF : CPTs parityF :=
  fst_polyTime (Q := Bool) _ _ parityF
    (fun st b => (xor st b, none)) (fun st => if st then some true else none) false
    (fun s => (fstRun_parity false s).symm)
lemma cpt_parityF1 {f : List Bool → List Bool} (hf : CPTs f) : CPTs (fun s => parityF (f s)) :=
  cpt_comp hf cpt_parityF
lemma parityRun_append (q : Bool) (l₁ l₂ : List Bool) :
    parityRun q (l₁ ++ l₂) = parityRun (parityRun q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons b l ih => simp [parityRun, ih]
lemma parityRun_xor (q : Bool) (l : List Bool) :
    parityRun q l = xor q (parityRun false l) := by
  induction l generalizing q with
  | nil => cases q <;> rfl
  | cons b l ih =>
    simp only [parityRun]
    rw [ih (xor q b), Bool.false_xor, ih b]
    cases q <;> cases b <;> cases parityRun false l <;> rfl
lemma flatMap_range_eq_nil_iff (N : ℕ) (f : ℕ → List Bool) :
    ((List.range N).flatMap f = []) ↔ ∀ i < N, f i = [] := by
  simp only [List.flatMap_eq_nil_iff, List.mem_range]
lemma andF_true_true : andF [true] [true] = [true] := rfl
lemma notF_eq_true_of_ne_nil {a : List Bool} (h : notF a ≠ []) : notF a = [true] := by
  cases a <;> simp [notF, sel] at h ⊢
lemma andF_ne_nil_iff (a b : List Bool) :
    andF a b ≠ [] ↔ a ≠ [] ∧ b ≠ [] := by
  cases a <;> cases b <;> simp [andF, sel]
lemma andF_eq_true_iff (a b : List Bool) :
    andF a b = [true] ↔ a ≠ [] ∧ b ≠ [] := by
  cases a <;> cases b <;> simp [andF, sel]
lemma bflag_ne_nil_iff (b : Bool) :
    bflag b ≠ [] ↔ b = true := by
  cases b <;> simp [bflag]
lemma hd_eq_un_length (s : List Bool) :
    hd s =
      un (hd s).length := by
  unfold hd un
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, fun x hx => List.mem_takeWhile_imp hx⟩
lemma un_append_un (a b : ℕ) :
    un a ++ un b =
      un (a + b) := by
  unfold un
  rw [List.replicate_add]
end
namespace V3
open PEqualNP.Library Lib.Machines Lib.Universal Lib.Extra

def pC (y : List Bool) : List Bool := (unpairB y).1
def pR1 (y : List Bool) : List Bool := (unpairB y).2
def pX (y : List Bool) : List Bool := (unpairB (pR1 y)).1
def pR2 (y : List Bool) : List Bool := (unpairB (pR1 y)).2
def pI (y : List Bool) : List Bool := (unpairB (pR2 y)).1
def pR3 (y : List Bool) : List Bool := (unpairB (pR2 y)).2
def pJ (y : List Bool) : List Bool := (unpairB (pR3 y)).1
def pF (y : List Bool) : List Bool := (unpairB (pR3 y)).2
def pN (y : List Bool) : List Bool := (unpairB (pC y)).1
def pAB (y : List Bool) : List Bool := (unpairB (pC y)).2
def pA (y : List Bool) : List Bool := (unpairB (pAB y)).1
def pB (y : List Bool) : List Bool := (unpairB (pAB y)).2

theorem cpt_pC : CPTs pC := cpt_unpairB1_1 (f := fun y => y) cpt_id
theorem cpt_pR1 : CPTs pR1 := cpt_unpairB2_1 (f := fun y => y) cpt_id
theorem cpt_pX : CPTs pX := cpt_unpairB1_1 (f := pR1) cpt_pR1
theorem cpt_pR2 : CPTs pR2 := cpt_unpairB2_1 (f := pR1) cpt_pR1
theorem cpt_pI : CPTs pI := cpt_unpairB1_1 (f := pR2) cpt_pR2
theorem cpt_pR3 : CPTs pR3 := cpt_unpairB2_1 (f := pR2) cpt_pR2
theorem cpt_pJ : CPTs pJ := cpt_unpairB1_1 (f := pR3) cpt_pR3
theorem cpt_pF : CPTs pF := cpt_unpairB2_1 (f := pR3) cpt_pR3
theorem cpt_pN : CPTs pN := cpt_unpairB1_1 (f := pC) cpt_pC
theorem cpt_pAB : CPTs pAB := cpt_unpairB2_1 (f := pC) cpt_pC
theorem cpt_pA : CPTs pA := cpt_unpairB1_1 (f := pAB) cpt_pAB
theorem cpt_pB : CPTs pB := cpt_unpairB2_1 (f := pAB) cpt_pAB

def sameF (A B I J : List Bool) : List Bool :=
  andF (notF (xorF (getBit I A) (getBit J A)))
    (orF (getBit I A) (notF (xorF (getBit I B) (getBit J B))))

def wr (y : List Bool) : List Bool := eqF (true :: pJ y) (toUnary (pN y))

def stepV (y : List Bool) : List Bool :=
  pairB (pC y) (pairB (pX y).tail (pairB (sel (wr y) (pI y) (true :: pI y))
    (pairB (sel (wr y) (true :: pJ y) [])
      (orF (pF y) (andF (getBit [] (pX y)) (sameF (pA y) (pB y) (pI y) (pJ y)))))))

theorem cpt_stepV : CPTs stepV := by
  have hwr : CPTs wr := cpt_eqF' (cpt_cons1 true cpt_pJ) (cpt_toUnary1 cpt_pN)
  have hs : CPTs (fun y => sameF (pA y) (pB y) (pI y) (pJ y)) :=
    cpt_andF (cpt_notF (cpt_xorF (cpt_getBit cpt_pI cpt_pA) (cpt_getBit cpt_pJ cpt_pA)))
      (cpt_orF (cpt_getBit cpt_pI cpt_pA)
        (cpt_notF (cpt_xorF (cpt_getBit cpt_pI cpt_pB) (cpt_getBit cpt_pJ cpt_pB))))
  exact cpt_pairB2 cpt_pC (cpt_pairB2 (cpt_tail1 cpt_pX)
    (cpt_pairB2 (cpt_sel hwr cpt_pI (cpt_cons1 true cpt_pI))
      (cpt_pairB2 (cpt_sel hwr (cpt_cons1 true cpt_pJ) (cpt_const []))
        (cpt_orF cpt_pF (cpt_andF (cpt_getBit (cpt_const []) cpt_pX) hs)))))

theorem sel_le (f a b : List Bool) (k : ℕ) (ha : a.length ≤ k) (hb : b.length ≤ k) :
    (sel f a b).length ≤ k := by
  unfold sel
  split
  · exact ha
  · exact hb

theorem orF_len (a b : List Bool) : (orF a b).length ≤ 1 := by
  unfold orF sel
  split_ifs <;> simp

theorem stepV_length (y : List Bool) : (stepV y).length ≤ y.length + 10 := by
  have h1 : 2 * (pC y).length + (pR1 y).length ≤ y.length := unpairB_length y
  have h2 : 2 * (pX y).length + (pR2 y).length ≤ (pR1 y).length := unpairB_length (pR1 y)
  have h3 : 2 * (pI y).length + (pR3 y).length ≤ (pR2 y).length := unpairB_length (pR2 y)
  have h4 : 2 * (pJ y).length + (pF y).length ≤ (pR3 y).length := unpairB_length (pR3 y)
  have hs1 : (sel (wr y) (pI y) (true :: pI y)).length ≤ (pI y).length + 1 :=
    sel_le _ _ _ _ (by omega) (by simp)
  have hs2 : (sel (wr y) (true :: pJ y) []).length ≤ (pJ y).length + 1 :=
    sel_le _ _ _ _ (by simp) (by simp)
  have ho := orF_len (pF y) (andF (getBit [] (pX y)) (sameF (pA y) (pB y) (pI y) (pJ y)))
  have ht : (pX y).tail.length ≤ (pX y).length := by simp
  unfold stepV
  simp only [pairB_length]
  omega

def initV (s : List Bool) : List Bool :=
  pairB (unpairB s).2 (pairB (unpairB s).1 (pairB [] (pairB [] [])))

def flagV (s : List Bool) : List Bool :=
  andF (eqF (mulU (unpairB (unpairB s).2).1 (unpairB (unpairB s).2).1) (toUnary (unpairB s).1))
    (notF (pF (stepV^[(unpairB s).1.length] (initV s))))

theorem cpt_flagV : CPTs flagV := by
  have h1 : CPTs (fun s => (unpairB s).1) := cpt_unpairB1_1 (f := fun y => y) cpt_id
  have h2 : CPTs (fun s => (unpairB s).2) := cpt_unpairB2_1 (f := fun y => y) cpt_id
  have hN : CPTs (fun s => (unpairB (unpairB s).2).1) :=
    cpt_unpairB1_1 (f := fun s => (unpairB s).2) h2
  have hinit : CPTs initV := cpt_pairB2 h2 (cpt_pairB2 h1
    (cpt_pairB2 (cpt_const []) (cpt_pairB2 (cpt_const []) (cpt_const []))))
  have hrun : CPTs (fun s => stepV^[(unpairB s).1.length] (initV s)) :=
    cpt_iterGrow cpt_stepV 10 stepV_length h1 hinit
  have hF : CPTs (fun s => pF (stepV^[(unpairB s).1.length] (initV s))) := cpt_comp hrun cpt_pF
  exact cpt_andF (cpt_eqF' (cpt_mulU2 hN hN) (cpt_toUnary1 h1)) (cpt_notF hF)

def verif (z : List Bool × List Bool) : Bool := !(flagV (pairB z.1 z.2)).isEmpty

theorem decV : DecidableInPolyTime encodePair {z : List Bool × List Bool | verif z = true} :=
  ⟨verif, fun _ => Iff.rfl,
    cpt_comp (g := fun l : List Bool => !l.isEmpty)
      (cpt_comp (g := flagV) cpt_pairB cpt_flagV) cpt_neS⟩

def sameB (A B : List Bool) (i j : ℕ) : Bool :=
  (!(xor (A.getD i false) (A.getD j false))) &&
    (A.getD i false || !(xor (B.getD i false) (B.getD j false)))

theorem sameF_un (A B : List Bool) (i j : ℕ) :
    sameF A B (un i) (un j) = bflag (sameB A B i j) := by
  unfold sameF sameB
  simp only [getBit_eq, un_length, xorF_bflag, notF_bflag, orF_bflag, andF_bflag]

def nW (w : List Bool) : ℕ := (unpairB w).1.length
def aW (w : List Bool) : List Bool := (unpairB (unpairB w).2).1
def bW (w : List Bool) : List Bool := (unpairB (unpairB w).2).2

def badB (x A B : List Bool) (n k : ℕ) : Bool := x.getD k false && sameB A B (k / n) (k % n)

def badT (x A B : List Bool) (n t : ℕ) : Bool := (List.range t).any (badB x A B n)

def stV (w x : List Bool) (t : ℕ) : List Bool :=
  pairB w (pairB (x.drop t) (pairB (un (t / nW w)) (pairB (un (t % nW w))
    (bflag (badT x (aW w) (bW w) (nW w) t)))))

theorem dm_step (n t : ℕ) :
    (t % n + 1 = n → (t + 1) / n = t / n + 1 ∧ (t + 1) % n = 0) ∧
    (t % n + 1 ≠ n → (t + 1) / n = t / n ∧ (t + 1) % n = t % n + 1) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have h1 := Nat.div_add_mod t n
    have h2 := Nat.mod_lt t hn
    have e : t + 1 = (t % n + 1) + n * (t / n) := by omega
    rw [e, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left]
    constructor
    · intro h
      rw [h, Nat.div_self hn, Nat.mod_self]
      omega
    · intro h
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem getD_drop0 (x : List Bool) (t : ℕ) : (x.drop t).getD 0 false = x.getD t false := by
  simp [List.getD_eq_getElem?_getD]

theorem badT_succ (x A B : List Bool) (n t : ℕ) :
    badT x A B n (t + 1) = (badT x A B n t || badB x A B n t) := by
  unfold badT
  rw [List.range_succ, List.any_append]
  simp

theorem eqF_un (a b : ℕ) : eqF (un a) (un b) = bflag (decide (a = b)) := by
  show bflag (decide (un a = un b)) = _
  congr 1
  exact decide_eq_decide.mpr ⟨un_inj, fun h => by rw [h]⟩

theorem stepV_stV (w x : List Bool) (t : ℕ) : stepV (stV w x t) = stV w x (t + 1) := by
  have eC : pC (stV w x t) = w := by simp [stV, pC, unpairB_pairB]
  have eX : pX (stV w x t) = x.drop t := by simp [stV, pX, pR1, unpairB_pairB]
  have eI : pI (stV w x t) = un (t / nW w) := by simp [stV, pI, pR2, pR1, unpairB_pairB]
  have eJ : pJ (stV w x t) = un (t % nW w) := by simp [stV, pJ, pR3, pR2, pR1, unpairB_pairB]
  have eF : pF (stV w x t) = bflag (badT x (aW w) (bW w) (nW w) t) := by
    simp [stV, pF, pR3, pR2, pR1, unpairB_pairB]
  have eN : pN (stV w x t) = (unpairB w).1 := by rw [pN, eC]
  have eA : pA (stV w x t) = aW w := by rw [pA, pAB, eC]; rfl
  have eB : pB (stV w x t) = bW w := by rw [pB, pAB, eC]; rfl
  have eW : wr (stV w x t) = bflag (decide (t % nW w + 1 = nW w)) := by
    rw [wr, eJ, eN]
    exact eqF_un (t % nW w + 1) (nW w)
  have hdm := dm_step (nW w) t
  unfold stepV
  rw [eC, eX, eI, eJ, eF, eA, eB, eW, sameF_un, getBit_eq, List.length_nil, getD_drop0,
    andF_bflag, orF_bflag, List.tail_drop,
    show (badT x (aW w) (bW w) (nW w) t || (x.getD t false && sameB (aW w) (bW w) (t / nW w) (t % nW w)))
      = badT x (aW w) (bW w) (nW w) (t + 1) from (badT_succ x (aW w) (bW w) (nW w) t).symm]
  unfold stV
  by_cases h : t % nW w + 1 = nW w
  · rw [decide_eq_true h]
    obtain ⟨q1, q2⟩ := hdm.1 h
    rw [q1, q2]
    rfl
  · rw [decide_eq_false h]
    obtain ⟨q1, q2⟩ := hdm.2 h
    rw [q1, q2]
    rfl

theorem iter_stV (w x : List Bool) : ∀ t, stepV^[t] (stV w x 0) = stV w x t
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply', iter_stV w x t, stepV_stV]

theorem initV_eq (w x : List Bool) : initV (pairB x w) = stV w x 0 := by
  simp [initV, stV, unpairB_pairB, badT, bflag]

theorem pF_stV (w x : List Bool) (t : ℕ) :
    pF (stV w x t) = bflag (badT x (aW w) (bW w) (nW w) t) := by
  simp [stV, pF, pR3, pR2, pR1, unpairB_pairB]

theorem flagV_eq (x w : List Bool) :
    flagV (pairB x w) =
      bflag (decide (nW w * nW w = x.length) && !badT x (aW w) (bW w) (nW w) x.length) := by
  unfold flagV
  simp only [unpairB_pairB]
  rw [initV_eq, iter_stV, pF_stV]
  show andF (eqF (un (nW w * nW w)) (un x.length)) (notF (bflag _)) = _
  rw [eqF_un, notF_bflag, andF_bflag]

theorem verif_eq (x w : List Bool) :
    verif (x, w) = (decide (nW w * nW w = x.length) && !badT x (aW w) (bW w) (nW w) x.length) := by
  unfold verif
  rw [flagV_eq]
  cases (decide (nW w * nW w = x.length) && !badT x (aW w) (bW w) (nW w) x.length) <;> rfl

def dec3 (a b : Bool) : Fin 3 := if a then 2 else if b then 1 else 0

theorem same_dec (a a' b b' : Bool) :
    ((!(xor a a')) && (a || !(xor b b'))) = decide (dec3 a b = dec3 a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

theorem dec3_enc (v : Fin 3) : dec3 (decide (v = 2)) (decide (v = 1)) = v := by
  revert v
  decide

theorem divmod2 {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem L3_NP : ({w : List Bool | ∃ n' : ℕ, w.length = n' * n' ∧ ∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n' → j < n' → w.getD (i * n' + j) false = true → c i ≠ c j} : Language Bool) ∈ PEqualNP.Library.NP := by
  refine ⟨{z | verif z = true}, Polynomial.C 5 * Polynomial.X + Polynomial.C 2, decV, fun x => ?_⟩
  constructor
  · rintro ⟨n', hlen, c, hc⟩
    let A := (List.range n').map (fun i => decide (c i = 2))
    let B := (List.range n').map (fun i => decide (c i = 1))
    have hA : ∀ i, i < n' → A.getD i false = decide (c i = 2) := fun i hi => by
      simp [A, List.getD_eq_getElem?_getD, hi]
    have hB : ∀ i, i < n' → B.getD i false = decide (c i = 1) := fun i hi => by
      simp [B, List.getD_eq_getElem?_getD, hi]
    have hn : nW (pairB (un n') (pairB A B)) = n' := by simp [nW, unpairB_pairB]
    have ha : aW (pairB (un n') (pairB A B)) = A := by simp [aW, unpairB_pairB]
    have hb : bW (pairB (un n') (pairB A B)) = B := by simp [bW, unpairB_pairB]
    refine ⟨pairB (un n') (pairB A B), ?_, ?_⟩
    · have hle : n' ≤ n' * n' := Nat.le_mul_self n'
      simp only [pairB_length, un_length, A, B, List.length_map, List.length_range,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · show verif (x, pairB (un n') (pairB A B)) = true
      rw [verif_eq, hn, ha, hb, hlen, decide_eq_true rfl, Bool.true_and, Bool.not_eq_true',
        badT, List.any_eq_false]
      intro k hk h
      rw [List.mem_range] at hk
      have hn0 : 0 < n' := by
        rcases Nat.eq_zero_or_pos n' with h0 | h0
        · subst h0; simp at hk
        · exact h0
      have hi : k / n' < n' := (Nat.div_lt_iff_lt_mul hn0).mpr hk
      have hj : k % n' < n' := Nat.mod_lt k hn0
      have hk' : k / n' * n' + k % n' = k := Nat.div_add_mod' k n'
      unfold badB at h
      rw [Bool.and_eq_true] at h
      apply hc (k / n') (k % n') hi hj (by rw [hk']; exact h.1)
      have h2 := h.2
      rw [sameB, same_dec, hA _ hi, hA _ hj, hB _ hi, hB _ hj, dec3_enc, dec3_enc] at h2
      exact of_decide_eq_true h2
  · rintro ⟨w, -, hv⟩
    change verif (x, w) = true at hv
    rw [verif_eq, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', badT,
      List.any_eq_false] at hv
    obtain ⟨hlen, hbad⟩ := hv
    refine ⟨nW w, hlen.symm, fun i => dec3 ((aW w).getD i false) ((bW w).getD i false), ?_⟩
    intro i j hi hj hx heq
    have hlt : i * nW w + j < nW w * nW w := by
      have : (i + 1) * nW w ≤ nW w * nW w := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      omega
    have hd := divmod2 (j := i) hj
    apply hbad (i * nW w + j) (List.mem_range.mpr (by rw [← hlen]; exact hlt))
    unfold badB
    rw [hd.1, hd.2, hx, Bool.true_and, sameB, same_dec]
    exact decide_eq_true heq

end V3

end PEqualNP.Outside.L_lib_25473_aux.T

namespace PEqualNP.Outside.L_lib_25473_aux.A

open PEqualNP.UniformTemplate

private theorem dig_succ (n t k : ℕ) : dig n t (k + 2) = dig n (t / n) (k + 1) := by
  simp only [dig, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem dig_first (n t : ℕ) : dig n t 1 = t % n := by simp [dig]

private theorem digit_mul_le (n t k : ℕ) : dig n t (k + 1) * n ^ k ≤ t := by
  simp only [dig, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)

private theorem set_first (n t v : ℕ) : setDig n t 1 v = v + n * (t / n) := by
  simp only [setDig, dig_first, Nat.sub_self, pow_zero, Nat.mul_one]
  have h := Nat.mod_add_div t n
  omega

private theorem set_succ (n t k v : ℕ) :
    setDig n t (k + 2) v = t % n + n * setDig n (t / n) (k + 1) v := by
  let x := dig n (t / n) (k + 1) * n ^ k
  have hx : x ≤ t / n := digit_mul_le n _ k
  simp only [setDig, dig_succ, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
    pow_succ', ← Nat.mul_left_comm]
  change t - n * x + n * (v * n ^ k) = t % n + n * (t / n - x + v * n ^ k)
  rw [Nat.mul_add, Nat.mul_sub_left_distrib]
  have h := Nat.mod_add_div t n
  have hmul := Nat.mul_le_mul_left n hx
  omega

private theorem join_div {n v q : ℕ} (hn : 0 < n) (hv : v < n) :
    (v + n * q) / n = q := by
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

private theorem join_mod {n v q : ℕ} (hv : v < n) : (v + n * q) % n = v := by
  simp [Nat.mod_eq_of_lt hv]

private theorem join_lt {n v q M : ℕ} (hv : v < n) (hq : q < M) :
    v + n * q < n * M := by
  calc
    v + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * M := Nat.mul_le_mul_left n hq

private theorem set_lt {n r t a v : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (ha : a < r) (hv : v < n) : setDig n t (a + 1) v < n ^ r := by
  induction a generalizing r t with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ'] at ht ⊢
    rw [set_first]
    exact join_lt hv ((Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ht))
  | succ a ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ'] at ht ⊢
    rw [set_succ]
    exact join_lt (Nat.mod_lt _ hn)
      (ih ((Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ht)) (by omega))

private theorem dig_set {n t a b v : ℕ} (hn : 0 < n) (hv : v < n) :
    dig n (setDig n t (a + 1) v) (b + 1) = if a = b then v else dig n t (b + 1) := by
  induction a generalizing b t with
  | zero =>
    cases b with
    | zero => simp [set_first, dig_first, join_mod hv]
    | succ b => simp [set_first, dig_succ, join_div hn hv]
  | succ a ih =>
    cases b with
    | zero => simp [set_succ, dig_first, join_mod (Nat.mod_lt t hn)]
    | succ b => simp [set_succ, dig_succ, join_div hn (Nat.mod_lt t hn), ih]

private theorem mask_bit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases he : N = t
        · subst t; simp_all
        · have : ¬ t < N + 1 := by omega
          simp_all [show ¬ t ≤ N by omega, show ¬ t < N by omega]
    · rw [ih]
      by_cases h : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases he : N = t
        · subst t; simp_all
        · have : ¬ t < N + 1 := by omega
          simp_all [show ¬ t ≤ N by omega, show ¬ t < N by omega]

private theorem mask_congr {N : ℕ} {p q : ℕ → Bool}
    (h : ∀ t, t < N → p t = q t) : maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < N
  · simp [mask_bit, ht, h t ht]
  · simp [mask_bit, ht]

private theorem mask_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, mask_bit, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

private theorem mask_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, mask_bit, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

private theorem mask_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> rfl

private theorem mask_ex {n r a : ℕ} (hn : 0 < n) (ha : a < r) (p : ℕ → Bool) :
    maskOf (n ^ r) (fun t => (List.range n).any (fun v =>
      (maskOf (n ^ r) p).testBit (setDig n t (a + 1) v))) =
    maskOf (n ^ r) (fun t => (List.range n).any (fun v => p (setDig n t (a + 1) v))) := by
  apply mask_congr
  intro t ht
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, hp⟩ <;> refine ⟨v, hv, ?_⟩ <;>
    simpa [mask_bit, set_lt hn ht ha hv] using hp

private def grow (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) : List ℕ :=
  rules.foldl (fun w rl => w ++ [evalRule n r m prv w rl]) cur

private theorem grow_length (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) :
    (grow n r m prv cur rules).length = cur.length + rules.length := by
  induction rules generalizing cur with
  | nil => simp [grow]
  | cons rl rs ih =>
    change (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs).length = _
    rw [ih]
    simp
    omega

private theorem grow_get (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ cur.length) :
    getRel (grow n r m prv cur rules) i = getRel cur i := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rl rs ih =>
    change getRel (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs) i = _
    rw [ih _ (by simp; omega)]
    simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega :
      i - 1 < cur.length)]

private theorem grow_append (n r m : ℕ) (prv cur : List ℕ) (A B : List Rule) :
    grow n r m prv cur (A ++ B) = grow n r m prv (grow n r m prv cur A) B := by
  simp only [grow, List.foldl_append]

private theorem grow_last (n r m : ℕ) (prv cur : List ℕ) (rl : Rule) :
    getRel (grow n r m prv cur [rl]) (cur.length + 1) = evalRule n r m prv cur rl := by
  simp [grow, getRel, List.getD_eq_getElem?_getD]

private theorem wf_append (r cap k : ℕ) (A B : List Rule) :
    wfAux r cap true k (A ++ B) =
      (wfAux r cap true k A && wfAux r cap true (k + A.length) B) := by
  induction A generalizing k with
  | nil => simp [wfAux]
  | cons rl rs ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show k + (rs.length + 1) = k + 1 + rs.length by omega]

private inductive Fm where
  | rel (i : ℕ)
  | E (a b : ℕ)
  | eq (a b : ℕ)
  | lt (a b : ℕ)
  | both (p q : Fm)
  | either (p q : Fm)
  | neg (p : Fm)
  | ex (a : ℕ) (p : Fm)

private def size : Fm → ℕ
  | .rel _ | .E _ _ | .eq _ _ | .lt _ _ => 1
  | .both p q | .either p q => size p + size q + 1
  | .neg p | .ex _ p => size p + 1

private theorem size_pos (f : Fm) : 1 ≤ size f := by
  cases f <;> simp [size]

private def rules (k : ℕ) : Fm → List Rule
  | .rel i => [.and i i]
  | .E a b => [.E (a + 1) (b + 1)]
  | .eq a b => [.eq (a + 1) (b + 1)]
  | .lt a b => [.lt (a + 1) (b + 1)]
  | .both p q =>
    rules k p ++ rules (k + size p) q ++ [.and (k + size p) (k + size p + size q)]
  | .either p q =>
    rules k p ++ rules (k + size p) q ++ [.or (k + size p) (k + size p + size q)]
  | .neg p => rules k p ++ [.not (k + size p)]
  | .ex a p => rules k p ++ [.ex (a + 1) (k + size p)]

private def valid (r K : ℕ) : Fm → Prop
  | .rel i => 1 ≤ i ∧ i ≤ K
  | .E a b | .eq a b | .lt a b => a < r ∧ b < r
  | .both p q | .either p q => valid r K p ∧ valid r K q
  | .neg p => valid r K p
  | .ex a p => a < r ∧ valid r K p

private def truth (n m : ℕ) (σ : ℕ → ℕ → Bool) : Fm → ℕ → Bool
  | .rel i, t => σ i t
  | .E a b, t => adj m (dig n t (a + 1)) (dig n t (b + 1))
  | .eq a b, t => decide (dig n t (a + 1) = dig n t (b + 1))
  | .lt a b, t => decide (dig n t (a + 1) < dig n t (b + 1))
  | .both p q, t => truth n m σ p t && truth n m σ q t
  | .either p q, t => truth n m σ p t || truth n m σ q t
  | .neg p, t => !truth n m σ p t
  | .ex a p, t => (List.range n).any (fun v => truth n m σ p (setDig n t (a + 1) v))

private theorem rules_length (f : Fm) (k : ℕ) : (rules k f).length = size f := by
  induction f generalizing k <;> simp_all [rules, size, Nat.add_assoc]

private theorem rules_wf (f : Fm) {r D K k : ℕ} (hk : K ≤ k)
    (h : valid r K f) : wfAux r D true k (rules k f) = true := by
  induction f generalizing k with
  | rel i =>
    rcases h with ⟨h1, h2⟩
    simp [rules, wfAux, h1, show i ≤ k by omega]
  | E a b | eq a b | lt a b =>
    rcases h with ⟨ha, hb⟩
    simp [rules, wfAux, show a + 1 ≤ r by omega, show b + 1 ≤ r by omega]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    have h1 := size_pos p
    have h2 := size_pos q
    simp [rules, wf_append, rules_length, hp hk vp, hq (by omega : K ≤ k + size p) vq, wfAux,
      Nat.add_assoc]
    omega
  | neg p hp =>
    have h1 := size_pos p
    simp [rules, wf_append, rules_length, hp hk h, wfAux]
    omega
  | ex a p hp =>
    rcases h with ⟨ha, hp'⟩
    have h1 := size_pos p
    simp [rules, wf_append, rules_length, hp hk hp', wfAux, show a + 1 ≤ r by omega]
    omega

private theorem rules_eval (f : Fm) {n r m K : ℕ} {prv cur : List ℕ} {σ : ℕ → ℕ → Bool}
    (hn : 0 < n) (hK : K ≤ cur.length) (h : valid r K f)
    (hσ : ∀ i, 1 ≤ i → i ≤ K → getRel cur i = maskOf (n ^ r) (σ i)) :
    getRel (grow n r m prv cur (rules cur.length f)) (cur.length + size f) =
      maskOf (n ^ r) (truth n m σ f) := by
  induction f generalizing cur with
  | rel i =>
    rcases h with ⟨h1, h2⟩
    simp only [rules, size, grow_last, evalRule, truth]
    rw [hσ i h1 h2, mask_and]
    exact mask_congr fun t _ => Bool.and_self _
  | E a b =>
    simp only [rules, size, grow_last, evalRule, truth]
  | eq a b =>
    simp only [rules, size, grow_last, evalRule, truth]
    apply mask_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    simp
  | lt a b =>
    simp only [rules, size, grow_last, evalRule, truth]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    let left := grow n r m prv cur (rules cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    have hσ' : ∀ i, 1 ≤ i → i ≤ K → getRel left i = maskOf (n ^ r) (σ i) := fun i h1 h2 =>
      (grow_get n r m prv cur (rules cur.length p) h1 (by omega)).trans (hσ i h1 h2)
    have hleft := hp hK vp hσ
    have hright := hq (by omega : K ≤ left.length) vq hσ'
    let right := grow n r m prv left (rules left.length q)
    change getRel right (left.length + size q) = _ at hright
    have hrlen : right.length = cur.length + size p + size q := by
      simp [right, grow_length, rules_length, hlen]
    have preserve : getRel right (cur.length + size p) = maskOf (n ^ r) (truth n m σ p) := by
      rw [grow_get n r m prv left (rules left.length q) (by have := size_pos p; omega)
        (by omega)]
      exact hleft
    simp only [rules, grow_append, truth]
    rw [← hlen]
    change getRel (grow n r m prv right [_]) _ = _
    have hs : cur.length + (size p + size q + 1) = right.length + 1 := by omega
    first
      | (simp only [size]; rw [hs, grow_last])
    simp only [evalRule]
    rw [show left.length + size q = cur.length + size p + size q by omega] at hright
    rw [show cur.length + size p = left.length by omega] at preserve
    first
      | (rw [preserve, show left.length + size q = cur.length + size p + size q by omega,
          hright, mask_and])
      | (rw [preserve, show left.length + size q = cur.length + size p + size q by omega,
          hright, mask_or])
  | neg p hp | ex a p hp =>
    have vp : valid r K p := by first | exact h | exact h.2
    let left := grow n r m prv cur (rules cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    have hleft := hp hK vp hσ
    change getRel left (cur.length + size p) = _ at hleft
    simp only [rules, grow_append, truth]
    change getRel (grow n r m prv left [_]) _ = _
    have hs : cur.length + (size p + 1) = left.length + 1 := by omega
    simp only [size]
    rw [hs, grow_last]
    simp only [evalRule]
    rw [hleft]
    first | exact mask_not _ _ | exact mask_ex hn h.1 _

private def value (n : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  (List.range d).foldl (fun acc j => acc * n + (n - 1 - f j)) 0

private theorem value_succ (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    value n f (d + 1) = (n - 1 - f d) + n * value n f d := by
  rw [value, List.range_succ, List.foldl_append]
  simp [value, Nat.mul_comm, Nat.add_comm]

private theorem value_congr {n d : ℕ} {f g : ℕ → ℕ} (h : ∀ j < d, f j = g j) :
    value n f d = value n g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [value_succ, value_succ, h d (by omega), ih (fun j hj => h j (by omega))]

private theorem value_lt {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (d : ℕ) :
    value n f d < n ^ d := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    rw [value_succ, pow_succ']
    exact join_lt (by omega) ih

private theorem value_exists {n : ℕ} (hn : 0 < n) (d k : ℕ) (hk : k < n ^ d) :
    ∃ f : ℕ → ℕ, (∀ j < d, f j < n) ∧ value n f d = k := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst k
    exact ⟨fun _ => 0, by omega, rfl⟩
  | succ d ih =>
    have hq : k / n < n ^ d := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using hk)
    obtain ⟨f, hf, hval⟩ := ih (k / n) hq
    let g (j : ℕ) := if j = d then n - 1 - k % n else f j
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      by_cases hjd : j = d
      · simp [g, hjd, show n - 1 - k % n < n by omega]
      · simpa [g, hjd] using hf j (by omega)
    · have hfg : value n g d = value n f d :=
        value_congr fun j hj => by simp [g, show j ≠ d by omega]
      have hmod := Nat.mod_lt k hn
      have hd : n - 1 - (n - 1 - k % n) = k % n := by omega
      rw [value_succ, hfg, hval, show g d = n - 1 - k % n by simp [g], hd, Nat.mod_add_div]

private theorem join_eq {n a b x y : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    a + n * x = b + n * y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa only [join_mod ha, join_mod hb] using congrArg (· % n) h,
      by simpa only [join_div hn ha, join_div hn hb] using congrArg (· / n) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem join_next {n a b x y : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    (a + n * x) + 1 = b + n * y ↔
      (x = y ∧ a + 1 = b) ∨ (x + 1 = y ∧ a + 1 = n ∧ b = 0) := by
  by_cases h : a + 1 < n
  · rw [show (a + n * x) + 1 = (a + 1) + n * x by omega, join_eq hn h hb]
    omega
  · have he : a + 1 = n := by omega
    have hj : (a + n * x) + 1 = 0 + n * (x + 1) := by rw [Nat.mul_succ]; omega
    rw [hj, join_eq hn hn hb]
    omega

private def numberAt (n t offset d : ℕ) : ℕ := value n (fun j => dig n t (offset + j + 1)) d

private theorem number_step (n t offset d : ℕ) :
    numberAt n t offset (d + 1) =
      (n - 1 - dig n t (offset + d + 1)) + n * numberAt n t offset d :=
  value_succ n _ d

private theorem digit_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n := Nat.mod_lt _ hn

private def same (offset : ℕ) : ℕ → Fm
  | 0 => .eq 0 0
  | 1 => .eq 0 offset
  | k + 2 => .both (same offset (k + 1)) (.eq (k + 1) (offset + k + 1))

private theorem same_valid {offset d r K : ℕ} (hr : offset + d < r) : valid r K (same offset d) := by
  induction d with
  | zero => exact ⟨by omega, by omega⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨by omega, by omega⟩
    | succ d => exact ⟨ih (by omega), by simp [valid]; omega⟩

private theorem same_truth {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : ℕ → ℕ → Bool) (t offset d : ℕ) :
    truth n m σ (same offset d) t = true ↔ numberAt n t 0 d = numberAt n t offset d := by
  induction d with
  | zero => simp [same, truth, numberAt, value]
  | succ d ih =>
    have ha := digit_lt hn t (d + 1)
    have hb := digit_lt hn t (offset + d + 1)
    have he := @join_eq n (n - 1 - dig n t (d + 1))
      (n - 1 - dig n t (offset + d + 1)) (numberAt n t 0 d) (numberAt n t offset d)
      hn (by omega) (by omega)
    simp only [number_step, Nat.zero_add, he]
    have hbe : n - 1 - dig n t (d + 1) = n - 1 - dig n t (offset + d + 1) ↔
        dig n t (d + 1) = dig n t (offset + d + 1) := by omega
    rw [hbe, ← ih]
    cases d with
    | zero => simp [same, truth]
    | succ d => simp [same, truth, Nat.add_assoc, and_comm]

private def digitNext (a b z : ℕ) : Fm :=
  .both (.lt b a) (.neg (.ex z (.both (.lt b z) (.lt z a))))

private def digitWrap (a b z : ℕ) : Fm :=
  .both (.neg (.ex z (.lt z a))) (.neg (.ex z (.lt b z)))

private theorem not_true (b : Bool) : (!b) = true ↔ b ≠ true := by cases b <;> decide

private theorem digitNext_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (digitNext a b z) t = true ↔ dig n t (b + 1) + 1 = dig n t (a + 1) := by
  have hm : truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha, hb] using h
  change (decide (dig n t (b + 1) < dig n t (a + 1)) &&
    !truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔ _
  have hno : (!truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔
      ¬ ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, hno]
  have hnA := digit_lt hn t (a + 1)
  constructor
  · rintro ⟨hlt, hnone⟩
    by_contra he
    exact hnone ⟨dig n t (b + 1) + 1, by omega, by omega, by omega⟩
  · intro he
    exact ⟨by omega, fun ⟨v, _, _, _⟩ => by omega⟩

private theorem digitWrap_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (digitWrap a b z) t = true ↔ dig n t (a + 1) = 0 ∧ dig n t (b + 1) + 1 = n := by
  have hmin : truth n m σ (.ex z (.lt z a)) t = true ↔
      ∃ v, v < n ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha] using h
  have hmax : truth n m σ (.ex z (.lt b z)) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, hb] using h
  change (!truth n m σ (.ex z (.lt z a)) t && !truth n m σ (.ex z (.lt b z)) t) = true ↔ _
  have hlo' : (!truth n m σ (.ex z (.lt z a)) t) = true ↔
      ¬ ∃ v, v < n ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hmin
  have hhi' : (!truth n m σ (.ex z (.lt b z)) t) = true ↔
      ¬ ∃ v, v < n ∧ dig n t (b + 1) < v := by
    rw [not_true]
    exact not_congr hmax
  simp only [Bool.and_eq_true, hlo', hhi']
  have hnB := digit_lt hn t (b + 1)
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by by_contra he; exact hlo ⟨0, hn, by omega⟩,
      by by_contra he; exact hhi ⟨dig n t (b + 1) + 1, by omega, by omega⟩⟩
  · rintro ⟨he, he'⟩
    exact ⟨fun ⟨v, _, _⟩ => by omega, fun ⟨v, _, _⟩ => by omega⟩

private def successor (offset : ℕ) : ℕ → Fm
  | 0 => digitNext 0 offset (2 * offset)
  | k + 1 => .either
    (.both (same offset (k + 1)) (digitNext (k + 1) (offset + k + 1) (2 * offset)))
    (.both (successor offset k) (digitWrap (k + 1) (offset + k + 1) (2 * offset)))

private theorem successor_valid {offset k r K : ℕ} (hk : k < offset) (hr : 2 * offset < r) :
    valid r K (successor offset k) := by
  induction k with
  | zero => simp [successor, digitNext, valid]; omega
  | succ k ih =>
    have hs : valid r K (same offset (k + 1)) := same_valid (by omega)
    simp [successor, digitNext, digitWrap, valid, hs, ih (by omega : k < offset)]
    omega

private theorem successor_truth {n offset k : ℕ} (hn : 0 < n) (hk : k < offset)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (successor offset k) t = true ↔ numberAt n t 0 (k + 1) + 1 =
      numberAt n t offset (k + 1) := by
  induction k with
  | zero =>
    rw [successor, digitNext_truth hn (by omega) (by omega)]
    have ha := digit_lt hn t 1
    have hb := digit_lt hn t (offset + 1)
    simp [numberAt, value, List.range_succ]
    omega
  | succ k ih =>
    have hi := ih (by omega : k < offset)
    have he := same_truth hn m σ t offset (k + 1)
    have ha := digit_lt hn t (k + 1 + 1)
    have hb := digit_lt hn t (offset + k + 1 + 1)
    have hs := digitNext_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) m σ t
    have hw := digitWrap_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) m σ t
    have hjoin := @join_next n (n - 1 - dig n t (k + 1 + 1))
      (n - 1 - dig n t (offset + k + 1 + 1)) (numberAt n t 0 (k + 1))
      (numberAt n t offset (k + 1)) hn (by omega) (by omega)
    simp only [successor, truth, Bool.or_eq_true, Bool.and_eq_true, he, hi, hs, hw]
    rw [number_step n t 0 (k + 1), number_step n t offset (k + 1)]
    simp only [Nat.zero_add, show offset + (k + 1) + 1 = offset + k + 1 + 1 by omega]
    rw [hjoin]
    omega

private def close (offset : ℕ) (f : Fm) : ℕ → Fm
  | 0 => f
  | k + 1 => .ex (offset + k) (close offset f k)

private theorem close_valid {offset k r K : ℕ} {f : Fm} (h : offset + k ≤ r) (hf : valid r K f) :
    valid r K (close offset f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ⟨by omega, ih (by omega)⟩

private def preserves (n offset k s t : ℕ) : Prop :=
  ∀ j, j < offset ∨ offset + k ≤ j → dig n s (j + 1) = dig n t (j + 1)

private theorem digits_ext {n r s t : ℕ} (hn : 0 < n) (hs : s < n ^ r) (ht : t < n ^ r)
    (h : ∀ j < r, dig n s (j + 1) = dig n t (j + 1)) : s = t := by
  induction r generalizing s t with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hs ht; omega
  | succ r ih =>
    have hs' : s / n < n ^ r := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using hs)
    have ht' : t / n < n ^ r := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using ht)
    have hq : s / n = t / n := ih hs' ht' fun j hj => by
      rw [← dig_succ, ← dig_succ]
      exact h (j + 1) (by omega)
    have hm : s % n = t % n := by simpa [dig_first] using h 0 (by omega)
    calc
      s = s % n + n * (s / n) := (Nat.mod_add_div s n).symm
      _ = t % n + n * (t / n) := by rw [hm, hq]
      _ = t := Nat.mod_add_div t n

private theorem close_truth {n r t offset k : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hr : offset + k ≤ r) (m : ℕ) (σ : ℕ → ℕ → Bool) (f : Fm) :
    truth n m σ (close offset f k) t = true ↔
      ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ truth n m σ f s = true := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro h
      exact ⟨t, ht, fun _ _ => rfl, h⟩
    · rintro ⟨s, hs, h, htrue⟩
      have he := digits_ext hn hs ht (fun j _ => h j (by omega))
      simpa [close, he] using htrue
  | succ k ih =>
    have hk : offset + k < r := by omega
    simp only [close, truth, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, htrue⟩
      obtain ⟨s, hs, hsame, hf⟩ :=
        (ih (set_lt hn ht hk hv) (by omega)).mp htrue
      refine ⟨s, hs, ?_, hf⟩
      intro j hj
      rw [hsame j (by omega), dig_set hn hv, ite_eq_right (by omega)]
    · rintro ⟨s, hs, hsame, hf⟩
      let v := dig n s (offset + k + 1)
      have hv : v < n := digit_lt hn s _
      refine ⟨v, hv, (ih (set_lt hn ht hk hv) (by omega)).mpr ⟨s, hs, ?_, hf⟩⟩
      intro j hj
      rw [dig_set hn hv]
      split
      · rename_i h
        rw [← h]
      · exact hsame j (by omega)

private theorem fill_digits {n r t offset k : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hr : offset + k ≤ r) (f : ℕ → ℕ) (hf : ∀ j < k, f j < n) :
    ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ ∀ j < k, dig n s (offset + j + 1) = f j := by
  induction k with
  | zero => exact ⟨t, ht, fun _ _ => rfl, by omega⟩
  | succ k ih =>
    obtain ⟨s, hs, hsame, hsDigits⟩ := ih (by omega) (fun j hj => hf j (by omega))
    have hv := hf k (by omega)
    refine ⟨setDig n s (offset + k + 1) (f k), set_lt hn hs (by omega) hv, ?_, ?_⟩
    · intro j hj
      rw [dig_set hn hv, ite_eq_right (by omega), hsame j (by omega)]
    · intro j hj
      rw [dig_set hn hv]
      split
      · rename_i he
        rw [show j = k by omega]
      · exact hsDigits j (by omega)

private theorem numberAt_lt {n : ℕ} (hn : 0 < n) (t offset d : ℕ) : numberAt n t offset d < n ^ d :=
  value_lt hn _ d

private theorem closeA_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (f : Fm) (g : ℕ → ℕ → Bool)
    (hf : ∀ s, s < n ^ r → truth n m σ f s = g (numberAt n s 0 d) (numberAt n s d d)) :
    truth n m σ (close 0 f d) t = true ↔ ∃ x, x < n ^ d ∧ g x (numberAt n t d d) = true := by
  rw [close_truth hn ht (by omega : 0 + d ≤ r)]
  constructor
  · rintro ⟨s, hs, hpre, htr⟩
    have hB : numberAt n s d d = numberAt n t d d :=
      value_congr fun j _ => hpre (d + j) (Or.inr (by omega))
    rw [hf s hs, hB] at htr
    exact ⟨_, value_lt hn _ _, htr⟩
  · rintro ⟨x, hx, hg⟩
    obtain ⟨f', hf', he⟩ := value_exists hn d x hx
    obtain ⟨s, hs, hpre, hdig⟩ := fill_digits (offset := 0) hn ht (by omega) f' hf'
    have hA : numberAt n s 0 d = x := by
      rw [← he]; exact value_congr fun j hj => hdig j hj
    have hB : numberAt n s d d = numberAt n t d d :=
      value_congr fun j _ => hpre (d + j) (Or.inr (by omega))
    exact ⟨s, hs, hpre, by rw [hf s hs, hA, hB]; exact hg⟩

private theorem closeB_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (f : Fm) (g : ℕ → ℕ → Bool)
    (hf : ∀ s, s < n ^ r → truth n m σ f s = g (numberAt n s 0 d) (numberAt n s d d)) :
    truth n m σ (close d f d) t = true ↔ ∃ y, y < n ^ d ∧ g (numberAt n t 0 d) y = true := by
  rw [close_truth hn ht (by omega : d + d ≤ r)]
  constructor
  · rintro ⟨s, hs, hpre, htr⟩
    have hA : numberAt n s 0 d = numberAt n t 0 d :=
      value_congr fun j hj => hpre (0 + j) (Or.inl (by omega))
    rw [hf s hs, hA] at htr
    exact ⟨_, value_lt hn _ _, htr⟩
  · rintro ⟨y, hy, hg⟩
    obtain ⟨f', hf', he⟩ := value_exists hn d y hy
    obtain ⟨s, hs, hpre, hdig⟩ := fill_digits (offset := d) hn ht (by omega) f' hf'
    have hB : numberAt n s d d = y := by
      rw [← he]; exact value_congr fun j hj => hdig j hj
    have hA : numberAt n s 0 d = numberAt n t 0 d :=
      value_congr fun j hj => hpre (0 + j) (Or.inl (by omega))
    exact ⟨s, hs, hpre, by rw [hf s hs, hA, hB]; exact hg⟩

private theorem same_dec {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (d s : ℕ) :
    truth n m σ (same d d) s = decide (numberAt n s 0 d = numberAt n s d d) := by
  apply Bool.eq_iff_iff.mpr
  rw [same_truth hn m σ s d d]
  simp

private theorem succ_dec {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    truth n m σ (successor d (d - 1)) s = decide (numberAt n s 0 d + 1 = numberAt n s d d) := by
  apply Bool.eq_iff_iff.mpr
  rw [successor_truth hn (by omega) m σ s, show d - 1 + 1 = d by omega]
  simp

private def copyAB (d : ℕ) (φ : Fm) : Fm := close 0 (.both φ (same d d)) d

private def shiftP (d : ℕ) (φ : Fm) : Fm := close d (.both (copyAB d φ) (successor d (d - 1))) d

private def shiftM (d : ℕ) (φ : Fm) : Fm :=
  close d (.both (same d d) (close 0 (.both φ (successor d (d - 1))) d)) d

private theorem copyAB_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (copyAB d φ) t = p (numberAt n t d d) := by
  apply Bool.eq_iff_iff.mpr
  unfold copyAB
  rw [closeA_truth hn ht hr _ (fun x y => p x && decide (x = y))
    (fun s hs => by simp only [truth, hφ s hs, same_dec hn])]
  constructor
  · rintro ⟨x, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.2]; exact h.1
  · intro h
    exact ⟨numberAt n t d d, numberAt_lt hn t d d, by simp [h]⟩

private theorem shiftP_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (shiftP d φ) t =
      (decide (numberAt n t 0 d + 1 < n ^ d) && p (numberAt n t 0 d + 1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold shiftP
  rw [closeB_truth hn ht (by omega) _ (fun x y => p y && decide (x + 1 = y))
    (fun s hs => by simp only [truth, copyAB_truth hn hs (by omega) φ p hφ, succ_dec hn hd])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hp, he⟩
    subst he
    exact ⟨hy, hp⟩
  · rintro ⟨hy, hp⟩
    exact ⟨_, hy, hp, rfl⟩

private theorem predB_truth {n r s d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hs : s < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (close 0 (.both φ (successor d (d - 1))) d) s =
      (decide (1 ≤ numberAt n s d d) && p (numberAt n s d d - 1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [closeA_truth hn hs (by omega) _ (fun x y => p x && decide (x + 1 = y))
    (fun u hu => by simp only [truth, hφ u hu, succ_dec hn hd])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, _, hp, he⟩
    refine ⟨by omega, ?_⟩
    rw [← he, Nat.add_sub_cancel]
    exact hp
  · rintro ⟨h1, hp⟩
    have hB := numberAt_lt hn s d d
    exact ⟨numberAt n s d d - 1, by omega, hp, by omega⟩

private theorem shiftM_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (shiftM d φ) t =
      (decide (1 ≤ numberAt n t 0 d) && p (numberAt n t 0 d - 1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold shiftM
  rw [closeB_truth hn ht (by omega) _
    (fun x y => decide (x = y) && (decide (1 ≤ y) && p (y - 1)))
    (fun s hs => by simp only [truth, same_dec hn, predB_truth hn hs hd hr φ p hφ])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, _, he, h1, hp⟩
    subst he
    exact ⟨h1, hp⟩
  · rintro ⟨h1, hp⟩
    exact ⟨_, numberAt_lt hn _ _ _, rfl, h1, hp⟩

private def shiftPn (d : ℕ) (φ : Fm) : ℕ → Fm
  | 0 => φ
  | o + 1 => shiftP d (shiftPn d φ o)

private def shiftMn (d : ℕ) (φ : Fm) : ℕ → Fm
  | 0 => φ
  | o + 1 => shiftM d (shiftMn d φ o)

private theorem shiftPn_truth {n r d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    ∀ o s, s < n ^ r → truth n m σ (shiftPn d φ o) s =
      (decide (numberAt n s 0 d + o < n ^ d) && p (numberAt n s 0 d + o)) := by
  intro o
  induction o with
  | zero =>
    intro s hs
    simp [shiftPn, hφ s hs, numberAt_lt hn s 0 d]
  | succ o ih =>
    intro s hs
    rw [shiftPn, shiftP_truth hn hs hd hr _ (fun x => decide (x + o < n ^ d) && p (x + o)) ih]
    rw [show numberAt n s 0 d + 1 + o = numberAt n s 0 d + (o + 1) by omega]
    by_cases h : numberAt n s 0 d + (o + 1) < n ^ d
    · simp [h, show numberAt n s 0 d + 1 < n ^ d by omega]
    · simp [h]

private theorem shiftMn_truth {n r d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    ∀ o s, s < n ^ r → truth n m σ (shiftMn d φ o) s =
      (decide (o ≤ numberAt n s 0 d) && p (numberAt n s 0 d - o)) := by
  intro o
  induction o with
  | zero =>
    intro s hs
    simp [shiftMn, hφ s hs]
  | succ o ih =>
    intro s hs
    rw [shiftMn, shiftM_truth hn hs hd hr _ (fun x => decide (o ≤ x) && p (x - o)) ih]
    rw [show numberAt n s 0 d - 1 - o = numberAt n s 0 d - (o + 1) by omega]
    by_cases h : o + 1 ≤ numberAt n s 0 d
    · simp [h, show 1 ≤ numberAt n s 0 d by omega, show o ≤ numberAt n s 0 d - 1 by omega]
    · by_cases h1 : 1 ≤ numberAt n s 0 d
      · simp [h, h1, show ¬ o ≤ numberAt n s 0 d - 1 by omega]
      · simp [h, h1]

private theorem copyAB_valid {d r K : ℕ} {φ : Fm} (hr : 2 * d + 1 ≤ r) (h : valid r K φ) :
    valid r K (copyAB d φ) :=
  close_valid (by omega) ⟨h, same_valid (by omega)⟩

private theorem shiftP_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : valid r K (shiftP d φ) :=
  close_valid (by omega) ⟨copyAB_valid hr h, successor_valid (by omega) (by omega)⟩

private theorem shiftM_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : valid r K (shiftM d φ) :=
  close_valid (by omega) ⟨same_valid (by omega),
    close_valid (by omega) ⟨h, successor_valid (by omega) (by omega)⟩⟩

private theorem shiftPn_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : ∀ o, valid r K (shiftPn d φ o)
  | 0 => h
  | o + 1 => shiftP_valid hd hr (shiftPn_valid hd hr h o)

private theorem shiftMn_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : ∀ o, valid r K (shiftMn d φ o)
  | 0 => h
  | o + 1 => shiftM_valid hd hr (shiftMn_valid hd hr h o)

private def TT : Fm := .eq 0 0
private def FF : Fm := .neg (.eq 0 0)

private theorem TT_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (t : ℕ) : truth n m σ TT t = true := by
  simp [TT, truth]

private theorem FF_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (t : ℕ) : truth n m σ FF t = false := by
  simp [FF, truth]

private def boolFn : ℕ → ((ℕ → Bool) → Bool) → (ℕ → Fm) → Fm
  | 0, f, _ => if f (fun _ => false) then TT else FF
  | N + 1, f, x =>
    .either (.both (x N) (boolFn N (fun v => f (Function.update v N true)) x))
      (.both (.neg (x N)) (boolFn N (fun v => f (Function.update v N false)) x))

private theorem boolFn_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (x : ℕ → Fm) (t : ℕ) :
    ∀ (N : ℕ) (f : (ℕ → Bool) → Bool), truth n m σ (boolFn N f x) t =
      f (fun i => if i < N then truth n m σ (x i) t else false)
  | 0, f => by
    have h0 : (fun i : ℕ => if i < 0 then truth n m σ (x i) t else false) = fun _ => false := by
      funext i; simp
    rw [h0]
    unfold boolFn
    split
    · rename_i h; rw [TT_truth, h]
    · rename_i h; rw [FF_truth]; simpa using h
  | N + 1, f => by
    simp only [boolFn, truth, boolFn_truth x t N]
    have hupd (b : Bool) (hb : truth n m σ (x N) t = b) :
        Function.update (fun i => if i < N then truth n m σ (x i) t else false) N b =
          (fun i => if i < N + 1 then truth n m σ (x i) t else false) := by
      funext i
      rcases Nat.lt_trichotomy i N with h | h | h
      · simp [Function.update_of_ne (by omega : i ≠ N), h, show i < N + 1 by omega]
      · subst h; simp [hb]
      · simp [Function.update_of_ne (by omega : i ≠ N), show ¬ i < N by omega,
          show ¬ i < N + 1 by omega]
    cases hb : truth n m σ (x N) t
    · rw [← hupd false hb]; simp
    · rw [← hupd true hb]; simp

private theorem boolFn_valid {r K : ℕ} (hr : 1 ≤ r) (x : ℕ → Fm) :
    ∀ (N : ℕ) (f : (ℕ → Bool) → Bool), (∀ i, i < N → valid r K (x i)) → valid r K (boolFn N f x)
  | 0, f, _ => by
    unfold boolFn
    split <;> simp [TT, FF, valid] <;> omega
  | N + 1, f, h => by
    have hx := h N (by omega)
    have hr' : ∀ g, valid r K (boolFn N g x) := fun g =>
      boolFn_valid hr x N g (fun i hi => h i (by omega))
    exact ⟨⟨hx, hr' _⟩, ⟨hx, hr' _⟩⟩

private def sem (n d a : ℕ) (nf : Bool) (Fl : ℕ → Bool) (Cl : ℕ → ℕ → Bool) (i t : ℕ) : Bool :=
  if i = 1 then true else if i = 2 then nf else if i < 3 + a then Fl (i - 3)
  else Cl (numberAt n t 0 d) (i - 3 - a)

private def nbF (a d ρ j b : ℕ) : Fm :=
  if ρ ≤ j then shiftPn d (.rel (3 + a + b)) (j - ρ) else shiftMn d (.rel (3 + a + b)) (ρ - j)

private def nbT (N d ρ : ℕ) (Cl : ℕ → ℕ → Bool) (x j b : ℕ) : Bool :=
  decide (ρ ≤ x + j ∧ x + j < N ^ d + ρ) && Cl (x + j - ρ) b

private theorem nbF_truth {n r d a ρ m : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (j b t : ℕ) (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (nbF a d ρ j b) t = nbT n d ρ Cl (numberAt n t 0 d) j b := by
  have hφ : ∀ s, s < n ^ r → truth n m (sem n d a nf Fl Cl) (.rel (3 + a + b)) s =
      (fun x => Cl x b) (numberAt n s 0 d) := by
    intro s _
    simp only [truth, sem]
    rw [if_neg (show ¬ 3 + a + b = 1 by omega), if_neg (show ¬ 3 + a + b = 2 by omega), if_neg (show ¬ 3 + a + b < 3 + a by omega),
      show 3 + a + b - 3 - a = b by omega]
  have hlt := numberAt_lt hn t 0 d
  unfold nbF nbT
  split
  · rename_i h
    rw [shiftPn_truth hn hd hr _ (fun x => Cl x b) hφ _ t ht,
      show numberAt n t 0 d + (j - ρ) = numberAt n t 0 d + j - ρ by omega]
    congr 1
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)
  · rename_i h
    rw [shiftMn_truth hn hd hr _ (fun x => Cl x b) hφ _ t ht,
      show numberAt n t 0 d - (ρ - j) = numberAt n t 0 d + j - ρ by omega]
    congr 1
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)

private theorem nbF_valid {r d a c ρ : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (j b : ℕ)
    (hb : b < c) : valid r (a + c + 2) (nbF a d ρ j b) := by
  have hφ : valid r (a + c + 2) (.rel (3 + a + b)) := ⟨by omega, by omega⟩
  unfold nbF
  split
  · exact shiftPn_valid hd hr hφ _
  · exact shiftMn_valid hd hr hφ _

private theorem divmod_pair {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem pair_lt {M c j b : ℕ} (hj : j < M) (hb : b < c) : j * c + b < M * c := by
  have : (j + 1) * c ≤ M * c := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private def probeF (a c d ρ : ℕ) (Pj : (ℕ → Bool) → Bool) : Fm :=
  close 0 (boolFn ((2 * ρ + 1) * c) Pj (fun x => nbF a d ρ (x / c) (x % c))) d

private theorem probeF_truth {n r d a c ρ m : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (Pj : (ℕ → Bool) → Bool) (t : ℕ)
    (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (probeF a c d ρ Pj) t =
      (List.range (n ^ d)).any (fun x => Pj (fun i => if i < (2 * ρ + 1) * c then
        nbT n d ρ Cl x (i / c) (i % c) else false)) := by
  apply Bool.eq_iff_iff.mpr
  unfold probeF
  rw [closeA_truth hn ht (by omega) _ (fun x _ => Pj (fun i => if i < (2 * ρ + 1) * c then
        nbT n d ρ Cl x (i / c) (i % c) else false))
    (fun s hs => by
      rw [boolFn_truth]
      congr 1
      funext i
      split
      · rw [nbF_truth hn hd hr _ _ s hs]
      · rfl)]
  simp only [List.any_eq_true, List.mem_range]

private theorem probeF_valid {r d a c ρ : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (Pj : (ℕ → Bool) → Bool) : valid r (a + c + 2) (probeF a c d ρ Pj) := by
  unfold probeF
  refine close_valid (by omega) (boolFn_valid (by omega) _ _ _ fun i hi => ?_)
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hi
    · exact h
  exact nbF_valid hd hr _ _ (Nat.mod_lt _ hc)

private def inrF (z : ℕ) : ℕ → Fm
  | 0 => TT
  | k + 1 => .both (inrF z k) (.neg (.ex z (.lt k z)))

private theorem isMax_truth {n m z k : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hk : k < z) (t : ℕ) :
    truth n m σ (.neg (.ex z (.lt k z))) t = true ↔ dig n t (k + 1) = n - 1 := by
  have hd := digit_lt hn t (k + 1)
  have hset (v : ℕ) (hv : v < n) :
      decide (dig n (setDig n t (z + 1) v) (k + 1) < dig n (setDig n t (z + 1) v) (z + 1)) =
        decide (dig n t (k + 1) < v) := by
    rw [dig_set hn hv, dig_set hn hv, if_neg (show ¬ z = k by omega), if_pos rfl]
  simp only [truth, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  constructor
  · intro h
    by_contra hne
    have := h (n - 1) (by omega)
    rw [hset (n - 1) (by omega)] at this
    simp at this
    omega
  · intro h v hv
    rw [hset v hv]
    simp
    omega

private theorem inrF_truth {n m z : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (t : ℕ) :
    ∀ k, k ≤ z → (truth n m σ (inrF z k) t = true ↔ ∀ j, j < k → dig n t (j + 1) = n - 1)
  | 0, _ => by simp [inrF, TT_truth]
  | k + 1, hk => by
    have ih := inrF_truth (σ := σ) (m := m) (z := z) hn t k (by omega)
    have hmax := isMax_truth (σ := σ) (m := m) hn (show k < z by omega) t
    change (truth n m σ (inrF z k) t && truth n m σ (.neg (.ex z (.lt k z))) t) = true ↔ _
    rw [Bool.and_eq_true, ih, hmax]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h1 j h
      · subst h; exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (by omega)⟩

private theorem inrF_valid {r K z : ℕ} (hz : z < r) : ∀ k, k ≤ z → valid r K (inrF z k)
  | 0, _ => by simp [inrF, TT, valid]; omega
  | k + 1, hk => ⟨inrF_valid hz k (by omega), hz, by omega, hz⟩

private theorem value_zero_iff {n : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j < n) :
    ∀ e, value n f e = 0 ↔ ∀ j, j < e → f j = n - 1
  | 0 => by simp [value]
  | e + 1 => by
    rw [value_succ, Nat.add_eq_zero_iff, Nat.mul_eq_zero, value_zero_iff f hf e]
    have hfe := hf e
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h2 j h
        · subst h; omega
    · intro h
      exact ⟨by have := h e (by omega); omega, Or.inr fun j hj => h j (by omega)⟩

private theorem init_arith {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (hf : ∀ j, f j < n) (e : ℕ) :
    (value n f (e + 1 + 1) < n * n ↔ value n f e = 0) ∧
    (value n f e = 0 → (n * n - 1 - value n f (e + 1 + 1)) / n = f e ∧
      (n * n - 1 - value n f (e + 1 + 1)) % n = f (e + 1)) := by
  rw [value_succ, value_succ]
  have h0 := hf e
  have h1 := hf (e + 1)
  generalize value n f e = V
  generalize hA : n - 1 - f (e + 1) = A
  generalize hB : n - 1 - f e = B
  have hAn : A < n := by omega
  have hBn : B + 1 ≤ n := by omega
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hV
    have hV1 : 1 ≤ V := by omega
    have : n * n ≤ n * (B + n * V) := Nat.mul_le_mul_left n (by nlinarith)
    omega
  · subst h
    have : n * (B + 1) ≤ n * n := Nat.mul_le_mul_left n hBn
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [Nat.mul_zero, Nat.add_zero]
    omega
  · subst h
    simp only [Nat.mul_zero, Nat.add_zero]
    have e1 : A + f (e + 1) + 1 = n := by omega
    have e2 : B + f e + 1 = n := by omega
    have e3 : n * B + n * f e + n = n * n := by
      rw [← Nat.mul_add, ← Nat.mul_succ, Nat.succ_eq_add_one, e2]
    have key : n * n - 1 - (A + n * B) = f (e + 1) + n * f e := by
      generalize n * B = X at e3 ⊢
      generalize n * f e = Y at e3 ⊢
      generalize n * n = Z at e3 ⊢
      omega
    rw [key]
    exact ⟨join_div hn h1, join_mod h1⟩

private def initF (d z : ℕ) (gb : Bool → Bool → Bool) : Fm :=
  boolFn 2 (fun v => gb (v 0) (v 1))
    (fun i => if i = 0 then .both (inrF z (d - 2)) (.E (d - 2) (d - 1)) else inrF z (d - 2))

private theorem initF_truth {n m d z : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hd : 2 ≤ d)
    (hz : d ≤ z) (gb : Bool → Bool → Bool) (t : ℕ) :
    truth n m σ (initF d z gb) t =
      gb (decide (numberAt n t 0 d < n * n) &&
          adj m ((n * n - 1 - numberAt n t 0 d) / n) ((n * n - 1 - numberAt n t 0 d) % n))
        (decide (numberAt n t 0 d < n * n)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 + 1 := ⟨d - 2, by omega⟩
  let f : ℕ → ℕ := fun j => dig n t (0 + j + 1)
  have hf : ∀ j, f j < n := fun j => digit_lt hn t _
  have hpos : numberAt n t 0 (e + 1 + 1) = value n f (e + 1 + 1) := rfl
  have hA := init_arith hn f hf e
  have hinr : truth n m σ (inrF z (e + 1 + 1 - 2)) t =
      decide (numberAt n t 0 (e + 1 + 1) < n * n) := by
    apply Bool.eq_iff_iff.mpr
    rw [show e + 1 + 1 - 2 = e by omega, inrF_truth hn t e (by omega), decide_eq_true_iff, hpos,
      hA.1, value_zero_iff f hf e]
    simp [f]
  unfold initF
  rw [boolFn_truth]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, if_true, if_pos rfl,
    show ¬ (1 : ℕ) = 0 by omega, if_false, truth, hinr]
  congr 1
  by_cases hlt : numberAt n t 0 (e + 1 + 1) < n * n
  · have hz0 : value n f e = 0 := hA.1.mp (hpos ▸ hlt)
    obtain ⟨hq, hr⟩ := hA.2 hz0
    rw [hpos, hq, hr]
    simp [hpos ▸ hlt, f, show e + 1 + 1 - 2 = e by omega, show e + 1 + 1 - 1 = e + 1 by omega]
  · simp [hlt]

private theorem initF_valid {r K d : ℕ} (hd : 2 ≤ d) (hr : 2 * d + 1 ≤ r) (gb : Bool → Bool → Bool) :
    valid r K (initF d (2 * d) gb) := by
  unfold initF
  refine boolFn_valid (by omega) _ _ _ fun i _ => ?_
  have hi := inrF_valid (K := K) (show 2 * d < r by omega) (d - 2) (by omega)
  split
  · exact ⟨hi, by omega, by omega⟩
  · exact hi

private def blocks : ℕ → List Fm → List Rule
  | _, [] => []
  | k, f :: fs => rules k f ++ blocks (k + size f) fs

private def resPos (k : ℕ) (fs : List Fm) (j : ℕ) : ℕ := k + ((fs.take (j + 1)).map size).sum

private theorem blocks_length : ∀ (k : ℕ) (fs : List Fm), (blocks k fs).length = (fs.map size).sum
  | _, [] => rfl
  | k, f :: fs => by
    simp only [blocks, List.length_append, rules_length, blocks_length (k + size f) fs,
      List.map_cons, List.sum_cons]

private theorem blocks_wf {r D K : ℕ} : ∀ (k : ℕ) (fs : List Fm), K ≤ k →
    (∀ f ∈ fs, valid r K f) → wfAux r D true k (blocks k fs) = true
  | _, [], _, _ => by simp [blocks, wfAux]
  | k, f :: fs, hk, hv => by
    simp only [blocks, wf_append, rules_length, Bool.and_eq_true]
    exact ⟨rules_wf f hk (hv f (by simp)),
      blocks_wf (k + size f) fs (by omega) (fun g hg => hv g (by simp [hg]))⟩

private theorem blocks_eval {n r m K : ℕ} {prv : List ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) :
    ∀ (fs : List Fm) (cur : List ℕ), K ≤ cur.length → (∀ f ∈ fs, valid r K f) →
    (∀ i, 1 ≤ i → i ≤ K → getRel cur i = maskOf (n ^ r) (σ i)) →
    ∀ j, j < fs.length →
      getRel (grow n r m prv cur (blocks cur.length fs)) (resPos cur.length fs j) =
        maskOf (n ^ r) (truth n m σ (fs.getD j (.rel 0)))
  | [], _, _, _, _, j, hj => by simp at hj
  | f :: fs, cur, hK, hv, hσ, j, hj => by
    let cur' := grow n r m prv cur (rules cur.length f)
    have hlen : cur'.length = cur.length + size f := by simp [cur', grow_length, rules_length]
    have hf := rules_eval f (prv := prv) (m := m) hn hK (hv f (by simp)) hσ
    have hσ' : ∀ i, 1 ≤ i → i ≤ K → getRel cur' i = maskOf (n ^ r) (σ i) := fun i h1 h2 =>
      (grow_get n r m prv cur (rules cur.length f) h1 (by omega)).trans (hσ i h1 h2)
    simp only [blocks, grow_append]
    change getRel (grow n r m prv cur' (blocks (cur.length + size f) fs)) _ = _
    rw [← hlen]
    cases j with
    | zero =>
      have hp : resPos cur.length (f :: fs) 0 = cur'.length := by
        simp [resPos, hlen]
      have hsz := size_pos f
      rw [hp, grow_get n r m prv cur' _ (by omega) le_rfl, hlen, hf]
      rfl
    | succ j =>
      have hp : resPos cur.length (f :: fs) (j + 1) = resPos cur'.length fs j := by
        simp [resPos, hlen, List.take_succ_cons, Nat.add_assoc]
      rw [hp, blocks_eval hn fs cur' (by omega) (fun g hg => hv g (by simp [hg])) hσ' j
        (by simpa using hj)]
      rfl

private theorem sum_take_le (fs : List Fm) (k : ℕ) :
    ((fs.take k).map size).sum ≤ (fs.map size).sum := by
  calc ((fs.take k).map size).sum
      ≤ ((fs.take k).map size).sum + ((fs.drop k).map size).sum := Nat.le_add_right _ _
    _ = (fs.map size).sum := by rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem grow_prevs (n r m : ℕ) (prv : List ℕ) :
    ∀ (cur l : List ℕ), grow n r m prv cur (l.map Rule.prev) = cur ++ l.map (getRel prv)
  | cur, [] => by simp [grow]
  | cur, i :: l => by
    change grow n r m prv (cur ++ [evalRule n r m prv cur (.prev i)]) (l.map Rule.prev) = _
    rw [grow_prevs n r m prv _ l]
    simp [evalRule]

private theorem wf_prevs {r D : ℕ} (o : Bool) :
    ∀ (j : ℕ) (l : List ℕ), (∀ i ∈ l, 1 ≤ i ∧ i ≤ D) → wfAux r D o j (l.map Rule.prev) = true
  | _, [], _ => by simp [wfAux]
  | j, i :: l, h => by
    simp only [List.map_cons, wfAux, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h i (by simp), wf_prevs o (j + 1) l (fun x hx => h x (by simp [hx]))⟩

private def stIdx (fs : List Fm) : List ℕ := (List.range fs.length).map (resPos (fs.length + 2) fs)

private def tmpl (fs : List Fm) : List Rule :=
  .eq 1 1 :: .prev 1 :: ((stIdx fs).map Rule.prev ++ blocks (fs.length + 2) fs)

private theorem tmpl_length (fs : List Fm) :
    (tmpl fs).length = fs.length + 2 + (fs.map size).sum := by
  simp [tmpl, stIdx, blocks_length]
  omega

private theorem resPos_bounds (fs : List Fm) (j : ℕ) (hj : j < fs.length) :
    1 ≤ resPos (fs.length + 2) fs j ∧ resPos (fs.length + 2) fs j ≤ (tmpl fs).length := by
  have := sum_take_le fs (j + 1)
  rw [tmpl_length]
  simp only [resPos]
  omega

private theorem tmpl_wf {r : ℕ} (hr : 1 ≤ r) (fs : List Fm)
    (hv : ∀ f ∈ fs, valid r (fs.length + 2) f) : WellFormed r true (tmpl fs) = true := by
  unfold WellFormed
  simp only [tmpl, List.isEmpty_cons, Bool.not_false, Bool.true_and, wfAux, wf_append,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by simp⟩, ?_, ?_⟩
  · apply wf_prevs
    intro i hi
    simp only [stIdx, List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact resPos_bounds fs j hj
  · have hk : 0 + 1 + 1 + ((stIdx fs).map Rule.prev).length = fs.length + 2 := by
      simp [stIdx]; omega
    rw [hk]
    exact blocks_wf _ _ le_rfl hv

private theorem tmpl_round {n r m : ℕ} (hn : 0 < n) (fs : List Fm) (prv : List ℕ)
    (σ : ℕ → ℕ → Bool) (hv : ∀ f ∈ fs, valid r (fs.length + 2) f)
    (h1 : ∀ t, σ 1 t = true)
    (h2 : getRel prv 1 = maskOf (n ^ r) (σ 2))
    (hs : ∀ j, j < fs.length →
      getRel prv (resPos (fs.length + 2) fs j) = maskOf (n ^ r) (σ (3 + j))) :
    getRel (round n r m (tmpl fs) prv) 1 = maskOf (n ^ r) (fun _ => true) ∧
    ∀ j, j < fs.length → getRel (round n r m (tmpl fs) prv) (resPos (fs.length + 2) fs j) =
      maskOf (n ^ r) (truth n m σ (fs.getD j (.rel 0))) := by
  let cur0 : List ℕ := [evalRule n r m prv [] (.eq 1 1), evalRule n r m prv [evalRule n r m prv [] (.eq 1 1)] (.prev 1)] ++
    (stIdx fs).map (getRel prv)
  have hround : round n r m (tmpl fs) prv = grow n r m prv cur0 (blocks (fs.length + 2) fs) := by
    change grow n r m prv [] (tmpl fs) = _
    simp only [tmpl]
    change grow n r m prv [] ([.eq 1 1, .prev 1] ++ ((stIdx fs).map Rule.prev ++
      blocks (fs.length + 2) fs)) = _
    rw [grow_append, grow_append, grow_prevs]
    rfl
  have hlen : cur0.length = fs.length + 2 := by simp [cur0, stIdx]
  have hfull : evalRule n r m prv [] (.eq 1 1) = maskOf (n ^ r) (fun _ => true) := by
    simp only [evalRule]
    exact mask_congr fun t _ => by simp
  have hσ : ∀ i, 1 ≤ i → i ≤ fs.length + 2 → getRel cur0 i = maskOf (n ^ r) (σ i) := by
    intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
    · subst h
      simp only [cur0, getRel]
      rw [show (1 : ℕ) - 1 = 0 by rfl]
      simp only [List.cons_append, List.getD_cons_zero]
      rw [hfull]
      exact mask_congr fun t _ => (h1 t).symm
    · subst h
      simp only [cur0, getRel]
      simp only [List.cons_append, show (2 : ℕ) - 1 = 0 + 1 by rfl, List.getD_cons_succ,
        List.getD_cons_zero, evalRule]
      exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
      have hj : j < fs.length := by omega
      simp only [cur0, getRel]
      simp only [List.cons_append, show 3 + j - 1 = j + 1 + 1 by omega, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD]
      simp [stIdx, hj]
      exact hs j hj
  rw [hround]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [grow_get n r m prv cur0 _ le_rfl (by omega)]
    simp [cur0, getRel, hfull]
  · have := blocks_eval (prv := prv) (m := m) (K := fs.length + 2) hn fs cur0 (by omega) hv hσ j hj
    rw [hlen] at this
    exact this

private theorem iter_succ' (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), iter n r m T (k + 1) s = round n r m T (iter n r m T k s)
  | 0, s => rfl
  | k + 1, s => by
    change iter n r m T (k + 1) (round n r m T s) = _
    rw [iter_succ' n r m T k]
    rfl

private def flagIn (a c d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (x : ℕ) : Fm :=
  if x < a then .rel (3 + x) else probeF a c d ρ (Pv (x - a))

private def cellIn (a c q d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (x : ℕ) : Fm :=
  if x < a + q then flagIn a c d ρ Pv x else nbF a d ρ ((x - a - q) / c) ((x - a - q) % c)

private def iteF (b x y : Fm) : Fm := .either (.both b x) (.both (.neg b) y)

private def stateF (a c q d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (FV GV : ℕ → (ℕ → Bool) → Bool)
    (f0v : ℕ → Bool) (g0v : ℕ → Bool → Bool → Bool) (j : ℕ) : Fm :=
  if j < a then
    iteF (.rel 2) (boolFn (a + q) (FV j) (flagIn a c d ρ Pv)) (if f0v j then TT else FF)
  else
    iteF (.rel 2) (boolFn (a + q + (2 * ρ + 1) * c) (GV (j - a)) (cellIn a c q d ρ Pv))
      (initF d (2 * d) (g0v (j - a)))

private def PvOf {q c ρ : ℕ} (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (j : ℕ)
    (v : ℕ → Bool) : Bool :=
  if h : j < q then P ⟨j, h⟩ (fun j' b' => v (j'.val * c + b'.val)) else false

private def FVOf {a q : ℕ} (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (i : ℕ)
    (v : ℕ → Bool) : Bool :=
  if h : i < a then F (fun i' => v i'.val) (fun j => v (a + j.val)) ⟨i, h⟩ else false

private def GVOf {a q c ρ : ℕ}
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (b : ℕ) (v : ℕ → Bool) : Bool :=
  if h : b < c then
    G (fun i => v i.val) (fun j => v (a + j.val)) (fun j' b' => v (a + q + (j'.val * c + b'.val)))
      ⟨b, h⟩
  else false

private def f0Of {a : ℕ} (f0 : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then f0 ⟨i, h⟩ else false

private def g0Of {c : ℕ} (g0 : Bool → Bool → Fin c → Bool) (b : ℕ) (u w : Bool) : Bool :=
  if h : b < c then g0 u w ⟨b, h⟩ else false

private def fsOf (a c q d ρ : ℕ) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) : List Fm :=
  (List.range (a + c)).map (stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0))

private theorem fsOf_length (a c q d ρ : ℕ) P F G f0 g0 :
    (fsOf a c q d ρ P F G f0 g0).length = a + c := by simp [fsOf]

private theorem fsOf_getD (a c q d ρ : ℕ) P F G f0 g0 (j : ℕ) (hj : j < a + c) :
    (fsOf a c q d ρ P F G f0 g0).getD j (.rel 0) =
      stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j := by
  simp [fsOf, List.getD_eq_getElem?_getD, hj]

private theorem fsOf_valid {a c q d ρ r : ℕ} (hd : 2 ≤ d) (hr : 2 * d + 1 ≤ r) P F G f0 g0 :
    ∀ f ∈ fsOf a c q d ρ P F G f0 g0, valid r ((fsOf a c q d ρ P F G f0 g0).length + 2) f := by
  rw [fsOf_length]
  intro f hf
  simp only [fsOf, List.mem_map, List.mem_range] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  have h2 : valid r (a + c + 2) (.rel 2) := ⟨by omega, by omega⟩
  have hfl : ∀ x, x < a + q → valid r (a + c + 2) (flagIn a c d ρ (PvOf P) x) := by
    intro x _
    unfold flagIn
    split
    · exact ⟨by omega, by omega⟩
    · exact probeF_valid (by omega) hr _
  unfold stateF
  split
  · refine ⟨⟨h2, boolFn_valid (by omega) _ _ _ hfl⟩, ⟨h2, ?_⟩⟩
    split <;> simp [TT, FF, valid] <;> omega
  · refine ⟨⟨h2, boolFn_valid (by omega) _ _ _ fun x hx => ?_⟩, ⟨h2, initF_valid hd hr _⟩⟩
    unfold cellIn
    split
    · exact hfl x (by omega)
    · have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp at hx; omega
        · exact h
      exact nbF_valid (by omega) hr _ _ (Nat.mod_lt _ hc)

private theorem sem_one {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (t : ℕ) :
    sem n d a nf Fl Cl 1 t = true := by simp [sem]

private theorem sem_two {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (t : ℕ) :
    sem n d a nf Fl Cl 2 t = nf := by simp [sem]

private theorem sem_flag {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (i t : ℕ)
    (hi : i < a) : sem n d a nf Fl Cl (3 + i) t = Fl i := by
  simp only [sem]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 3 + i - 3 = i by omega]

private theorem sem_cell {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (b t : ℕ) :
    sem n d a nf Fl Cl (3 + (a + b)) t = Cl (numberAt n t 0 d) b := by
  simp only [sem]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + (a + b) - 3 - a = b by omega]

private theorem iteF_truth {n m d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (X Y : Fm) (t : ℕ) :
    truth n m (sem n d a nf Fl Cl) (iteF (.rel 2) X Y) t =
      if nf then truth n m (sem n d a nf Fl Cl) X t else truth n m (sem n d a nf Fl Cl) Y t := by
  simp only [iteF, truth, sem_two]
  cases nf <;> simp

private theorem flagIn_truth {n r m d a c ρ : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (Pv : ℕ → (ℕ → Bool) → Bool) (x t : ℕ)
    (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (flagIn a c d ρ Pv x) t =
      if x < a then Fl x else (List.range (n ^ d)).any (fun y => Pv (x - a) (fun i =>
        if i < (2 * ρ + 1) * c then nbT n d ρ Cl y (i / c) (i % c) else false)) := by
  unfold flagIn
  split
  · rename_i h; simp only [truth]; exact sem_flag x t h
  · exact probeF_truth hn hd hr _ t ht

private theorem probe_P {n d c q ρ : ℕ} (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (Cl : ℕ → ℕ → Bool) (j : Fin q) :
    (List.range (n ^ d)).any (fun y => PvOf P j.val (fun i =>
        if i < (2 * ρ + 1) * c then nbT n d ρ Cl y (i / c) (i % c) else false)) =
      (List.range (n ^ d)).any (fun p => P j (fun j' b =>
        decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && Cl (p + j'.val - ρ) b.val)) := by
  congr 1
  funext y
  unfold PvOf
  rw [dif_pos j.isLt]
  congr 1
  funext j' b
  dsimp only
  rw [if_pos (pair_lt j'.isLt b.isLt), (divmod_pair b.isLt).1, (divmod_pair b.isLt).2]
  rfl

private theorem mask_const (N : ℕ) (b : Bool) :
    maskOf N (fun _ => b) = if b = true then 2 ^ N - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [mask_bit]
  cases b
  · simp
  · simp [Nat.testBit_two_pow_sub_one]

private theorem mask_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  simpa using mask_const N false

private theorem getRel_zeros (T : List Rule) (i : ℕ) : getRel (T.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i - 1]? <;> rfl

private theorem pos_eq (n d t : ℕ) :
    numberAt n t 0 d = (List.range d).foldl (fun acc j => acc * n + (n - 1 - dig n t (j + 1))) 0 := by
  simp [numberAt, value]

private theorem main_aux (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool)
    (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (d : ℕ) (hd : 2 ≤ d) (n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool)
    (hn : 1 ≤ n) (h0 : fl 0 = f0)
    (hinit : ∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) &&
      adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n)))
    (hF : ∀ k : ℕ, fl (k + 1) = F (fl k) (fun j => (List.range (n ^ d)).any (fun p =>
      P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b))))
    (hG : ∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (fun j => (List.range (n ^ d)).any (fun p =>
      P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b)))
      (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b))
    (k : ℕ) :
    (∀ i : Fin a, getRel (iter n (2 * d + 1) m (tmpl (fsOf a c q d ρ P F G f0 g0)) (k + 1)
        ((tmpl (fsOf a c q d ρ P F G f0 g0)).map fun _ => 0))
        (resPos ((fsOf a c q d ρ P F G f0 g0).length + 2) (fsOf a c q d ρ P F G f0 g0) i.val) =
        (if fl k i = true then 2 ^ (n ^ (2 * d + 1)) - 1 else 0)) ∧
    (∀ b : Fin c, getRel (iter n (2 * d + 1) m (tmpl (fsOf a c q d ρ P F G f0 g0)) (k + 1)
        ((tmpl (fsOf a c q d ρ P F G f0 g0)).map fun _ => 0))
        (resPos ((fsOf a c q d ρ P F G f0 g0).length + 2) (fsOf a c q d ρ P F G f0 g0) (a + b.val)) =
        maskOf (n ^ (2 * d + 1)) (fun t => ce k ((List.range d).foldl
          (fun acc j => acc * n + (n - 1 - dig n t (j + 1))) 0) b)) := by
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hr : 2 * d + 1 ≤ 2 * d + 1 := le_rfl
  set fs := fsOf a c q d ρ P F G f0 g0 with hfs
  set T := tmpl fs with hT
  have hlen : fs.length = a + c := fsOf_length a c q d ρ P F G f0 g0
  have hv := fsOf_valid (r := 2 * d + 1) hd hr P F G f0 g0
  let Flk : ℕ → ℕ → Bool := fun k i => if h : i < a then fl k ⟨i, h⟩ else false
  let Clk : ℕ → ℕ → ℕ → Bool := fun k p b => if h : b < c then ce k p ⟨b, h⟩ else false

  have hprobe : ∀ (nf : Bool) (k : ℕ) (j : Fin q) (t : ℕ), t < n ^ (2 * d + 1) →
      truth n m (sem n d a nf (Flk k) (Clk k)) (flagIn a c d ρ (PvOf P) (a + j.val)) t =
        (List.range (n ^ d)).any (fun p => P j (fun j' b =>
          decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b)) := by
    intro nf k j t ht
    rw [flagIn_truth hn0 hd1 hr _ _ t ht, if_neg (by omega), Nat.add_sub_cancel_left,
      probe_P P (Clk k) j]
    congr 1
    funext p
    congr 1
    funext j' b
    simp [Clk, b.isLt]
  have hflag : ∀ (nf : Bool) (k : ℕ) (i : Fin a) (t : ℕ), t < n ^ (2 * d + 1) →
      truth n m (sem n d a nf (Flk k) (Clk k)) (flagIn a c d ρ (PvOf P) i.val) t = fl k i := by
    intro nf k i t ht
    rw [flagIn_truth hn0 hd1 hr _ _ t ht, if_pos i.isLt]
    simp [Flk, i.isLt]
  have key : ∀ k, getRel (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0)) 1 =
        maskOf (n ^ (2 * d + 1)) (fun _ => true) ∧
      ∀ j, j < a + c → getRel (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0))
        (resPos (fs.length + 2) fs j) =
        maskOf (n ^ (2 * d + 1)) (sem n d a true (Flk k) (Clk k) (3 + j)) := by
    intro k
    induction k with
    | zero =>
      have hR := tmpl_round (m := m) hn0 fs (T.map fun _ => 0)
        (sem n d a false (fun _ => false) (fun _ _ => false)) hv sem_one
        (by rw [getRel_zeros]; rw [mask_congr (fun t _ => sem_two t)]; exact (mask_false _).symm)
        (fun j hj => by
          rw [getRel_zeros, mask_congr (q := fun _ => false) (fun t _ => by
            simp only [sem, if_neg (show ¬ 3 + j = 1 by omega), if_neg (show ¬ 3 + j = 2 by omega)]
            split <;> rfl)]
          exact (mask_false _).symm)
      refine ⟨hR.1, fun j hj => ?_⟩
      have hget : fs.getD j (.rel 0) =
          stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j :=
        fsOf_getD a c q d ρ P F G f0 g0 j hj
      have h2 := hR.2 j (by omega)
      rw [hget] at h2
      refine h2.trans (mask_congr fun t ht => ?_)
      unfold stateF
      split
      · rename_i hja
        rw [iteF_truth]
        simp only [Bool.false_eq_true, ite_false]
        rw [sem_flag j t hja]
        have hf0 : Flk 0 j = f0Of f0 j := by simp [Flk, f0Of, hja, h0]
        rw [hf0]
        cases h : f0Of f0 j <;> simp [TT_truth, FF_truth]
      · rename_i hja
        obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
        have hb : b < c := by omega
        rw [iteF_truth]
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.add_sub_cancel_left, initF_truth hn0 hd (by omega), sem_cell]
        simp only [Clk, dif_pos hb, g0Of]
        rw [hinit _ (numberAt_lt hn0 t 0 d)]
    | succ k ih =>
      have hR := tmpl_round (m := m) hn0 fs (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0))
        (sem n d a true (Flk k) (Clk k)) hv sem_one
        (by rw [ih.1]; exact mask_congr fun t _ => (sem_two t).symm)
        (fun j hj => ih.2 j (by omega))
      rw [iter_succ' n (2 * d + 1) m T (k + 1)]
      refine ⟨hR.1, fun j hj => ?_⟩
      have hget : fs.getD j (.rel 0) =
          stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j :=
        fsOf_getD a c q d ρ P F G f0 g0 j hj
      have h2 := hR.2 j (by omega)
      rw [hget] at h2
      refine h2.trans (mask_congr fun t ht => ?_)
      unfold stateF
      split
      · rename_i hja
        rw [iteF_truth]
        simp only [ite_true]
        rw [boolFn_truth, sem_flag j t hja]
        simp only [FVOf, dif_pos hja, Flk]
        rw [hF k]
        congr 1
        · funext i
          rw [if_pos (by omega : i.val < a + q)]
          exact hflag true k i t ht
        · funext j'
          rw [if_pos (by omega : a + j'.val < a + q)]
          exact hprobe true k j' t ht
      · rename_i hja
        obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
        have hb : b < c := by omega
        rw [iteF_truth]
        simp only [ite_true]
        rw [boolFn_truth, sem_cell, Nat.add_sub_cancel_left]
        simp only [GVOf, dif_pos hb, Clk]
        rw [hG k _ (numberAt_lt hn0 t 0 d)]
        congr 1
        · funext i
          rw [if_pos (by omega : i.val < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_pos (by omega : i.val < a + q)]
          exact hflag true k i t ht
        · funext j'
          rw [if_pos (by omega : a + j'.val < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_pos (by omega : a + j'.val < a + q)]
          exact hprobe true k j' t ht
        · funext j' b'
          have hpl := pair_lt (M := 2 * ρ + 1) j'.isLt b'.isLt
          rw [if_pos (by omega : a + q + (j'.val * c + b'.val) < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_neg (by omega : ¬ a + q + (j'.val * c + b'.val) < a + q),
            show a + q + (j'.val * c + b'.val) - a - q = j'.val * c + b'.val by omega,
            (divmod_pair b'.isLt).1, (divmod_pair b'.isLt).2, nbF_truth hn0 hd1 hr _ _ t ht]
          simp [nbT, Clk, b'.isLt]
  obtain ⟨_, h2⟩ := key k
  refine ⟨fun i => ?_, fun b => ?_⟩
  · rw [h2 i.val (by omega), mask_congr (q := fun _ => fl k i) (fun t _ => by
      rw [sem_flag i.val t i.isLt]; simp [Flk, i.isLt]), mask_const]
  · rw [h2 (a + b.val) (by omega)]
    apply mask_congr
    intro t _
    rw [sem_cell, ← pos_eq]
    simp [Clk, b.isLt]

end PEqualNP.Outside.L_lib_25473_aux.A

namespace PEqualNP.Outside.L_lib_25473_aux.B

inductive Instr
  | push (k : ℕ) (tbl : List ℕ) (next : ℕ)
  | pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | load (tbl : List ℕ) (next : ℕ)
  | branch (tbl : List ℕ) (next₁ next₂ : ℕ)
  | goto (tbl : List ℕ)
  | halt
  deriving DecidableEq, Repr

structure Cfg where
  pc : Option ℕ
  state : ℕ
  stk : List (List ℕ)
  deriving DecidableEq, Repr

def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1

def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | .push k tbl next => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | .pop k tbl w next =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | .peek k tbl w next => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | .load tbl next => ⟨some next, tbl.getD v 0, S⟩
  | .branch tbl next₁ next₂ => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | .goto tbl => ⟨some (tbl.getD v 0), v, S⟩
  | .halt => ⟨none, v, S⟩

def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk

structure Code where
  prog : List Instr
  nstk : ℕ
  pc₀ : ℕ
  state₀ : ℕ
  kin : ℕ
  kout : ℕ
  deriving DecidableEq, Repr

def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out

open Turing

def symIn : Bool ⊕ Bool → ℕ
  | Sum.inl false => 0 | Sum.inl true => 1 | Sum.inr false => 2 | Sum.inr true => 3

def bitCode (b : Bool) : ℕ := if b then 1 else 0

def symOut : ℕ → Bool ⊕ Bool
  | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true

theorem symOut_symIn (x : Bool ⊕ Bool) : symOut (symIn x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

theorem symIn_lt (x : Bool ⊕ Bool) : symIn x < 4 := by
  rcases x with (_ | _) | (_ | _) <;> simp [symIn]

theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]

theorem step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]

theorem iterate_step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) (t : ℕ) :
    (step P)^[t] c = c :=
  Function.iterate_fixed (step_of_pc_none P c h) t

theorem Code.outputsWithin_mono (c : Code) (input : List ℕ) {t t' : ℕ} (h : t ≤ t')
    (out : List ℕ) : c.outputsWithin input t out → c.outputsWithin input t' out := by
  intro ho
  have hrun : c.run input t' = c.run input t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ ho.1 s
  unfold Code.outputsWithin
  rw [hrun]
  exact ho

section Flatten

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)

def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p

theorem Placed.get {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : L[p]? = some q := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := subs_head q
  rw [ht]
  simp

theorem Placed.le {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : p + (subs q).length ≤ L.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem Placed.sub {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q r : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) (X Y : List (TM2.Stmt Γ Λ σ)) (hq : subs q = q :: (X ++ subs r ++ Y)) :
    Placed L (p + 1 + X.length) r := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  refine ⟨A ++ q :: X, Y ++ B, ?_, ?_⟩
  · rw [hq]; simp
  · simp; omega

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.tail l₂.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {l₁ : List α} {y : β}
    (h : List.Forall₂ R l₁ [y]) : ∃ s, l₁ = [s] ∧ R s y := by
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩

theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩

end Flatten

structure Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) where
  M : Λ → TM2.Stmt Γ Λ σ
  nσ : ℕ
  nσ_pos : 0 < nσ
  num : σ → ℕ
  σof : ℕ → σ
  σof_num : ∀ v, σof (num v) = v
  num_lt : ∀ v, num v < nσ
  nK : ℕ
  numK : K → ℕ
  numK_lt : ∀ k, numK k < nK
  numK_inj : Function.Injective numK
  L : List (TM2.Stmt Γ Λ σ)
  start : Λ → ℕ
  placed_start : ∀ l, Placed L (start l) (M l)
  k₀ : K
  inSym : ℕ → Γ k₀
  k₁ : K
  outBit : Γ k₁ → ℕ

namespace Env

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)

def W : ℕ := 4 + E.nσ * E.L.length + 1

theorem W_pos : 0 < E.W := by unfold W; omega

def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none

def decode (k : K) (s : ℕ) : Option (Γ k) :=
  match E.decS s with
  | some ⟨k', y⟩ => if h : k' = k then some (h ▸ y) else none
  | none => none

theorem decode_of_decS {k : K} {s : ℕ} {y : Γ k} (h : E.decS s = some ⟨k, y⟩) :
    E.decode k s = some y := by
  simp [decode, h]

theorem decode_in {s : ℕ} (h : s < 4) : E.decode E.k₀ s = some (E.inSym s) :=
  E.decode_of_decS (by simp [decS, h])

theorem decode_push {p : ℕ} {k : K} {f : σ → Γ k} {r : TM2.Stmt Γ Λ σ}
    (h : E.L[p]? = some (.push k f r)) {a : ℕ} (ha : a < E.nσ) :
    E.decode k (4 + (a + E.nσ * p)) = some (f (E.σof a)) := by
  apply E.decode_of_decS
  unfold decS
  have e : 4 + (a + E.nσ * p) - 4 = a + E.nσ * p := by omega
  have h4 : ¬ (4 + (a + E.nσ * p) < 4) := by omega
  simp only [h4, ↓reduceIte]
  rw [e, Nat.add_mul_div_left _ _ E.nσ_pos, Nat.div_eq_of_lt ha, zero_add, h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem decode_lt {k : K} {s : ℕ} {y : Γ k} (h : E.decode k s = some y) : s + 1 < E.W := by
  by_contra hc
  unfold W at hc
  have hd : E.decS s = none := by
    unfold decS
    have h1 : E.L.length ≤ (s - 4) / E.nσ := by
      rw [Nat.le_div_iff_mul_le E.nσ_pos, Nat.mul_comm]
      omega
    have h4 : ¬ (s < 4) := by omega
    simp only [h4, ↓reduceIte]
    rw [List.getElem?_eq_none h1]
  simp [decode, hd] at h

def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s

theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩

def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g

def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)

theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]

theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := by ring
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]

def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length

def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
  | .push k _ _ => .push (E.numK k) (E.tbl1 fun a => 4 + (a + E.nσ * p)) (p + 1)
  | .peek k f _ =>
    .peek (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .pop k f _ =>
    .pop (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .load f _ => .load (E.tbl1 fun a => E.num (f (E.σof a))) (p + 1)
  | .branch f q₁ _ =>
    .branch (E.tbl1 fun a => if f (E.σof a) then 1 else 0) (p + 1) (p + 1 + (subs q₁).length)
  | .goto f => .goto (E.tbl1 fun a => E.start (f (E.σof a)))
  | .halt => .branch [] E.L.length E.L.length

def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0

def P : List Instr :=
  E.L.mapIdx E.instrOf ++
    [.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
     .push (E.numK E.k₁) [0, 1] (E.L.length + 2),
     .halt]

theorem step_at {p : ℕ} {q : TM2.Stmt Γ Λ σ} (h : E.L[p]? = some q) (a : ℕ)
    (T : List (List ℕ)) : step E.P ⟨some p, a, T⟩ = exec (E.instrOf p q) a T := by
  have hp : p < E.L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have : E.P[p]? = some (E.instrOf p q) := by
    unfold P
    rw [List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx, h]
    rfl
  simp [step, this]

theorem step_fin (i : ℕ) (I : Instr)
    (h : [Instr.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
      Instr.push (E.numK E.k₁) [0, 1] (E.L.length + 2), Instr.halt][i]? = some I)
    (a : ℕ) (T : List (List ℕ)) : step E.P ⟨some (E.L.length + i), a, T⟩ = exec I a T := by
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]

def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
  T.length = E.nK ∧
    ∀ k, List.Forall₂ (fun s y => E.decode k s = some y) (T.getD (E.numK k) []) (S k)

variable {E}

theorem StkRel.set {T : List (List ℕ)} {S : ∀ k, List (Γ k)} (h : E.StkRel T S) (k : K)
    {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel (T.set (E.numK k) ns) (Function.update S k ys) := by
  refine ⟨by simp [h.1], fun k' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    have hlt : E.numK k' < T.length := by rw [h.1]; exact E.numK_lt k'
    simpa [List.getD_eq_getElem?_getD, hlt] using h2
  · have hne : E.numK k ≠ E.numK k' := fun e => hk (E.numK_inj e).symm
    rw [Function.update_of_ne hk]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne] using h.2 k'

theorem StkRel.init (k : K) {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel ((List.replicate E.nK []).set (E.numK k) ns)
      (Function.update (fun _ => []) k ys) := by
  refine StkRel.set ⟨by simp, fun k' => ?_⟩ k h2
  simp [List.getD_eq_getElem?_getD, E.numK_lt k']

variable (E)

theorem sim_stmt (q : TM2.Stmt Γ Λ σ) : ∀ (p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (T : List (List ℕ)), Placed E.L p q → E.StkRel T S →
    ∃ t ≤ (subs q).length, ∃ T', (step E.P)^[t] ⟨some p, E.num v, T⟩ =
        ⟨some (E.pcOf (TM2.stepAux q v S).l), E.num (TM2.stepAux q v S).var, T'⟩ ∧
      E.StkRel T' (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    have hd := E.decode_push hp.get (E.num_lt v)
    rw [E.σof_num] at hd
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) v (Function.update S k (f v :: S k)) _
      (hp.sub [] [] (by simp [subs])) (hr.set k (List.Forall₂.cons hd (hr.2 k)))
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v)] using h
  | peek k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) S T
      (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | pop k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    have htail : List.Forall₂ (fun s y => E.decode k s = some y)
        (T.getD (E.numK k) []).tail (S k).tail := by
      exact forall₂_tail (hr.2 k)
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) (Function.update S k (S k).tail) _
      (hp.sub [] [] (by simp [subs])) (hr.set k htail)
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | load a q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (a v) S T (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num] using h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    cases hf : f v
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₂ (p + 1 + (subs q₁).length) v S T
        (hp.sub (subs q₁) [] (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₁ (p + 1) v S T
        (hp.sub [] (subs q₂) (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
  | goto f =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, pcOf]
  | halt =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, pcOf]

def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
  X.pc = some (E.pcOf c.l) ∧ X.state = E.num c.var ∧ E.StkRel X.stk c.stk

theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_run : ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ) (X : Cfg),
    (flip bind (TM2.step E.M))^[n] (some c) = some c' → E.Rel c X →
    ∃ t ≤ E.L.length * n, E.Rel c' ((step E.P)^[t] X) := by
  intro n
  induction n with
  | zero =>
    intro c c' X h hr
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hr⟩
  | succ n ih =>
    intro c c' X h hr
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    obtain ⟨pc, a, T⟩ := X
    obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    subst h1 h2
    cases l with
    | none =>
      have : flip bind (TM2.step E.M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have : flip bind (TM2.step E.M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
          some (TM2.stepAux (E.M l) v S) := rfl
      rw [this] at h
      obtain ⟨t₁, ht₁, T', hs, hr'⟩ := E.sim_stmt (E.M l) (E.start l) v S T (E.placed_start l) h3
      have hle := (E.placed_start l).le
      obtain ⟨t₂, ht₂, hfin⟩ := ih _ c' ((step E.P)^[t₁] ⟨some (E.start l), E.num v, T⟩) h
        (by rw [hs]; exact ⟨rfl, rfl, hr'⟩)
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply]; exact hfin

theorem sim_fin (a : ℕ) (ha : a < E.nσ) (T : List (List ℕ)) (hT : T.length = E.nK) (s : ℕ)
    (y : Γ E.k₁) (hs : T.getD (E.numK E.k₁) [] = [s]) (hy : E.decode E.k₁ s = some y)
    (hb : E.outBit y ≤ 1) :
    ∃ T', (step E.P)^[3] ⟨some E.L.length, a, T⟩ = ⟨none, E.outBit y, T'⟩ ∧
      T'.getD (E.numK E.k₁) [] = [E.outBit y] := by
  have hlt : E.numK E.k₁ < T.length := by rw [hT]; exact E.numK_lt _
  have e1 := E.step_fin 0 _ rfl a T
  have e2 := E.step_fin 1 _ rfl
  have e3 := E.step_fin 2 _ rfl
  have hget : E.finTbl.getD (a * E.W + (s + 1)) 0 = E.outBit y := by
    unfold finTbl
    rw [List.getD_eq_getElem?_getD, E.tbl2_get _ ha (E.decode_lt hy)]
    simp [arg, hy]
  have hpush : [0, 1].getD (E.outBit y) 0 = E.outBit y := by
    generalize E.outBit y = c at hb
    interval_cases c <;> rfl
  refine ⟨(T.set (E.numK E.k₁) []).set (E.numK E.k₁) [E.outBit y], ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero, id, Nat.add_zero] at e1 ⊢
    rw [e1]
    simp only [exec, hs, topIndex, hget, List.tail_cons]
    rw [e2]
    simp only [exec, hpush]
    rw [e3]
    simp [exec, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getD_eq_getElem?_getD, hlt]

end Env

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin

noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)

end Compile

open Turing

section CompileBool

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def envOfBool : Env tm.K tm.Γ tm.Λ tm.σ where
  M := tm.m
  nσ := @Fintype.card tm.σ tm.σFin
  nσ_pos := @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩
  num v := (σEquiv tm v).val
  σof n := if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState
  σof_num v := by simp
  num_lt v := (σEquiv tm v).isLt
  nK := @Fintype.card tm.K tm.kFin
  numK k := (kEquiv tm k).val
  numK_lt k := (kEquiv tm k).isLt
  numK_inj := fun a b h => (kEquiv tm).injective (Fin.ext h)
  L := flatList tm
  start l := Classical.choose (flatList_placed tm l)
  placed_start l := Classical.choose_spec (flatList_placed tm l)
  k₀ := tm.k₀
  inSym n := eIn.symm (decide (n = 1))
  k₁ := tm.k₁
  outBit y := bitCode (eOut y)

theorem compileBool :
    ∃ (c : Code) (d : ℕ), ∀ (l : List Bool) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map (fun b => cond b 1 0)) (d * n + d) [bitCode b] := by
  let E := envOfBool tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩

  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y)
      (l.map (fun b => cond b 1 0)) (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have hlt : (cond x 1 0 : ℕ) < 4 := by cases x <;> simp
    have := E.decode_in hlt
    cases x <;> simpa [E, envOfBool] using this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map (fun b => cond b 1 0))⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel

  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by simp [E, envOfBool]
  obtain ⟨T', hfin, hT'⟩ := E.sim_fin a (by rw [hst]; exact E.num_lt _) T hsr.1 s
    (eOut.invFun b) hs hy (by rw [hbit]; exact bitCode_le b)
  have hpc' : pc = some E.L.length := hpc
  subst hpc'
  rw [← hX, ← Function.iterate_add_apply, hbit] at hfin
  rw [hbit] at hT'
  refine Code.outputsWithin_mono _ _ (t := 3 + t) ?_ _ ?_
  · have : E.L.length * n ≤ (E.L.length + 3) * n := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold Code.outputsWithin Code.run Code.init
    simp only
    rw [hfin]
    exact ⟨rfl, hT'⟩

end CompileBool

theorem eval_le (p : Polynomial ℕ) (x : ℕ) (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hx
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem self_le_pow (s n : ℕ) (hn : 2 ≤ n) : s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem cube_bound (n : ℕ) (hn : 2 ≤ n) : n * n + 3 ≤ n ^ 3 := by
  have h : n ^ 3 = n * n * n := by ring
  rw [h]
  have h2 : 4 ≤ n * n := by nlinarith
  nlinarith

theorem polyBound : ∀ p : Polynomial ℕ, ∃ e : ℕ, ∀ n : ℕ, 2 ≤ n → p.eval (n * n) + n * n + 2 ≤ n ^ e := by
  intro p
  refine ⟨p.eval 1 + 2 * p.natDegree + 3, ?_⟩
  intro n hn
  have h1 : 1 ≤ n * n := by nlinarith
  have hA := eval_le p (n * n) h1
  have hs := self_le_pow (p.eval 1) n hn
  have hpow : (n * n) ^ p.natDegree = n ^ (2 * p.natDegree) := by
    rw [← pow_two, ← pow_mul]
  have hm : 1 ≤ n ^ (p.eval 1 + 2 * p.natDegree) := Nat.one_le_pow _ _ (by omega)
  have hA2 : p.eval (n * n) ≤ n ^ (p.eval 1 + 2 * p.natDegree) := by
    calc p.eval (n * n) ≤ p.eval 1 * (n * n) ^ p.natDegree := hA
      _ ≤ n ^ p.eval 1 * (n * n) ^ p.natDegree := Nat.mul_le_mul_right _ hs
      _ = n ^ (p.eval 1 + 2 * p.natDegree) := by rw [hpow, pow_add]
  have h3 := cube_bound n hn
  have hsplit : n ^ (p.eval 1 + 2 * p.natDegree + 3)
      = n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := by rw [pow_add]
  rw [hsplit]
  have hB : n * n + 2 ≤ (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) :=
    Nat.le_mul_of_pos_right _ hm
  calc p.eval (n * n) + n * n + 2
      ≤ n ^ (p.eval 1 + 2 * p.natDegree) + (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) := by
        omega
    _ = n ^ (p.eval 1 + 2 * p.natDegree) * (n * n + 3) := by ring
    _ ≤ n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := Nat.mul_le_mul_left _ h3

def ib : Instr → ℕ
  | .push _ tbl next => tbl.sum + next
  | .pop _ tbl _ next => tbl.sum + next
  | .peek _ tbl _ next => tbl.sum + next
  | .load tbl next => tbl.sum + next
  | .branch tbl n1 n2 => tbl.sum + n1 + n2
  | .goto tbl => tbl.sum
  | .halt => 0

def bnd (c : Code) : ℕ := 2 + c.pc₀ + c.state₀ + (c.prog.map ib).sum

theorem getD_le_sum (l : List ℕ) (x : ℕ) : l.getD x 0 ≤ l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons h t ih =>
    cases x with
    | zero => simp
    | succ x =>
      simp only [List.getD_cons_succ, List.sum_cons]
      have := ih x
      omega

theorem ib_le {P : List Instr} {n : ℕ} {i : Instr} (h : P[n]? = some i) :
    ib i ≤ (P.map ib).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

def Good (B K : ℕ) (X : Cfg) : Prop :=
  (∀ j, X.pc = some j → j < B) ∧ X.state < B ∧ X.stk.length = K ∧ ∀ l ∈ X.stk, ∀ x ∈ l, x < B

theorem getD_bound {B : ℕ} {S : List (List ℕ)} (h : ∀ l ∈ S, ∀ x ∈ l, x < B) (k : ℕ) :
    ∀ x ∈ S.getD k [], x < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : S[k]? with
  | none => simp
  | some l => exact h l (List.mem_of_getElem? hk)

theorem getD_set (S : List (List ℕ)) (k j : ℕ) (v : List ℕ) :
    (S.set k v).getD j [] = if j = k ∧ k < S.length then v else S.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k < S.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (by omega : S.length ≤ k)]
  · simp [h1, Ne.symm h1]

theorem set_bound {B : ℕ} {S : List (List ℕ)} (h : ∀ l ∈ S, ∀ x ∈ l, x < B) (k : ℕ)
    {v : List ℕ} (hv : ∀ x ∈ v, x < B) : ∀ l ∈ S.set k v, ∀ x ∈ l, x < B := by
  intro l hl
  rcases List.mem_or_eq_of_mem_set hl with h' | h'
  · exact h l h'
  · subst h'; exact hv

theorem good_step (c : Code) {X : Cfg} (h : Good (bnd c) c.nstk X) :
    Good (bnd c) c.nstk (step c.prog X) := by
  obtain ⟨hpc, hst, hlen, hel⟩ := h
  obtain ⟨pc, v, S⟩ := X
  simp only at hpc hst hlen hel
  cases pc with
  | none => exact ⟨hpc, hst, hlen, hel⟩
  | some n =>
    unfold step
    simp only
    cases hP : c.prog[n]? with
    | none => exact ⟨fun j hj => by simp at hj, hst, hlen, hel⟩
    | some i =>
      have hib := ib_le hP
      have hB : (c.prog.map ib).sum < bnd c := by unfold bnd; omega
      have htb : ∀ (tbl : List ℕ) (x : ℕ), tbl.sum ≤ ib i → tbl.getD x 0 < bnd c :=
        fun tbl x h => by have := getD_le_sum tbl x; omega
      cases i with
      | push k tbl next =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, hst, by simp [exec, hlen], ?_⟩
        · simp [exec] at hj; omega
        · simp only [exec]
          refine set_bound hel k fun x hx => ?_
          rcases List.mem_cons.mp hx with h' | h'
          · subst h'; exact htb tbl _ (by omega)
          · exact getD_bound hel k x h'
      | pop k tbl w next =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, htb tbl _ (by omega), by simp [exec, hlen], ?_⟩
        · simp [exec] at hj; omega
        · simp only [exec]
          exact set_bound hel k fun x hx => getD_bound hel k x (List.mem_of_mem_tail hx)
      | peek k tbl w next =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by simp [exec] at hj; omega, htb tbl _ (by omega), hlen, hel⟩
      | load tbl next =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by simp [exec] at hj; omega, htb tbl _ (by omega), hlen, hel⟩
      | branch tbl n1 n2 =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, hst, hlen, hel⟩
        simp only [exec, Option.some.injEq] at hj
        split at hj <;> omega
      | goto tbl =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by
          simp only [exec, Option.some.injEq] at hj
          rw [← hj]
          exact htb tbl v le_rfl, hst, hlen, hel⟩
      | halt => exact ⟨fun j hj => by simp [exec] at hj, hst, hlen, hel⟩

theorem len_step (P : List Instr) (X : Cfg) (k : ℕ) :
    ((step P X).stk.getD k []).length ≤ (X.stk.getD k []).length + 1 := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => simp [step]
  | some n =>
    unfold step
    cases hP : P[n]? with
    | none => simp [hP]
    | some i =>
      cases i with
      | push k' tbl next =>
        simp only [hP, exec, getD_set]
        by_cases h : k = k' ∧ k' < S.length
        · rw [if_pos h, h.1]
          simp
        · rw [if_neg h]
          omega
      | pop k' tbl w next =>
        simp only [hP, exec, getD_set]
        by_cases h : k = k' ∧ k' < S.length
        · rw [if_pos h, h.1, List.length_tail]
          omega
        · rw [if_neg h]
          omega
      | _ => simp [hP, exec]

def toF {a : ℕ} (f : ℕ → Bool) : Fin a → Bool := fun i => f i.val

def ofF {a : ℕ} (f : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then f ⟨i, h⟩ else false

theorem ofF_toF {a : ℕ} (f : ℕ → Bool) (i : ℕ) (hi : i < a) : ofF (toF (a := a) f) i = f i := by
  unfold ofF toF
  rw [dif_pos hi]

theorem divmod_pair {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

def tb (l : List ℕ) (p r : ℕ) : Bool :=
  decide (p < l.length) && (decide (r = 0) || decide (l.reverse.getD p 0 + 1 = r))

def cellN (B : ℕ) (S : List (List ℕ)) (p i : ℕ) : Bool :=
  if i = 0 then true else tb (S.getD ((i - 1) / (B + 1)) []) p ((i - 1) % (B + 1))

def occI (B k : ℕ) : ℕ := 1 + k * (B + 1)

theorem cellN_track (B : ℕ) (S : List (List ℕ)) (p k r : ℕ) (hr : r ≤ B) :
    cellN B S p (occI B k + r) = tb (S.getD k []) p r := by
  have h : occI B k + r - 1 = k * (B + 1) + r := by unfold occI; omega
  have hd := divmod_pair (j := k) (show r < B + 1 by omega)
  unfold cellN
  rw [if_neg (by unfold occI; omega), h, hd.1, hd.2]

theorem cellN_occ (B : ℕ) (S : List (List ℕ)) (p k : ℕ) :
    cellN B S p (occI B k) = decide (p < (S.getD k []).length) := by
  have := cellN_track B S p k 0 (Nat.zero_le _)
  rw [Nat.add_zero] at this
  rw [this]
  simp [tb]

def flagN (B : ℕ) (pc : Option ℕ) (v : ℕ) (ans : Bool) (i : ℕ) : Bool :=
  if i < B then decide (pc = some i) else if i < 2 * B then decide (v + B = i) else ans

def pcD (B : ℕ) (f : ℕ → Bool) : Option ℕ := (List.range B).find? f

def stD (B : ℕ) (f : ℕ → Bool) : ℕ := ((List.range B).find? (fun j => f (B + j))).getD 0

def topD (B : ℕ) (g : ℕ → Bool) (k : ℕ) : ℕ :=
  (((List.range B).find? (fun s => g (k * B + s))).map (· + 1)).getD 0

theorem find_none (f : ℕ → Bool) :
    ∀ B, (∀ i, i < B → f i = false) → (List.range B).find? f = none
  | 0, _ => rfl
  | B + 1, h => by
    rw [List.range_succ, List.find?_append, find_none f B (fun i hi => h i (by omega))]
    simp [h B (by omega)]

theorem find_some (f : ℕ → Bool) (j : ℕ) :
    ∀ B, j < B → (∀ i, i < B → (f i = true ↔ i = j)) → (List.range B).find? f = some j
  | 0, h, _ => by omega
  | B + 1, h, hf => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [find_some f j B h' (fun i hi => hf i (by omega))]
      rfl
    · subst h'
      rw [find_none f j (fun i hi => by
        cases hfi : f i
        · rfl
        · exact absurd ((hf i (by omega)).mp hfi) (by omega))]
      simp [(hf j (by omega)).mpr rfl]

theorem pcD_flag {B : ℕ} {pc : Option ℕ} (hpc : ∀ j, pc = some j → j < B) (g : ℕ → Bool)
    (hg : ∀ i, i < B → g i = decide (pc = some i)) : pcD B g = pc := by
  unfold pcD
  cases pc with
  | none => exact find_none g B (fun i hi => by rw [hg i hi]; simp)
  | some j =>
    exact find_some g j B (hpc j rfl) (fun i hi => by
      rw [hg i hi, decide_eq_true_eq, Option.some.injEq]
      exact eq_comm)

theorem stD_flag {B v : ℕ} (hv : v < B) (g : ℕ → Bool)
    (hg : ∀ j, j < B → g (B + j) = decide (v = j)) : stD B g = v := by
  unfold stD
  rw [find_some (fun j => g (B + j)) v B hv (fun i hi => by
    show g (B + i) = true ↔ i = v
    rw [hg i hi, decide_eq_true_eq]
    exact eq_comm)]
  rfl

theorem topD_spec {B K : ℕ} (S : List (List ℕ)) (hS : S.length = K)
    (hel : ∀ l ∈ S, ∀ x ∈ l, x < B) (g : ℕ → Bool)
    (hg : ∀ k s, k < K → s < B → g (k * B + s) = decide ((S.getD k []).head? = some s))
    (hg' : ∀ j, K * B ≤ j → g j = false) (k : ℕ) : topD B g k = topIndex (S.getD k []) := by
  have hfind : (List.range B).find? (fun s => g (k * B + s)) = (S.getD k []).head? := by
    by_cases hk : k < K
    · cases hl : S.getD k [] with
      | nil => exact find_none _ B (fun i hi => by
          show g (k * B + i) = false
          rw [hg k i hk hi, hl]
          simp)
      | cons x l' =>
        have hx : x < B := getD_bound hel k x (by rw [hl]; simp)
        exact find_some _ x B hx (fun i hi => by
          show g (k * B + i) = true ↔ i = x
          rw [hg k i hk hi, hl]
          simp only [List.head?_cons, Option.some.injEq, decide_eq_true_eq]
          exact eq_comm)
    · have hk' : S.getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hk']
      exact find_none _ B (fun i hi => hg' _ (le_trans (Nat.mul_le_mul_right B (by omega))
        (Nat.le_add_right _ _)))
  unfold topD
  rw [hfind]
  cases S.getD k [] <;> rfl

def rdN {C : ℕ} (nb : Fin (2 * 1 + 1) → Fin C → Bool) (j i : ℕ) : Bool :=
  if h1 : j < 2 * 1 + 1 then if h2 : i < C then nb ⟨j, h1⟩ ⟨i, h2⟩ else false else false

def nbOf {C : ℕ} (N : ℕ) (ce : ℕ → ℕ → Fin C → Bool) (k p : ℕ) :
    Fin (2 * 1 + 1) → Fin C → Bool :=
  fun j b => decide (1 ≤ p + j.val ∧ p + j.val < N + 1) && ce k (p + j.val - 1) b

theorem rdN_enc {C B N : ℕ} {S : List (List ℕ)} {ce : ℕ → ℕ → Fin C → Bool} {k : ℕ}
    (hce : ∀ p, p < N → ce k p = toF (cellN B S p)) (p j i : ℕ) (hj : j < 3) (hi : i < C) :
    rdN (nbOf N ce k p) j i = (decide (1 ≤ p + j ∧ p + j < N + 1) && cellN B S (p + j - 1) i) := by
  unfold rdN nbOf
  rw [dif_pos hj, dif_pos hi]
  show (decide (1 ≤ p + j ∧ p + j < N + 1) && ce k (p + j - 1) ⟨i, hi⟩) = _
  by_cases h : 1 ≤ p + j ∧ p + j < N + 1
  · rw [hce _ (by omega), decide_eq_true h]
    rfl
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

def probeN (B : ℕ) (rd : ℕ → ℕ → Bool) (j : ℕ) : Bool :=
  rd 1 (occI B (j / B)) && !rd 2 (occI B (j / B)) && rd 1 (occI B (j / B) + (1 + j % B))

theorem rev_cons_getD (x : ℕ) (l : List ℕ) (p : ℕ) :
    (x :: l).reverse.getD p 0 =
      if p < l.length then l.reverse.getD p 0 else if p = l.length then x else 0 := by
  rw [List.reverse_cons]
  split
  · rename_i h
    rw [List.getD_append _ _ _ _ (by simpa using h)]
  · rename_i h
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_reverse]
    split
    · rename_i h'
      subst h'
      simp
    · rename_i h'
      rw [List.getD_eq_default _ _ (by simp; omega)]

theorem probe_iff (l : List ℕ) (N s : ℕ) (hl : l.length < N) :
    (∃ p, p < N ∧ p < l.length ∧ ¬ (p + 1 < N ∧ p + 1 < l.length) ∧ l.reverse.getD p 0 = s) ↔
      l.head? = some s := by
  cases l with
  | nil => simp
  | cons x l' =>
    simp only [List.length_cons, List.head?_cons, Option.some.injEq]
    simp only [List.length_cons] at hl
    constructor
    · rintro ⟨p, hp, hp1, hp2, hp3⟩
      have hpe : p = l'.length := by omega
      rw [rev_cons_getD, if_neg (by omega), if_pos hpe] at hp3
      exact hp3
    · intro hx
      refine ⟨l'.length, by omega, by omega, by omega, ?_⟩
      rw [rev_cons_getD, if_neg (by omega), if_pos rfl, hx]

def gstep (P : List Instr) (pc : Option ℕ) (v : ℕ) (tp : ℕ → ℕ) : Option ℕ × ℕ :=
  match pc with
  | none => (none, v)
  | some n =>
    match P[n]? with
    | none => (none, v)
    | some (.push _ _ next) => (some next, v)
    | some (.pop k tbl w next) => (some next, tbl.getD (v * w + tp k) 0)
    | some (.peek k tbl w next) => (some next, tbl.getD (v * w + tp k) 0)
    | some (.load tbl next) => (some next, tbl.getD v 0)
    | some (.branch tbl n1 n2) => (some (if tbl.getD v 0 ≠ 0 then n1 else n2), v)
    | some (.goto tbl) => (some (tbl.getD v 0), v)
    | some .halt => (none, v)

theorem gstep_spec (P : List Instr) (X : Cfg) :
    gstep P X.pc X.state (fun k => topIndex (X.stk.getD k [])) =
      ((step P X).pc, (step P X).state) := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => rfl
  | some n =>
    unfold gstep step
    cases hP : P[n]? with
    | none => simp [hP]
    | some i => cases i <;> simp [hP, exec]

def gop (P : List Instr) (pc : Option ℕ) (v : ℕ) : Option (ℕ × Option ℕ) :=
  match pc with
  | none => none
  | some n =>
    match P[n]? with
    | some (.push k tbl _) => some (k, some (tbl.getD v 0))
    | some (.pop k _ _ _) => some (k, none)
    | _ => none

def applyOp (op : Option (ℕ × Option ℕ)) (S : List (List ℕ)) : List (List ℕ) :=
  match op with
  | some (k, some s) => S.set k (s :: S.getD k [])
  | some (k, none) => S.set k (S.getD k []).tail
  | none => S

theorem stk_step (P : List Instr) (X : Cfg) :
    (step P X).stk = applyOp (gop P X.pc X.state) X.stk := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => rfl
  | some n =>
    unfold gop step
    cases hP : P[n]? with
    | none => simp [hP, applyOp]
    | some i => cases i <;> simp [hP, exec, applyOp]

def cstep (B : ℕ) (op : Option (ℕ × Option ℕ)) (rd : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  if i = 0 then true else
  match op with
  | some (k', some s) =>
    if k' = (i - 1) / (B + 1) then
      (rd 1 (occI B k') && rd 1 i) ||
        (!rd 1 (occI B k') && (!rd 0 0 || rd 0 (occI B k')) &&
          (decide ((i - 1) % (B + 1) = 0) || decide (s + 1 = (i - 1) % (B + 1))))
    else rd 1 i
  | some (k', none) =>
    if k' = (i - 1) / (B + 1) then rd 1 (occI B k') && rd 2 (occI B k') && rd 1 i else rd 1 i
  | none => rd 1 i

theorem push_tb (l : List ℕ) (s p r : ℕ) :
    ((decide (p < l.length) && tb l p r) ||
      (!decide (p < l.length) && (!decide (1 ≤ p) || decide (1 ≤ p ∧ p - 1 < l.length)) &&
        (decide (r = 0) || decide (s + 1 = r)))) = tb (s :: l) p r := by
  unfold tb
  rw [rev_cons_getD]
  simp only [List.length_cons]
  by_cases h1 : p < l.length
  · simp [h1, show p < l.length + 1 by omega]
  · by_cases h2 : p = l.length
    · subst h2
      by_cases h3 : 1 ≤ l.length
      · simp [h3, show l.length - 1 < l.length by omega]
      · simp [h3]
    · simp [h1, h2, show ¬ p < l.length + 1 by omega]
      omega

theorem pop_tb (l : List ℕ) (N p r : ℕ) (hl : l.length < N) :
    (decide (p < l.length) && decide (p + 1 < N ∧ p + 1 < l.length) && tb l p r) =
      tb l.tail p r := by
  cases l with
  | nil => simp [tb]
  | cons x l' =>
    unfold tb
    rw [rev_cons_getD]
    simp only [List.length_cons, List.tail_cons]
    simp only [List.length_cons] at hl
    by_cases h1 : p < l'.length
    · simp [h1, show p < l'.length + 1 by omega, show p + 1 < N by omega]
    · simp [h1]

theorem cstep_enc (B K N : ℕ) (S : List (List ℕ)) (hS : S.length = K)
    (hlen : ∀ k, (S.getD k []).length < N) (op : Option (ℕ × Option ℕ)) (p : ℕ) (hp : p < N)
    (rd : ℕ → ℕ → Bool)
    (hrd : ∀ j i, j < 3 → i < 1 + K * (B + 1) →
      rd j i = (decide (1 ≤ p + j ∧ p + j < N + 1) && cellN B S (p + j - 1) i))
    (i : ℕ) (hi : i < 1 + K * (B + 1)) :
    cstep B op rd i = cellN B (applyOp op S) p i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [cstep, cellN]
  have hkK : (i - 1) / (B + 1) < K := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : K * (B + 1) = (B + 1) * K := Nat.mul_comm _ _
    omega
  generalize hk : (i - 1) / (B + 1) = k at hkK
  have hoI : occI B k < 1 + K * (B + 1) := by
    unfold occI
    have : (k + 1) * (B + 1) ≤ K * (B + 1) := Nat.mul_le_mul_right _ hkK
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hcen : ∀ ii, ii < 1 + K * (B + 1) → rd 1 ii = cellN B S p ii := fun ii hii => by
    rw [hrd 1 ii (by norm_num) hii, decide_eq_true (show 1 ≤ p + 1 ∧ p + 1 < N + 1 by omega),
      Bool.true_and, show p + 1 - 1 = p by omega]
  have hS' : ∀ S' : List (List ℕ), cellN B S' p i = tb (S'.getD k []) p ((i - 1) % (B + 1)) :=
    fun S' => by unfold cellN; rw [if_neg hi0, hk]
  have ho : rd 1 (occI B k) = decide (p < (S.getD k []).length) := by
    rw [hcen _ hoI, cellN_occ]
  have hc : rd 1 i = tb (S.getD k []) p ((i - 1) % (B + 1)) := by rw [hcen i hi, hS']
  have ha : rd 0 0 = decide (1 ≤ p) := by
    rw [hrd 0 0 (by norm_num) (by omega)]
    unfold cellN
    rw [if_pos rfl, Bool.and_true]
    exact decide_eq_decide.mpr (by omega)
  have hlo : rd 0 (occI B k) = decide (1 ≤ p ∧ p - 1 < (S.getD k []).length) := by
    rw [hrd 0 _ (by norm_num) hoI, cellN_occ, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega)
  have hro : rd 2 (occI B k) = decide (p + 1 < N ∧ p + 1 < (S.getD k []).length) := by
    rw [hrd 2 _ (by norm_num) hoI, cellN_occ, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega)
  unfold cstep
  rw [if_neg hi0, hk]
  rcases op with _ | ⟨k', _ | s⟩
  · simp only [applyOp]
    rw [hcen i hi]
  · simp only [applyOp]
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, hS', getD_set, if_pos ⟨rfl, by omega⟩, ho, hro, hc]
      exact pop_tb _ N p _ (hlen _)
    · rw [if_neg hkk, hc, hS', getD_set, if_neg (fun h => hkk h.1.symm)]
  · simp only [applyOp]
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, hS', getD_set, if_pos ⟨rfl, by omega⟩, ho, ha, hlo, hc]
      exact push_tb _ s p _
    · rw [if_neg hkk, hc, hS', getD_set, if_neg (fun h => hkk h.1.symm)]

def FOf (c : Code) (fl : Fin (2 * bnd c + 1) → Bool) (pr : Fin (c.nstk * bnd c) → Bool) :
    Fin (2 * bnd c + 1) → Bool :=
  toF (flagN (bnd c)
    (gstep c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl)) (topD (bnd c) (ofF pr))).1
    (gstep c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl)) (topD (bnd c) (ofF pr))).2
    (decide (pcD (bnd c) (ofF fl) = none) && decide (topD (bnd c) (ofF pr) c.kout = 2)))

def GOf (c : Code) (fl : Fin (2 * bnd c + 1) → Bool) (_pr : Fin (c.nstk * bnd c) → Bool)
    (nb : Fin (2 * 1 + 1) → Fin (1 + c.nstk * (bnd c + 1)) → Bool) :
    Fin (1 + c.nstk * (bnd c + 1)) → Bool :=
  toF (cstep (bnd c) (gop c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl))) (rdN nb))

def PfOf (c : Code) (j : Fin (c.nstk * bnd c))
    (nb : Fin (2 * 1 + 1) → Fin (1 + c.nstk * (bnd c + 1)) → Bool) : Bool :=
  probeN (bnd c) (rdN nb) j.val

def f0Of (c : Code) : Fin (2 * bnd c + 1) → Bool :=
  toF (flagN (bnd c) (some c.pc₀) c.state₀ false)

def g0Of (c : Code) (bit inr : Bool) : Fin (1 + c.nstk * (bnd c + 1)) → Bool :=
  toF (cellN (bnd c) ((List.replicate c.nstk []).set c.kin (if inr then [cond bit 1 0] else [])) 0)

def ansAt (c : Code) (inp : List ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => decide ((c.run inp t).pc = none) &&
      decide (topIndex ((c.run inp t).stk.getD c.kout []) = 2)

theorem pr_enc (c : Code) (N : ℕ) (S : List (List ℕ))
    (hlen : ∀ k, (S.getD k []).length < N) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (t : ℕ) (hce : ∀ p, p < N → ce t p = toF (cellN (bnd c) S p)) (k s : ℕ) (hk : k < c.nstk)
    (hs : s < bnd c) :
    (List.range N).any (fun p => probeN (bnd c) (rdN (nbOf N ce t p)) (k * bnd c + s)) =
      decide ((S.getD k []).head? = some s) := by
  have hd := divmod_pair (j := k) hs
  have hC1 : occI (bnd c) k + (1 + s) < 1 + c.nstk * (bnd c + 1) := by
    unfold occI
    have : (k + 1) * (bnd c + 1) ≤ c.nstk * (bnd c + 1) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hC0 : occI (bnd c) k < 1 + c.nstk * (bnd c + 1) := by omega
  have key : ∀ p, p < N → (probeN (bnd c) (rdN (nbOf N ce t p)) (k * bnd c + s) = true ↔
      (p < (S.getD k []).length ∧ ¬ (p + 1 < N ∧ p + 1 < (S.getD k []).length) ∧
        (S.getD k []).reverse.getD p 0 = s)) := by
    intro p hp
    unfold probeN
    rw [hd.1, hd.2, rdN_enc hce p 1 _ (by norm_num) hC0, rdN_enc hce p 2 _ (by norm_num) hC0,
      rdN_enc hce p 1 _ (by norm_num) hC1, show p + 1 - 1 = p by omega,
      show p + 2 - 1 = p + 1 by omega, cellN_occ, cellN_occ, cellN_track _ _ _ _ _ (by omega),
      decide_eq_true (show 1 ≤ p + 1 ∧ p + 1 < N + 1 by omega)]
    unfold tb
    by_cases hr : p + 1 < N
    · rw [decide_eq_true (show 1 ≤ p + 2 ∧ p + 2 < N + 1 by omega)]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4 | h4⟩
        · omega
        · exact ⟨h1, fun h => h2 h.2, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, fun h => h2 ⟨hr, h⟩⟩, h1, Or.inr (by omega)⟩
    · rw [decide_eq_false (show ¬ (1 ≤ p + 2 ∧ p + 2 < N + 1) by omega)]
      simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨h1, h3, h4 | h4⟩
        · omega
        · exact ⟨h1, fun h => hr h.1, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h1, Or.inr (by omega)⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← probe_iff (S.getD k []) N s (hlen k)]
  constructor
  · intro h
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp h
    have hp' := List.mem_range.mp hp
    exact ⟨p, hp', (key p hp').mp hpt⟩
  · rintro ⟨p, hp, hq⟩
    exact List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, (key p hp).mpr hq⟩

theorem run_succ (c : Code) (inp : List ℕ) (t : ℕ) :
    c.run inp (t + 1) = step c.prog (c.run inp t) := by
  unfold Code.run
  rw [Function.iterate_succ_apply']

theorem sim (c : Code) (inp : List ℕ) (N : ℕ) (hinp : ∀ x ∈ inp, x < bnd c)
    (hlen : ∀ t k, ((c.run inp t).stk.getD k []).length < N)
    (fl : ℕ → Fin (2 * bnd c + 1) → Bool) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (h0 : fl 0 = f0Of c) (hinit : ∀ p, p < N → ce 0 p = toF (cellN (bnd c) (c.init inp).stk p))
    (hF : ∀ k, fl (k + 1) =
      FOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p))))
    (hG : ∀ k p, p < N → ce (k + 1) p =
      GOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p)))
        (nbOf N ce k p)) :
    ∀ t, Good (bnd c) c.nstk (c.run inp t) ∧
      fl t = toF (flagN (bnd c) (c.run inp t).pc (c.run inp t).state (ansAt c inp t)) ∧
      ∀ p, p < N → ce t p = toF (cellN (bnd c) (c.run inp t).stk p)
  | 0 => by
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_⟩, h0, hinit⟩
    · simp only [Code.run, Function.iterate_zero, id, Code.init, Option.some.injEq] at hj
      unfold bnd
      omega
    · show c.state₀ < bnd c
      unfold bnd
      omega
    · show ((List.replicate c.nstk []).set c.kin inp).length = c.nstk
      simp
    · show ∀ l ∈ (List.replicate c.nstk []).set c.kin inp, ∀ x ∈ l, x < bnd c
      refine set_bound (fun l hl x hx => ?_) _ hinp
      rw [List.eq_of_mem_replicate hl] at hx
      simp at hx
  | t + 1 => by
    obtain ⟨hg, hfl, hce⟩ := sim c inp N hinp hlen fl ce h0 hinit hF hG t
    have hB : 2 ≤ bnd c := by unfold bnd; omega
    have hpr : ∀ k s, k < c.nstk → s < bnd c →
        ofF (fun j : Fin (c.nstk * bnd c) => (List.range N).any (fun p => PfOf c j (nbOf N ce t p)))
          (k * bnd c + s) = decide (((c.run inp t).stk.getD k []).head? = some s) := by
      intro k s hk hs
      have hlt : k * bnd c + s < c.nstk * bnd c := by
        have : (k + 1) * bnd c ≤ c.nstk * bnd c := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      unfold ofF
      rw [dif_pos hlt]
      exact pr_enc c N _ (hlen t) ce t hce k s hk hs
    have hpr' : ∀ j, c.nstk * bnd c ≤ j → ofF (fun j : Fin (c.nstk * bnd c) =>
        (List.range N).any (fun p => PfOf c j (nbOf N ce t p))) j = false := fun j hj => by
      unfold ofF
      rw [dif_neg (by omega)]
    have htop := topD_spec _ hg.2.2.1 hg.2.2.2 _ hpr hpr'
    have hpc : pcD (bnd c) (ofF (fl t)) = (c.run inp t).pc :=
      pcD_flag hg.1 _ (fun i hi => by rw [hfl, ofF_toF _ _ (by omega)]; simp [flagN, hi])
    have hst : stD (bnd c) (ofF (fl t)) = (c.run inp t).state :=
      stD_flag hg.2.1 _ (fun j hj => by
        rw [hfl, ofF_toF _ _ (by omega)]
        unfold flagN
        rw [if_neg (by omega), if_pos (by omega)]
        exact decide_eq_decide.mpr (by omega))
    refine ⟨run_succ c inp t ▸ good_step c hg, ?_, fun p hp => ?_⟩
    · rw [hF t]
      unfold FOf
      rw [hpc, hst, show topD (bnd c) (ofF fun j : Fin (c.nstk * bnd c) =>
          (List.range N).any (fun p => PfOf c j (nbOf N ce t p))) =
          fun k => topIndex ((c.run inp t).stk.getD k []) from funext htop, gstep_spec,
        run_succ]
      rfl
    · rw [hG t p hp]
      unfold GOf
      rw [hpc, hst, run_succ, stk_step]
      funext i
      unfold toF
      exact cstep_enc (bnd c) c.nstk N _ hg.2.2.1 (hlen t) _ p hp _
        (fun j ii hj hii => rdN_enc hce p j ii hj hii) i.val i.isLt

theorem len_run (c : Code) (inp : List ℕ) :
    ∀ t k, ((c.run inp t).stk.getD k []).length ≤ inp.length + t
  | 0, k => by
    show (((List.replicate c.nstk []).set c.kin inp).getD k []).length ≤ inp.length + 0
    rw [getD_set]
    split
    · simp
    · rw [List.getD_eq_getElem?_getD]
      cases h : (List.replicate c.nstk ([] : List ℕ))[k]? with
      | none => simp
      | some l =>
        rw [List.eq_of_mem_replicate (List.mem_of_getElem? h)]
        simp
  | t + 1, k => by
    rw [run_succ]
    have := len_step c.prog (c.run inp t) k
    have := len_run c inp t k
    omega

theorem final (c : Code) (inp : List ℕ) (T : ℕ) (b : Bool)
    (hout : c.outputsWithin inp T [bitCode b]) (hinp : ∀ x ∈ inp, x < bnd c) (N : ℕ)
    (hN : inp.length + T < N)
    (fl : ℕ → Fin (2 * bnd c + 1) → Bool) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (h0 : fl 0 = f0Of c) (hinit : ∀ p, p < N → ce 0 p = toF (cellN (bnd c) (c.init inp).stk p))
    (hF : ∀ k, fl (k + 1) =
      FOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p))))
    (hG : ∀ k p, p < N → ce (k + 1) p =
      GOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p)))
        (nbOf N ce k p))
    (k : ℕ) (hk : T < k) : fl k ⟨2 * bnd c, by omega⟩ = b := by
  have hhalt : ∀ t, T ≤ t → c.run inp t = c.run inp T := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ hout.1 s
  have hlen : ∀ t k, ((c.run inp t).stk.getD k []).length < N := by
    intro t k
    by_cases ht : t ≤ T
    · have := len_run c inp t k
      omega
    · rw [hhalt t (by omega)]
      have := len_run c inp T k
      omega
  have hs := (sim c inp N hinp hlen fl ce h0 hinit hF hG k).2.1
  rw [hs]
  have hB : 2 ≤ bnd c := by unfold bnd; omega
  unfold toF flagN
  simp only
  rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show (decide ((c.run inp k').pc = none) &&
    decide (topIndex ((c.run inp k').stk.getD c.kout []) = 2)) = b
  rw [hhalt k' (by omega), hout.1, hout.2]
  cases b <;> simp [topIndex, bitCode]

theorem inp_rev (n m p : ℕ) (hp : p < n * n) :
    (((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map
      (fun b => cond b 1 0)).reverse.getD p 0 =
      cond (PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) 1 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hp)]
  simp [List.getElem?_map, List.getElem?_range (show n * n - 1 - p < n * n by omega)]

theorem g0_init (c : Code) (n m p : ℕ) :
    g0Of c (decide (p < n * n) &&
        PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n))
      (decide (p < n * n)) =
      toF (cellN (bnd c) (c.init (((List.range (n * n)).map
        (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map
          (fun b => cond b 1 0))).stk p) := by
  unfold g0Of toF
  funext i
  unfold cellN
  split
  · rfl
  show tb (((List.replicate c.nstk []).set c.kin _).getD _ []) 0 _ =
    tb (((List.replicate c.nstk []).set c.kin _).getD _ []) p _
  rw [getD_set, getD_set]
  have hrep : ∀ j, (List.replicate c.nstk ([] : List ℕ)).getD j [] = [] := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases h : (List.replicate c.nstk ([] : List ℕ))[j]? with
    | none => rfl
    | some l => rw [List.eq_of_mem_replicate (List.mem_of_getElem? h)]; rfl
  split
  · by_cases hp : p < n * n
    · simp only [hp, decide_true, if_true, Bool.true_and]
      unfold tb
      rw [inp_rev n m p hp]
      simp [hp]
    · simp only [hp, decide_false, Bool.false_eq_true, if_false]
      simp [tb, hp]
  · rw [hrep]
    simp [tb]

end PEqualNP.Outside.L_lib_25473_aux.B

namespace PEqualNP.Outside.L_lib_25473_aux

theorem thm19 : ∀ L : Language Bool, L ∈ PEqualNP.Library.P →
  ∃ (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool) (i0 : Fin a) (e : ℕ),
  ∀ (d n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool), e ≤ d → 2 ≤ n →
  let nb : ℕ → ℕ → Fin (2 * ρ + 1) → Fin c → Bool := fun k p j b => decide (ρ ≤ p + j.val ∧ p + j.val < n ^ d + ρ) && ce k (p + j.val - ρ) b;
  let pr : ℕ → Fin q → Bool := fun k j => (List.range (n ^ d)).any (fun p => P j (nb k p));
  fl 0 = f0 →
  (∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) && PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n))) →
  (∀ k : ℕ, fl (k + 1) = F (fl k) (pr k)) →
  (∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (pr k) (nb k p)) →
  ∀ k : ℕ, n ^ e ≤ k → (fl k i0 = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ L) := by
  intro L hL
  obtain ⟨f, hf, ⟨cM⟩⟩ := hL
  obtain ⟨c, d', hc⟩ :=
    PEqualNP.Outside.L_lib_25473_aux.B.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  obtain ⟨e, he⟩ :=
    PEqualNP.Outside.L_lib_25473_aux.B.polyBound (Polynomial.C d' * cM.time + Polynomial.C d')
  refine ⟨2 * PEqualNP.Outside.L_lib_25473_aux.B.bnd c + 1,
    1 + c.nstk * (PEqualNP.Outside.L_lib_25473_aux.B.bnd c + 1),
    c.nstk * PEqualNP.Outside.L_lib_25473_aux.B.bnd c, 1,
    PEqualNP.Outside.L_lib_25473_aux.B.f0Of c, PEqualNP.Outside.L_lib_25473_aux.B.g0Of c,
    PEqualNP.Outside.L_lib_25473_aux.B.PfOf c, PEqualNP.Outside.L_lib_25473_aux.B.FOf c,
    PEqualNP.Outside.L_lib_25473_aux.B.GOf c, ⟨2 * PEqualNP.Outside.L_lib_25473_aux.B.bnd c, by omega⟩,
    e, ?_⟩
  intro d n m fl ce hed hn nb pr h0 hinit hF hG k hk
  have hrun : ∀ z : List Bool, ∃ st, st ≤ cM.time.eval z.length ∧
      (flip bind (Turing.TM2.step cM.tm.m))^[st]
        (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
      some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) := fun z =>
    ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
  obtain ⟨st, hst, hev⟩ :=
    hrun ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)))
  have ho := hc _ _ st hev
  simp only [List.length_map, List.length_range] at hst
  have hT : d' * st + d' ≤ d' * cM.time.eval (n * n) + d' := by
    have := Nat.mul_le_mul_left d' hst
    omega
  have ho' := PEqualNP.Outside.L_lib_25473_aux.B.Code.outputsWithin_mono c _ hT _ ho
  have hbound := he n hn
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hbound
  have hNe : n ^ e ≤ n ^ d := Nat.pow_le_pow_right (by omega) hed
  have hB : 2 ≤ PEqualNP.Outside.L_lib_25473_aux.B.bnd c := by
    unfold PEqualNP.Outside.L_lib_25473_aux.B.bnd
    omega
  have hinp : ∀ x ∈ ((List.range (n * n)).map
      (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map (fun b => cond b 1 0),
      x < PEqualNP.Outside.L_lib_25473_aux.B.bnd c := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    cases b <;> simp <;> omega
  have hfin := PEqualNP.Outside.L_lib_25473_aux.B.final c _ _ _ ho' hinp (n ^ d)
    (by simp only [List.length_map, List.length_range]; omega) fl ce h0
    (fun p hp => (hinit p hp).trans (PEqualNP.Outside.L_lib_25473_aux.B.g0_init c n m p)) hF hG k
    (by omega)
  rw [hfin]
  exact (hf _).symm

end PEqualNP.Outside.L_lib_25473_aux

namespace PEqualNP.Outside.L_lib_25473_aux.A
open PEqualNP.UniformTemplate

private theorem wf_mono {r D D' : ℕ} {o : Bool} (hD : D ≤ D') :
    ∀ (j : ℕ) (l : List Rule), wfAux r D o j l = true → wfAux r D' o j l = true
  | _, [], _ => rfl
  | j, rl :: rest, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wf_mono hD (j + 1) rest h.2⟩
    have h1 := h.1
    cases rl <;> simp_all <;> omega

private theorem getRel_app (A B : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ A.length) :
    getRel (A ++ B) i = getRel A i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

private theorem grow_prv {n r m D : ℕ} (prv prv' : List ℕ)
    (hp : ∀ i, 1 ≤ i → i ≤ D → getRel prv' i = getRel prv i) :
    ∀ (j : ℕ) (cur : List ℕ) (l : List Rule), wfAux r D true j l = true →
      grow n r m prv' cur l = grow n r m prv cur l
  | _, _, [], _ => rfl
  | j, cur, rl :: rest, h => by
    simp only [wfAux, Bool.and_eq_true] at h
    have he : evalRule n r m prv' cur rl = evalRule n r m prv cur rl := by
      cases rl with
      | prev i =>
        have h1 := h.1
        simp only [decide_eq_true_eq] at h1
        exact hp i h1.1 h1.2
      | _ => rfl
    show grow n r m prv' (cur ++ [evalRule n r m prv' cur rl]) rest =
      grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rest
    rw [he]
    exact grow_prv prv prv' hp (j + 1) _ rest h.2

private theorem grow_prefix (n r m : ℕ) (prv : List ℕ) :
    ∀ (cur : List ℕ) (l : List Rule), ∃ ext : List ℕ, grow n r m prv cur l = cur ++ ext
  | cur, [] => ⟨[], by simp [grow]⟩
  | cur, rl :: rest => by
    obtain ⟨ext, he⟩ := grow_prefix n r m prv (cur ++ [evalRule n r m prv cur rl]) rest
    rw [List.append_assoc] at he
    exact ⟨[evalRule n r m prv cur rl] ++ ext, he⟩

private theorem iter_length (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), (iter n r m T k s).length = if k = 0 then s.length else T.length
  | 0, s => rfl
  | k + 1, s => by
    change (iter n r m T k (grow n r m s [] T)).length = _
    rw [iter_length n r m T k, grow_length]
    split <;> simp

private theorem app_step {n r m : ℕ} (T0 R : List Rule) (hwf : wfAux r T0.length true 0 T0 = true)
    (k : ℕ) (ext : List ℕ)
    (he : iter n r m (T0 ++ R) k ((T0 ++ R).map fun _ => 0) =
      iter n r m T0 k (T0.map fun _ => 0) ++ ext) :
    iter n r m (T0 ++ R) (k + 1) ((T0 ++ R).map fun _ => 0) =
      grow n r m (iter n r m T0 k (T0.map fun _ => 0) ++ ext)
        (iter n r m T0 (k + 1) (T0.map fun _ => 0)) R := by
  have hl : (iter n r m T0 k (T0.map fun _ => 0)).length = T0.length := by
    rw [iter_length]
    split <;> simp
  rw [iter_succ' n r m (T0 ++ R), iter_succ' n r m T0, he]
  show grow n r m _ [] (T0 ++ R) = _
  rw [grow_append, grow_prv (iter n r m T0 k (T0.map fun _ => 0)) _
    (fun i h1 h2 => getRel_app _ _ i h1 (by rw [hl]; exact h2)) 0 [] T0 hwf]
  rfl

private theorem iter_app {n r m : ℕ} (T0 R : List Rule) (hwf : wfAux r T0.length true 0 T0 = true) :
    ∀ k, ∃ ext, iter n r m (T0 ++ R) k ((T0 ++ R).map fun _ => 0) =
      iter n r m T0 k (T0.map fun _ => 0) ++ ext
  | 0 => ⟨R.map fun _ => 0, by simp [iter]⟩
  | k + 1 => by
    obtain ⟨ext, he⟩ := iter_app T0 R hwf k
    rw [app_step T0 R hwf k ext he]
    exact grow_prefix _ _ _ _ _ R

private theorem getRel_lt {N : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ N) (i : ℕ) :
    getRel l i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i - 1]? with
  | none => exact Nat.two_pow_pos N
  | some x => exact h x (List.mem_of_getElem? hx)

private theorem mask_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [mask_bit]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  omega

private theorem evalRule_lt {n r m : ℕ} {prv cur : List ℕ} (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact mask_lt _ _
  | eq a b => exact mask_lt _ _
  | lt a b => exact mask_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt hc k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt hc i) (getRel_lt hc k)
  | ex a i => exact mask_lt _ _
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (getRel_lt hc i)
  | prev i => exact getRel_lt hp i

private theorem grow_lt {n r m : ℕ} {prv : List ℕ} (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (cur : List ℕ) (l : List Rule), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ grow n r m prv cur l, x < 2 ^ (n ^ r)
  | cur, [], hc => hc
  | cur, rl :: rest, hc => grow_lt hp (cur ++ [evalRule n r m prv cur rl]) rest (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hc x h
      · rw [List.mem_singleton.mp h]
        exact evalRule_lt hp hc rl)

private theorem iter_lt (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), (∀ x ∈ s, x < 2 ^ (n ^ r)) → ∀ x ∈ iter n r m T k s, x < 2 ^ (n ^ r)
  | 0, _, h => h
  | k + 1, s, h => iter_lt n r m T k _ (grow_lt h [] T (by simp))

private theorem mask_self {N x : ℕ} (hx : x < 2 ^ N) : maskOf N (fun t => x.testBit t) = x := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [mask_bit]
  by_cases ht : t < N
  · rw [decide_eq_true ht, Bool.true_and]
  · rw [decide_eq_false ht, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

private def nge2 : Fm := .ex 0 (.neg (.eq 0 1))

private theorem nge2_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (t : ℕ) :
    truth n m σ nge2 t = decide (2 ≤ n) := by
  show (List.range n).any (fun v => !decide (dig n (setDig n t (0 + 1) v) (0 + 1) =
    dig n (setDig n t (0 + 1) v) (1 + 1))) = decide (2 ≤ n)
  have hd : ∀ v, v < n → dig n (setDig n t (0 + 1) v) (0 + 1) = v ∧
      dig n (setDig n t (0 + 1) v) (1 + 1) = dig n t (1 + 1) := fun v hv =>
    ⟨by rw [dig_set hn hv, if_pos rfl], by rw [dig_set hn hv, if_neg (by omega)]⟩
  have hl := digit_lt hn t (1 + 1)
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [List.mem_range] at hv
    rw [(hd v hv).1, (hd v hv).2] at h
    have hne : v ≠ dig n t (1 + 1) := by
      intro he
      rw [he] at h
      simp at h
    omega
  · intro h2
    by_cases hz : dig n t (1 + 1) = 0
    · refine ⟨1, List.mem_range.mpr (by omega), ?_⟩
      rw [(hd 1 (by omega)).1, (hd 1 (by omega)).2, hz]
      rfl
    · refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
      rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2, decide_eq_false (fun h => hz h.symm)]
      rfl

private def outF (j : ℕ) (b : Bool) : Fm :=
  boolFn 2 (fun v => if v 1 = true then v 0 else b) (fun i => if i = 0 then .rel j else nge2)

private theorem outF_truth {n m j : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (b : Bool) (t : ℕ) :
    truth n m σ (outF j b) t = if 2 ≤ n then σ j t else b := by
  unfold outF
  rw [boolFn_truth]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, if_true, if_pos rfl,
    show ¬ (1 : ℕ) = 0 by omega, if_false, truth, nge2_truth hn]
  by_cases h : 2 ≤ n <;> simp [h]

private theorem outF_valid {r K j : ℕ} (hr : 2 ≤ r) (hj1 : 1 ≤ j) (hjK : j ≤ K) (b : Bool) :
    valid r K (outF j b) := by
  unfold outF
  refine boolFn_valid (by omega) _ _ _ fun i _ => ?_
  split
  · exact ⟨hj1, hjK⟩
  · exact ⟨by omega, by omega, by omega⟩

private def runC (a c q ρ d n m : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool)
    (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool) :
    ℕ → (Fin a → Bool) × (ℕ → Fin c → Bool)
  | 0 => (f0, fun p => g0 (decide (p < n * n) &&
      adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n)))
  | k + 1 =>
    ((F (runC a c q ρ d n m f0 g0 P F G k).1 (fun j => (List.range (n ^ d)).any (fun p =>
        P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) &&
          (runC a c q ρ d n m f0 g0 P F G k).2 (p + j'.val - ρ) b)))),
      fun p => G (runC a c q ρ d n m f0 g0 P F G k).1 (fun j => (List.range (n ^ d)).any (fun p =>
        P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) &&
          (runC a c q ρ d n m f0 g0 P F G k).2 (p + j'.val - ρ) b)))
        (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) &&
          (runC a c q ρ d n m f0 g0 P F G k).2 (p + j'.val - ρ) b))

private theorem glue (L : Language Bool) (a c q ρ : ℕ) (f0 : Fin a → Bool)
    (g0 : Bool → Bool → Fin c → Bool) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (i0 : Fin a) (e : ℕ) (b : Bool) (hb : b = true ↔ [false] ∈ L)
    (H : ∀ d n m : ℕ, e ≤ d → 2 ≤ n → ∀ k : ℕ, n ^ e ≤ k →
      ((runC a c q ρ d n m f0 g0 P F G k).1 i0 = true ↔
        (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) ∈ L)) :
    ∃ (r : ℕ) (T : List Rule), WellFormed r true T = true ∧
      ∀ n m : ℕ, 1 ≤ n → (answer n r m T = true ↔
        (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) ∈ L) := by
  have hd : 2 ≤ e + 2 := by omega
  let fs := fsOf a c q (e + 2) ρ P F G f0 g0
  let T0 := tmpl fs
  let j := resPos (fs.length + 2) fs i0.val
  let R := rules T0.length (outF j b)
  have hwf0 : WellFormed (2 * (e + 2) + 1) true T0 = true :=
    tmpl_wf (by omega) _ (fsOf_valid hd le_rfl P F G f0 g0)
  have hwf0' : wfAux (2 * (e + 2) + 1) T0.length true 0 T0 = true := by
    unfold WellFormed at hwf0
    exact (Bool.and_eq_true _ _).mp hwf0 |>.2
  have hfsl : fs.length = a + c := fsOf_length a c q (e + 2) ρ P F G f0 g0
  have hj := resPos_bounds fs i0.val (by rw [hfsl]; omega)
  have hR : R.length = size (outF j b) := rules_length _ _
  refine ⟨2 * (e + 2) + 1, T0 ++ R, ?_, fun n m hn => ?_⟩
  · unfold WellFormed
    rw [Bool.and_eq_true]
    refine ⟨by simp [T0, tmpl], ?_⟩
    rw [wf_append, Bool.and_eq_true, Nat.zero_add]
    refine ⟨wf_mono (by simp) 0 T0 hwf0', rules_wf _ le_rfl ?_⟩
    exact outF_valid (by omega) hj.1 hj.2 b
  · have hn0 : 0 < n := by omega
    have hT0 : 2 ≤ T0.length := by simp only [T0, tmpl, List.length_cons]; omega
    have hTR : 2 ≤ (T0 ++ R).length := by rw [List.length_append]; omega
    obtain ⟨K, hK⟩ : ∃ K, (T0 ++ R).length * n ^ (2 * (e + 2) + 1) = K + 1 :=
      ⟨(T0 ++ R).length * n ^ (2 * (e + 2) + 1) - 1,
        (Nat.sub_add_cancel (Nat.mul_pos (by omega) (pow_pos hn0 _))).symm⟩
    have hKe : n ^ e ≤ K := by
      have h1 : n ^ e ≤ n ^ (2 * (e + 2) + 1) := Nat.pow_le_pow_right hn0 (by omega)
      have h2 := hTR
      have h3 : 1 ≤ n ^ (2 * (e + 2) + 1) := Nat.one_le_pow _ _ hn0
      nlinarith
    obtain ⟨ext, he⟩ := iter_app (n := n) (m := m) T0 R hwf0' K
    have hstep := app_step (n := n) (m := m) T0 R hwf0' K ext he
    let cur := iter n (2 * (e + 2) + 1) m T0 (K + 1) (T0.map fun _ => 0)
    have hcl : cur.length = T0.length := by
      show (iter n (2 * (e + 2) + 1) m T0 (K + 1) (T0.map fun _ => 0)).length = _
      rw [iter_length]
      simp
    have hcb : ∀ x ∈ cur, x < 2 ^ (n ^ (2 * (e + 2) + 1)) :=
      iter_lt n _ m T0 (K + 1) _ (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact Nat.two_pow_pos _)
    have hval := rules_eval (outF j b) (prv := iter n (2 * (e + 2) + 1) m T0 K (T0.map fun _ => 0) ++ ext)
      (σ := fun i t => (getRel cur i).testBit t) (K := T0.length) (m := m) (r := 2 * (e + 2) + 1)
      (cur := cur) hn0 (by omega)
      (outF_valid (by omega) hj.1 hj.2 b)
      (fun i _ _ => (mask_self (getRel_lt hcb i)).symm)
    rw [hcl] at hval
    have htr : truth n m (fun i t => (getRel cur i).testBit t) (outF j b) =
        fun t => if 2 ≤ n then (getRel cur j).testBit t else b := funext (outF_truth hn0 b)
    have hans : answer n (2 * (e + 2) + 1) m (T0 ++ R) =
        (maskOf (n ^ (2 * (e + 2) + 1)) (fun t => if 2 ≤ n then (getRel cur j).testBit t else b) ==
          2 ^ (n ^ (2 * (e + 2) + 1)) - 1) := by
      show (getRel (iter n (2 * (e + 2) + 1) m (T0 ++ R)
        ((T0 ++ R).length * n ^ (2 * (e + 2) + 1)) ((T0 ++ R).map fun _ => 0)) (T0 ++ R).length ==
          2 ^ (n ^ (2 * (e + 2) + 1)) - 1) = _
      rw [hK, hstep, List.length_append, hR, hval, htr]
    rw [hans]
    have hfull : 2 ^ (n ^ (2 * (e + 2) + 1)) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (n ^ (2 * (e + 2) + 1)) :=
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ hn0)
      omega
    by_cases h2 : 2 ≤ n
    · simp only [h2, if_true]
      rw [mask_self (getRel_lt hcb j)]
      have hflag := (main_aux a c q ρ f0 g0 P F G (e + 2) hd n m
        (fun k => (runC a c q ρ (e + 2) n m f0 g0 P F G k).1)
        (fun k => (runC a c q ρ (e + 2) n m f0 g0 P F G k).2) hn rfl (fun _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ => rfl) K).1 i0
      rw [← H (e + 2) n m (by omega) h2 K hKe]
      show (getRel cur j == _) = true ↔ _
      rw [hflag]
      by_cases hf : (runC a c q ρ (e + 2) n m f0 g0 P F G K).1 i0 = true
      · rw [if_pos hf]
        simp [hf]
      · rw [if_neg hf]
        simp [hf, Ne.symm hfull]
    · have h1 : n = 1 := by omega
      simp only [h2, if_false]
      rw [mask_const]
      have hw : (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) = [false] := by
        subst h1
        simp [adj]
      rw [hw, ← hb]
      cases b
      · simp [Ne.symm hfull]
      · simp

end PEqualNP.Outside.L_lib_25473_aux.A

namespace PEqualNP.Outside.L_lib_25473_aux

theorem thm21 : ∀ L : Language Bool, L ∈ PEqualNP.Library.P →
  ∃ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r true T = true ∧
  ∀ n m : ℕ, 1 ≤ n → (PEqualNP.UniformTemplate.answer n r m T = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ L) := by
  classical
  intro L hL
  obtain ⟨a, c, q, ρ, f0, g0, P, F, G, i0, e, H19⟩ := PEqualNP.Outside.L_lib_25473_aux.thm19 L hL
  exact PEqualNP.Outside.L_lib_25473_aux.A.glue L a c q ρ f0 g0 P F G i0 e (decide ([false] ∈ L))
    (by simp) (fun d n m hed hn k hk => H19 d n m
      (fun k => (PEqualNP.Outside.L_lib_25473_aux.A.runC a c q ρ d n m f0 g0 P F G k).1)
      (fun k => (PEqualNP.Outside.L_lib_25473_aux.A.runC a c q ρ d n m f0 g0 P F G k).2)
      hed hn rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) k hk)

end PEqualNP.Outside.L_lib_25473_aux

namespace PEqualNP.Outside.L_lib_25473_aux.C

open PEqualNP.UniformTemplate

lemma encode_col {n m : ℕ} (col : ℕ → ℕ) (hcol : ∀ u < n, col u < 3)
    (hproper : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) :
    threeCol n m = true := by
  let ds := (List.range n).map col
  have hds : ∀ d ∈ ds, d < 3 := by
    intro d hd
    rcases List.mem_map.mp (show d ∈ (List.range n).map col from hd) with ⟨u, hu, rfl⟩
    exact hcol u (List.mem_range.mp hu)
  have hc : Nat.ofDigits 3 ds < 3 ^ n := by
    simpa only [ds, List.length_map, List.length_range] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < (3 : ℕ)) hds
  have hdig (u : ℕ) (hu : u < n) : dig 3 (Nat.ofDigits 3 ds) (u + 1) = col u := by
    have hidx : u < ds.length := by
      simpa only [ds, List.length_map, List.length_range] using hu
    have hh : (ds.drop u).head! = col u := by
      apply List.head!_of_head?
      rw [List.head?_drop, List.getElem?_eq_getElem hidx]
      simp only [ds, List.getElem_map, List.getElem_range]
    rw [dig, Nat.add_sub_cancel,
      Nat.ofDigits_div_pow_eq_ofDigits_drop u (by decide) ds hds,
      Nat.ofDigits_mod_eq_head!, hh, Nat.mod_eq_of_lt (hcol u hu)]
  unfold threeCol
  refine List.any_eq_true.mpr ⟨Nat.ofDigits 3 ds, List.mem_range.mpr hc, ?_⟩
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  cases he : adj m u v with
  | false => simp
  | true =>
    have hne : (col u == col v) = false := beq_eq_false_iff_ne.mpr (hproper u hu' v hv' he)
    simp [hdig u hu', hdig v hv', hne]

lemma decode_col {n m : ℕ} (h : threeCol n m = true) :
    ∃ col : ℕ → ℕ, (∀ u < n, col u < 3) ∧
      ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v := by
  unfold threeCol at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  refine ⟨fun u => dig 3 c (u + 1), fun u _ => Nat.mod_lt _ (by norm_num), ?_⟩
  intro u hu v hv ha heq
  have h1 := List.all_eq_true.mp hc u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
  simp [ha, heq] at h2

lemma getD_adj {n m i j : ℕ} (hi : i < n) (hj : j < n) :
    ((List.range (n * n)).map (fun i => adj m (i / n) (i % n))).getD (i * n + j) false
      = adj m i j := by
  have hlt : i * n + j < n * n := by nlinarith
  have hn : 0 < n := by omega
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  have h1 : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [h1, h2]

end PEqualNP.Outside.L_lib_25473_aux.C

namespace PEqualNP.Outside.L_lib_25473_aux

open PEqualNP.Outside.L_lib_25473_aux.C in
theorem thm22 : (
  ∀ n m : ℕ, 1 ≤ n →
    ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ ({w : List Bool | ∃ n' : ℕ, w.length = n' * n' ∧ ∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n' → j < n' → w.getD (i * n' + j) false = true → c i ≠ c j} : Language Bool) ↔ PEqualNP.UniformTemplate.threeCol n m = true)
  ) := by
  intro n m hn
  constructor
  · rintro ⟨n', hlen, c, hc⟩
    simp only [List.length_map, List.length_range] at hlen
    have hn' : n' = n := (Nat.mul_self_inj.mp hlen.symm)
    subst hn'
    refine encode_col (fun u => (c u).val) (fun u _ => (c u).isLt) ?_
    intro u hu v hv ha heq
    exact hc u v hu hv (by rw [getD_adj hu hv]; exact ha) (Fin.ext heq)
  · intro h
    obtain ⟨col, hc3, hcp⟩ := decode_col h
    refine ⟨n, by simp, fun u => ⟨col u % 3, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    intro i j hi hj hw heq
    rw [getD_adj hi hj] at hw
    have := congrArg Fin.val heq
    simp only at this
    rw [Nat.mod_eq_of_lt (hc3 i hi), Nat.mod_eq_of_lt (hc3 j hj)] at this
    exact hcp i hi j hj hw this

theorem cond23 (h3 : ({w : List Bool | ∃ n' : ℕ, w.length = n' * n' ∧ ∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n' → j < n' → w.getD (i * n' + j) false = true → c i ≠ c j} : Language Bool) ∈ PEqualNP.Library.NP) :
    PEqualNP.Library.P = PEqualNP.Library.NP →
  ∃ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r true T = true ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, PEqualNP.UniformTemplate.answer n r m T = PEqualNP.UniformTemplate.threeCol n m := by
  intro hPNP
  have hP : ({w : List Bool | ∃ n' : ℕ, w.length = n' * n' ∧ ∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n' → j < n' → w.getD (i * n' + j) false = true → c i ≠ c j} : Language Bool) ∈ PEqualNP.Library.P := by
    rw [hPNP]
    exact h3
  obtain ⟨r, T, hwf, h⟩ := thm21 _ hP
  refine ⟨r, T, hwf, fun n hn m => ?_⟩
  exact Bool.eq_iff_iff.mpr ((h n m hn).trans (thm22 n m hn))

end PEqualNP.Outside.L_lib_25473_aux

theorem PEqualNP.Outside.L_lib_25473 : PEqualNP.Library.P = PEqualNP.Library.NP →
  ∃ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r true T = true ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, PEqualNP.UniformTemplate.answer n r m T = PEqualNP.UniformTemplate.threeCol n m := by
  exact PEqualNP.Outside.L_lib_25473_aux.cond23 PEqualNP.Outside.L_lib_25473_aux.T.V3.L3_NP
