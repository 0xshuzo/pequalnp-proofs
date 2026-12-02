import PEqualNP.Defs
import PEqualNP.Defs.TopForm
import PEqualNP.Defs.Represents
import Mathlib

namespace PEqualNP.Outside.L_lib_2549_aux.Nec
open PEqualNP.CircuitLowerBounds

inductive Expr
  | lit (key : Nat) (sign : Bool)
  | and (l r : Expr)
  | or (l r : Expr)

def Expr.eval : Expr → (Nat → Bool) → Bool
  | .lit k sign, x => if sign then x k else !x k
  | .and p q, x => p.eval x && q.eval x
  | .or p q, x => p.eval x || q.eval x

def occurrences (i : Nat) : Expr → ℕ
  | .lit k _ => if k = i then 1 else 0
  | .and p q => occurrences i p + occurrences i q
  | .or p q => occurrences i p + occurrences i q

def hasPair (i j : Nat) (p : Expr) : Prop :=
  0 < occurrences i p ∨ 0 < occurrences j p

def pairInput (i j : Nat) (base : Nat → Bool) (a b : Bool) (k : Nat) : Bool :=
  if k = i then a else if k = j then b else base k

def pairValue (i j : Nat) (base : Nat → Bool) (p : Expr) :
    Bool → Bool → Bool :=
  fun a b => p.eval (pairInput i j base a b)

def binOp (conj : Bool) (a b : Bool) : Bool :=
  if conj then a && b else a || b

noncomputable def combine (conj : Bool) (i j : Nat) (p q : Expr)
    (P Q : Bool → Bool → Bool) : Bool → Bool → Bool := by
  classical
  exact if hasPair i j p then
    if hasPair i j q then fun a b => binOp conj (P a b) (Q a b) else P
    else Q

noncomputable def pairKernel (i j : Nat) : Expr → Bool → Bool → Bool
  | .lit k sign => fun a b =>
    let bit := if k = i then a else if k = j then b else false
    if sign then bit else !bit
  | .and p q => combine true i j p q (pairKernel i j p) (pairKernel i j q)
  | .or p q => combine false i j p q (pairKernel i j p) (pairKernel i j q)

theorem eval_agree (p : Expr) {x y : Nat → Bool}
    (h : ∀ k, 0 < occurrences k p → x k = y k) : p.eval x = p.eval y := by
  induction p with
  | lit k s =>
    have e := h k (by simp [occurrences])
    simp [Expr.eval, e]
  | and p q ihp ihq =>
    simp only [Expr.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]
  | or p q ihp ihq =>
    simp only [Expr.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]

private theorem absent_left {i j : Nat} {base : Nat → Bool} {p : Expr}
    (h : occurrences i p = 0) (a a' b : Bool) :
    pairValue i j base p a b = pairValue i j base p a' b := by
  apply eval_agree
  intro k hk
  have ne : k ≠ i := by rintro rfl; omega
  simp [pairInput, ne]

private theorem absent_right {i j : Nat} {base : Nat → Bool} {p : Expr}
    (h : occurrences j p = 0) (a b b' : Bool) :
    pairValue i j base p a b = pairValue i j base p a b' := by
  apply eval_agree
  intro k hk
  have ne : k ≠ j := by rintro rfl; omega
  simp [pairInput, ne]

def changes (f : Bool → Bool → Bool) : Prop :=
  ∃ b, f false b ≠ f true b

private theorem changes_left {op : Bool → Bool → Bool} {P Q : Bool → Bool → Bool}
    (h : changes fun a b => op (P a b) (Q a b))
    (hQ : ∀ b, Q false b = Q true b) : changes P := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun hp => hb (by
    change op (P false b) (Q false b) = op (P true b) (Q true b)
    rw [hp, hQ])⟩

private theorem changes_right {op : Bool → Bool → Bool} {P Q : Bool → Bool → Bool}
    (h : changes fun a b => op (P a b) (Q a b))
    (hP : ∀ b, P false b = P true b) : changes Q := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun hq => hb (by
    change op (P false b) (Q false b) = op (P true b) (Q true b)
    rw [hq, hP])⟩

private theorem constant_pair {i j : Nat} {base : Nat → Bool} {p : Expr}
    (h : ¬ hasPair i j p) (a b : Bool) :
    pairValue i j base p a b = pairValue i j base p false false := by
  have hi : occurrences i p = 0 := by
    by_contra e
    exact h (Or.inl (by omega))
  have hj : occurrences j p = 0 := by
    by_contra e
    exact h (Or.inr (by omega))
  exact (absent_left hi a false b).trans (absent_right hj false b false)

private theorem neutral_right (conj c : Bool) (P : Bool → Bool → Bool)
    (h : ∃ a b a' b', binOp conj (P a b) c ≠ binOp conj (P a' b') c) :
    ∀ a b, binOp conj (P a b) c = P a b := by
  cases conj <;> cases c <;> simp [binOp] at h ⊢

private theorem bin_comm (conj a b : Bool) : binOp conj a b = binOp conj b a := by
  cases conj <;> cases a <;> cases b <;> rfl

private theorem combine_stable (i j : Nat) (base : Nat → Bool)
    (conj : Bool) (p q : Expr)
    (hi : occurrences i p + occurrences i q ≤ 1)
    (hj : occurrences j p + occurrences j q ≤ 1)
    (present : hasPair i j p ∨ hasPair i j q)
    (dep_i : 0 < occurrences i p + occurrences i q →
      changes fun a b => binOp conj (pairValue i j base p a b) (pairValue i j base q a b))
    (dep_j : 0 < occurrences j p + occurrences j q →
      changes fun b a => binOp conj (pairValue i j base p a b) (pairValue i j base q a b))
    (ihp : occurrences i p ≤ 1 → occurrences j p ≤ 1 → hasPair i j p →
      (0 < occurrences i p → changes (pairValue i j base p)) →
      (0 < occurrences j p → changes fun b a => pairValue i j base p a b) →
      ∀ a b, pairValue i j base p a b = pairKernel i j p a b)
    (ihq : occurrences i q ≤ 1 → occurrences j q ≤ 1 → hasPair i j q →
      (0 < occurrences i q → changes (pairValue i j base q)) →
      (0 < occurrences j q → changes fun b a => pairValue i j base q a b) →
      ∀ a b, pairValue i j base q a b = pairKernel i j q a b)
    (a b : Bool) :
    binOp conj (pairValue i j base p a b) (pairValue i j base q a b) =
      combine conj i j p q (pairKernel i j p) (pairKernel i j q) a b := by
  classical
  have pl : hasPair i j p → ∀ a b, pairValue i j base p a b = pairKernel i j p a b := by
    intro hp
    apply ihp (by omega) (by omega) hp
    · intro h
      exact changes_left (dep_i (by omega)) (fun b => absent_left (by omega) false true b)
    · intro h
      exact changes_left (dep_j (by omega)) (fun a => absent_right (by omega) a false true)
  have ql : hasPair i j q → ∀ a b, pairValue i j base q a b = pairKernel i j q a b := by
    intro hq
    apply ihq (by omega) (by omega) hq
    · intro h
      exact changes_right (dep_i (by omega)) (fun b => absent_left (by omega) false true b)
    · intro h
      exact changes_right (dep_j (by omega)) (fun a => absent_right (by omega) a false true)
  have nonconst : ∃ a b a' b',
      binOp conj (pairValue i j base p a b) (pairValue i j base q a b) ≠
        binOp conj (pairValue i j base p a' b') (pairValue i j base q a' b') := by
    unfold hasPair at present
    rcases present with (h | h) | (h | h)
    · obtain ⟨b, h⟩ := dep_i (by omega)
      exact ⟨false, b, true, b, h⟩
    · obtain ⟨a, h⟩ := dep_j (by omega)
      exact ⟨a, false, a, true, h⟩
    · obtain ⟨b, h⟩ := dep_i (by omega)
      exact ⟨false, b, true, b, h⟩
    · obtain ⟨a, h⟩ := dep_j (by omega)
      exact ⟨a, false, a, true, h⟩
  by_cases hp : hasPair i j p
  · by_cases hq : hasPair i j q
    · simp [combine, hp, hq, pl hp, ql hq]
    · rw [constant_pair hq a b]
      have hn := nonconst
      simp_rw [constant_pair hq] at hn
      rw [neutral_right conj _ _ hn a b, pl hp]
      simp [combine, hp, hq]
  · have hq := present.resolve_left hp
    rw [constant_pair hp a b, bin_comm]
    have hn := nonconst
    simp_rw [constant_pair hp, bin_comm conj (pairValue i j base p false false)] at hn
    rw [neutral_right conj _ _ hn a b, ql hq]
    simp [combine, hp]

private theorem stable_pair (i j : Nat) (base : Nat → Bool) (p : Expr)
    (hi : occurrences i p ≤ 1) (hj : occurrences j p ≤ 1) (present : hasPair i j p)
    (dep_i : 0 < occurrences i p → changes (pairValue i j base p))
    (dep_j : 0 < occurrences j p → changes fun b a => pairValue i j base p a b) :
    ∀ a b, pairValue i j base p a b = pairKernel i j p a b := by
  induction p with
  | lit k s =>
    intro a b
    by_cases hki : k = i
    · simp [pairValue, pairKernel, Expr.eval, pairInput, hki]
    · have hkj : k = j := by
        by_contra h
        simp [hasPair, occurrences, hki, h] at present
      simp [pairValue, pairKernel, Expr.eval, pairInput, hkj]
  | and p q ihp ihq =>
    have present' : hasPair i j p ∨ hasPair i j q := by
      unfold hasPair at *
      simp only [occurrences] at present
      omega
    exact combine_stable i j base true p q hi hj present' dep_i dep_j ihp ihq
  | or p q ihp ihq =>
    have present' : hasPair i j p ∨ hasPair i j q := by
      unfold hasPair at *
      simp only [occurrences] at present
      omega
    exact combine_stable i j base false p q hi hj present' dep_i dep_j ihp ihq

theorem fixed_pair_invariant (i j : Nat) (p : Expr)
    (hi : occurrences i p ≤ 1) (hj : occurrences j p ≤ 1)
    (baseA baseO : Nat → Bool) (outerA outerO : Bool → Bool)
    (hA : ∀ a b, outerA (pairValue i j baseA p a b) = (a && b))
    (hO : ∀ a b, outerO (pairValue i j baseO p a b) = (a || b)) : False := by
  have depAi : changes (pairValue i j baseA p) := by
    refine ⟨true, fun h => ?_⟩
    have e := congrArg outerA h
    rw [hA, hA] at e
    cases e
  have depAj : changes fun b a => pairValue i j baseA p a b := by
    refine ⟨true, fun h => ?_⟩
    have e := congrArg outerA h
    rw [hA, hA] at e
    cases e
  have depOi : changes (pairValue i j baseO p) := by
    refine ⟨false, fun h => ?_⟩
    have e := congrArg outerO h
    rw [hO, hO] at e
    cases e
  have depOj : changes fun b a => pairValue i j baseO p a b := by
    refine ⟨false, fun h => ?_⟩
    have e := congrArg outerO h
    rw [hO, hO] at e
    cases e
  have present : hasPair i j p := by
    left
    by_contra! h
    obtain ⟨b, hb⟩ := depAi
    exact hb (absent_left (by omega) false true b)
  have stableA := stable_pair i j baseA p hi hj present (fun _ => depAi) (fun _ => depAj)
  have stableO := stable_pair i j baseO p hi hj present (fun _ => depOi) (fun _ => depOj)
  simp_rw [stableA] at hA
  simp_rw [stableO] at hO
  have ne : pairKernel i j p false false ≠ pairKernel i j p false true := by
    intro e
    have f := congrArg outerO e
    rw [hO, hO] at f
    cases f
  have zeros := hA false false
  have other := hA false true
  have one := hA true true
  cases hk : pairKernel i j p false false <;>
    cases hl : pairKernel i j p false true <;>
    cases hm : pairKernel i j p true true <;>
    simp_all

def upd (s : Nat → Bool) (k : Nat) (v : Bool) (i : Nat) := if i = k then v else s i

def Expr.sub (k : Nat) (e : Expr) : Expr → Expr
  | .lit i s => if i = k then e else .lit i s
  | .and l r => .and (l.sub k e) (r.sub k e)
  | .or l r => .or (l.sub k e) (r.sub k e)

def Pos : Expr → Prop
  | .lit _ s => s = true
  | .and a b | .or a b => Pos a ∧ Pos b

theorem sub_eval (k : Nat) (e f : Expr) (x : Nat → Bool) (h : Pos f) :
    (f.sub k e).eval x = f.eval (upd x k (e.eval x)) := by
  induction f with
  | lit i s => change s = true at h; subst s; by_cases hi : i = k <;> simp [Expr.sub,Expr.eval,upd,hi]
  | and a b ia ib => simp [Expr.sub, Expr.eval, ia h.1, ib h.2]
  | or a b ia ib => simp [Expr.sub, Expr.eval, ia h.1, ib h.2]

theorem sub_pos {k : Nat} {e f : Expr} (he : Pos e) (hf : Pos f) : Pos (f.sub k e) := by
  induction f with
  | lit i s => by_cases hi : i = k <;> simp [Expr.sub,hi,he,hf]
  | and a b ia ib => exact ⟨ia hf.1,ib hf.2⟩
  | or a b ia ib => exact ⟨ia hf.1,ib hf.2⟩

theorem sub_occ (key k : Nat) (e f : Expr) :
    occurrences key (f.sub k e) = (if key = k then 0 else occurrences key f) +
      occurrences k f * occurrences key e := by
  induction f with
  | lit i s => by_cases h : i = k <;> by_cases h' : key = k <;> simp_all [Expr.sub,occurrences,eq_comm]
  | and a b ia ib => simp only [Expr.sub,occurrences,ia,ib]; split <;> ring
  | or a b ia ib => simp only [Expr.sub,occurrences,ia,ib]; split <;> ring

inductive Tape
  | done (f : Expr)
  | bind (key : Nat) (f : Expr) (tail : Tape)

def Tape.run : Tape → (Nat → Bool) → Bool
  | .done f, x => f.eval x
  | .bind k f t, x => t.run (upd x k (f.eval x))

def Tape.terms : Tape → List Expr
  | .done e => [e]
  | .bind _ e t => e :: t.terms

def Tape.occ (i : Nat) : Tape → Nat
  | .done e => occurrences i e
  | .bind _ e t => occurrences i e + t.occ i

def Tape.sub (k : Nat) (e : Expr) : Tape → Tape
  | .done a => .done (a.sub k e)
  | .bind w a t => .bind w (a.sub k e) (t.sub k e)

def Tape.safe (n : Nat) : Tape → Prop
  | .done f => Pos f
  | .bind w f t => n ≤ w ∧ Pos f ∧ t.safe n

theorem tape_occ_sub (i k : Nat) (e : Expr) (t : Tape) :
    (t.sub k e).occ i = (if i = k then 0 else t.occ i) + t.occ k * occurrences i e := by
  induction t with
  | done a => exact sub_occ i k e a
  | bind w a t ih => simp only [Tape.sub,Tape.occ,sub_occ,ih]; split <;> ring

theorem tape_sub_len (k : Nat) (e : Expr) (t : Tape) : (t.sub k e).terms.length = t.terms.length := by
  induction t <;> simp_all [Tape.sub,Tape.terms]

theorem tape_safe_weaken {a b : Nat} (h : a ≤ b) (t : Tape) (ht : t.safe b) : t.safe a := by
  induction t with
  | done e => exact ht
  | bind w f t ih => exact ⟨h.trans ht.1, ht.2.1, ih ht.2.2⟩

theorem tape_sub_safe {k n : Nat} {e : Expr} (he : Pos e) (t : Tape) (ht : t.safe n) :
    (t.sub k e).safe n := by
  induction t with
  | done a => exact sub_pos he ht
  | bind w f t ih => exact ⟨ht.1,sub_pos he ht.2.1,ih ht.2.2⟩

theorem tape_sub_run (k : Nat) (e : Expr) (t : Tape) (ht : t.safe (k+1))
    (early : ∀ i, 0 < occurrences i e → i < k) (x : Nat → Bool) :
    (t.sub k e).run x = t.run (upd x k (e.eval x)) := by
  induction t generalizing x with
  | done f => exact sub_eval k e f x ht
  | bind w f t ih =>
    simp only [Tape.run,Tape.sub,ih ht.2.2,sub_eval k e f x ht.2.1]
    congr 1
    have hw := ht.1
    have ee (b : Bool) : e.eval (upd x w b) = e.eval x := by
      apply eval_agree
      intro i hi
      have := early i hi
      simp [upd,show i ≠ w by omega]
    rw [ee]
    funext j
    by_cases hj : j = w <;> by_cases hk : j = k <;> simp_all [upd]
def owner (i : Nat) : Tape → Nat
  | .done _ => 0
  | .bind _ e t => if occurrences i e = 0 then owner i t + 1 else 0

theorem owner_lt (i : Nat) (t : Tape) : owner i t < t.terms.length := by
  induction t with
  | done e => simp [owner,Tape.terms]
  | bind w e t ih => simp only [owner,Tape.terms,List.length_cons]; split <;> omega

theorem run_agree (t : Tape) (x y : Nat → Bool)
    (h : ∀ i, 0 < t.occ i → x i = y i) : t.run x = t.run y := by
  induction t generalizing x y with
  | done e => exact eval_agree e h
  | bind w e t ih =>
    have he : e.eval x = e.eval y := eval_agree e (fun i hi => h i (by simp only [Tape.occ];omega))
    apply ih
    intro i hi
    by_cases hw : i = w <;> simp [upd,hw,he,h i (by simp only [Tape.occ];omega)]

theorem clash {k i j : Nat} (hi : i < k) (hj : j < k) (t : Tape) (ht : t.safe k)
    (ci : t.occ i ≤ 1) (cj : t.occ j ≤ 1) (eq : owner i t = owner j t)
    (baseA baseO : Nat → Bool)
    (ha : ∀ a b, t.run (pairInput i j baseA a b) = (a && b))
    (ho : ∀ a b, t.run (pairInput i j baseO a b) = (a || b)) : False := by
  induction t generalizing baseA baseO with
  | done e => exact fixed_pair_invariant i j e ci cj baseA baseO id id ha ho
  | bind w e t ih =>
    have hw := ht.1
    have hwi : w ≠ i := by omega
    have hwj : w ≠ j := by omega
    simp only [Tape.occ] at ci cj
    by_cases ei : occurrences i e = 0
    · have ej : occurrences j e = 0 := by
        by_contra hn
        simp [owner,ei,hn] at eq
      have same := (Nat.add_right_cancel (by simpa only [owner,if_pos ei,if_pos ej] using eq) : owner i t = owner j t)
      have commute (base : Nat → Bool) (a b : Bool) :
          upd (pairInput i j base a b) w (e.eval (pairInput i j base a b)) =
          pairInput i j (upd base w (e.eval base)) a b := by
        have stable : e.eval (pairInput i j base a b) = e.eval base := by
          apply eval_agree
          intro v hv
          have vi : v ≠ i := by rintro rfl;omega
          have vj : v ≠ j := by rintro rfl;omega
          simp [pairInput,vi,vj]
        funext v
        rw [stable]
        by_cases vi : v = i <;> by_cases vj : v = j <;> by_cases vw : v = w <;> simp_all [pairInput,upd]
      simp only [Tape.run,commute] at ha ho
      exact ih ht.2.2 (by omega) (by omega) same _ _ ha ho
    · have ej : occurrences j e ≠ 0 := by
        intro hn
        simp [owner,ei,hn] at eq
      have factor (base : Nat → Bool) (a b : Bool) :
          t.run (upd (pairInput i j base a b) w (e.eval (pairInput i j base a b))) =
          t.run (upd base w (e.eval (pairInput i j base a b))) := by
        apply run_agree
        intro v hv
        have vi : v ≠ i := by rintro rfl;omega
        have vj : v ≠ j := by rintro rfl;omega
        simp [upd,pairInput,vi,vj]
      simp only [Tape.run,factor] at ha ho
      exact fixed_pair_invariant i j e (by omega) (by omega) baseA baseO
        (fun v => t.run (upd baseA w v)) (fun v => t.run (upd baseO w v)) ha ho

theorem countCuts {p k : Nat} (rows : Fin p → Nat) (hr : ∀ z, rows z < k)
    (t : Tape) (ht : t.safe k) (hc : ∀ z, t.occ (rows z) ≤ 1)
    (probes : ∀ u v : Fin p, u ≠ v → ∃ A O : Nat → Bool,
      (∀ a b, t.run (pairInput (rows u) (rows v) A a b) = (a && b)) ∧
      (∀ a b, t.run (pairInput (rows u) (rows v) O a b) = (a || b))) : p ≤ t.terms.length := by
  let f (z : Fin p) : Fin t.terms.length := ⟨owner (rows z) t,owner_lt _ _⟩
  have inj : Function.Injective f := by
    intro u v he
    by_contra hne
    obtain ⟨A,O,ha,ho⟩ := probes u v hne
    exact clash (hr u) (hr v) t ht (hc u) (hc v) (congrArg Fin.val he) A O ha ho
  simpa using Fintype.card_le_of_injective f inj

end PEqualNP.Outside.L_lib_2549_aux.Nec
