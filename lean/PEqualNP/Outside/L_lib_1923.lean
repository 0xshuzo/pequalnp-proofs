import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1923_aux

open scoped BigOperators Classical
noncomputable section
theorem sum_trace_succ {M : Type} [Fintype M] (n : ℕ) (f : (Fin (n+1) → M) → ℚ) :
    ∑ t, f t = ∑ a : M, ∑ t : Fin n → M, f (Fin.cons a t) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => M)
  calc
    ∑ t, f t = ∑ z : M × (Fin n → M), f (e z) := (Equiv.sum_comp e f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

def outcome {M Q : Type} (P : Q → M → ℚ) (n : ℕ)
    (f : Fin n → (Fin n → M) → Q) (t : Fin n → M) : ℚ :=
  ∏ i, P (f i t) (t i)

theorem sum_outcome_pow {M Q : Type} [Fintype M] (P : Q → M → ℚ) (c : ℚ)
    [Nonempty M]
    (hs : ∀ q, ∑ a : M, P q a = c)
    (n : ℕ) (f : Fin n → (Fin n → M) → Q)
    (hf : ∀ (i : Fin n) (s t : Fin n → M),
      (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) :
    ∑ t : Fin n → M, outcome P n f t = c^n := by
  classical
  induction n with
  | zero => simp [outcome]
  | succ n ih =>
      let a₀ : M := Classical.choice inferInstance
      rw [sum_trace_succ]
      let g := fun (a : M) (i : Fin n) (t : Fin n → M) => f i.succ (Fin.cons a t)
      let q₀ := f 0 (fun _ => a₀)
      have h₀ (t : Fin (n+1) → M) : f 0 t = q₀ := hf 0 _ _ (by simp)
      have htail (a : M) : ∑ t : Fin n → M, outcome P n (g a) t = c^n := by
        apply ih
        intro i s t h
        apply hf
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ k =>
          simp only [Fin.cons_succ]
          exact h k (by simpa using hj)
      calc
        (∑ a : M, ∑ t : Fin n → M, outcome P (n+1) f (Fin.cons a t)) =
            ∑ a : M, P q₀ a * (∑ t : Fin n → M, outcome P n (g a) t) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [outcome, Fin.prod_univ_succ, Fin.cons_zero, h₀]
          simp [outcome, g]
        _ = c^(n+1) := by rw [pow_succ']; simp [htail, ← Finset.sum_mul, hs]

theorem sum_fibers {A M : Type} [Fintype A] [DecidableEq M] [Fintype M]
    (s : Finset A) (π : A → M) (w : A → ℚ) :
    (∑ a : M, (s.filter (fun x => π x = a)).sum w) = s.sum w := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Finset.sum_ite_eq]

theorem sum_fixed {M : Type} [Fintype M] [Nonempty M] (g : M → ℚ) (n : ℕ) :
    (∑ t : Fin n → M, ∏ i, g (t i)) = (∑ a : M, g a)^n :=
  sum_outcome_pow (fun (_ : Unit) => g) (∑ a, g a) (fun _ => rfl)
    n (fun _ _ => ()) (fun _ _ _ _ => rfl)


theorem overlap {M : Type} [Fintype M] (a b : M → ℚ)
    (ha : ∑ x : M, a x = 1) (hb : ∑ x : M, b x = 1) :
    (∑ x : M, |a x - b x|)/2 = 1 - ∑ x : M, min (a x) (b x) := by
  have he (x : M) : |a x - b x| = a x + b x - 2 * min (a x) (b x) := by
    rcases le_total (a x) (b x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
  ring


theorem same_filter {S : Type} (q : Finset S) (B : S → Prop) (d₁ d₂ : DecidablePred B) :
    @Finset.filter S B d₁ q = @Finset.filter S B d₂ q := by
  rw [Subsingleton.elim d₁ d₂]

theorem mem_inter_any {U : Type} (d : DecidableEq U) (a : U) (s t : Finset U) :
    a ∈ @min (Finset U) (@Finset.instMin U d) s t ↔ a ∈ s ∧ a ∈ t :=
  @Finset.mem_inter U d a s t

theorem univ_instances {U : Type} (d₁ d₂ : Fintype U) :
    @Finset.univ U d₁ = @Finset.univ U d₂ := by
  apply Finset.ext
  intro a
  exact ⟨fun _ => @Finset.mem_univ U d₂ a, fun _ => @Finset.mem_univ U d₁ a⟩

theorem mem_filter_univ_any {U : Type} (f : Fintype U) (P : U → Prop) (d : DecidablePred P) (a : U) :
    a ∈ @Finset.filter U P d (@Finset.univ U f) ↔ P a :=
  ⟨fun h => (@Finset.mem_filter U P d _ a).mp h |>.2,
    fun h => (@Finset.mem_filter U P d _ a).mpr ⟨@Finset.mem_univ U f a, h⟩⟩

theorem sum_univ_any {U R : Type} [AddCommMonoid R] (d₁ d₂ : Fintype U) (f : U → R) :
    (@Finset.univ U d₁).sum f = (@Finset.univ U d₂).sum f :=
  congrArg (fun s : Finset U => s.sum f) (univ_instances d₁ d₂)


abbrev Word (A : Type) (n : ℕ) := Fin n → A

def initial {A : Type} {n : ℕ} (i : Fin n) (x : Word A n) : Word A i.val :=
  fun j=>x (j.castLE i.isLt.le)

def before {A : Type} {n : ℕ} (i : Fin n) (s t : Word A n) : Prop :=
  ∀ j : Fin n,j < i → s j=t j

theorem prefix_eq {A : Type} {n : ℕ} (i : Fin n) (s t : Word A n) :
    initial i s=initial i t ↔ before i s t := by
  constructor
  · intro h j hj
    exact congrFun h (⟨j.val,hj⟩ : Fin i.val)
  · intro h
    funext j
    exact h _ j.isLt

abbrev Kernel (A : Type) (n : ℕ) := (i : Fin n) → Word A i.val → A → ℚ

def massAt {A : Type} {n : ℕ} (p : Kernel A n) (x : Word A n) : ℚ :=
  ∏ i,p i (initial i x) (x i)

def first {A : Type} {n : ℕ} (p : Kernel A (n+1)) : A → ℚ := p 0 (Fin.elim0)

def rest {A : Type} {n : ℕ} (p : Kernel A (n+1)) (a : A) : Kernel A n :=
  fun i x b=>p i.succ (Fin.cons a x) b

theorem prefix_cons {A : Type} {n : ℕ} (i : Fin n) (a : A) (x : Word A n) :
    initial i.succ (Fin.cons a x)=Fin.cons a (initial i x) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro k
    change x ⟨k.val,_⟩=x ⟨k.val,_⟩
    rfl

theorem massAt_cons {A : Type} {n : ℕ} (p : Kernel A (n+1)) (a : A) (x : Word A n) :
    massAt p (Fin.cons a x)=first p a*massAt (rest p a) x := by
  let f (i : Fin (n+1)) := p i (initial i (Fin.cons a x)) (Fin.cons (α:=fun _=>A) a x i)
  change (∏ i,f i)=_
  rw [Fin.prod_univ_succ f]
  have h₀ : f 0=first p a := by
    unfold f first
    rw [Fin.cons_zero]
    exact congrArg (fun y : Word A 0 => p 0 y a) (funext fun j => Fin.elim0 j)
  rw [h₀]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [f,rest]
  rw [prefix_cons,Fin.cons_succ]

def normalized {A : Type} [Fintype A] {n : ℕ} (p : Kernel A n) : Prop :=
  ∀ i x,∑ a,p i x a=1

theorem rest_normal {A : Type} [Fintype A] {n : ℕ} (p : Kernel A (n+1)) (hp : normalized p)
    (a : A) : normalized (rest p a) := fun i x=>hp _ _

theorem path_sum {A : Type} [Fintype A] {n : ℕ} (p : Kernel A n) (hp : normalized p) :
    (∑ x : Word A n,massAt p x)=1 := by
  induction n with
  | zero => simp [massAt]
  | succ n ih =>
    rw [sum_trace_succ]
    simp_rw [massAt_cons,←Finset.mul_sum]
    have hd (a : A) : (∑ x : Word A n,massAt (rest p a) x)=1 := ih _ (rest_normal p hp a)
    simp only [hd,mul_one]
    exact hp 0 _

theorem before_zero {A : Type} {n : ℕ} (s t : Word A (n+1)) : before 0 s t := by
  intro j h
  exact (Fin.not_lt_zero j h).elim

theorem before_cons {A : Type} {n : ℕ} (i : Fin n) (a b : A) (s t : Word A n) :
    before i.succ (Fin.cons a s) (Fin.cons b t) ↔ a=b ∧ before i s t := by
  constructor
  · intro h
    refine ⟨h 0 (by have:=i.isLt; change 0 < i.val+1; omega),fun j hj=>?_⟩
    exact h j.succ (by exact Fin.succ_lt_succ_iff.mpr hj)
  · rintro ⟨rfl,h⟩ j hj
    refine Fin.cases ?_ (fun k=>?_ ) j hj
    · intro _
      rfl
    · intro hk
      exact h k (Fin.succ_lt_succ_iff.mp hk)

def cutMass {A : Type} [Fintype A] {n : ℕ} (p : Kernel A n) (i : Fin n) (s : Word A n) : ℚ :=
  ∑ x,if before i s x then massAt p x else 0

def afterMass {A : Type} [Fintype A] {n : ℕ} (p : Kernel A n) (i : Fin n) (s : Word A n)
    (F : A → ℚ) : ℚ :=
  ∑ x,if before i s x then massAt p x*F (x i) else 0

theorem after_mass {A : Type} [Fintype A] {n : ℕ} (p : Kernel A n) (hp : normalized p)
    (i : Fin n) (s : Word A n) (F : A → ℚ) :
    afterMass p i s F=cutMass p i s*(∑ b,p i (initial i s) b*F b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let a := s 0
    let t : Word A n := fun j=>s j.succ
    have ht : s=Fin.cons a t := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [ht]
    clear ht
    cases i using Fin.cases with
    | zero =>
      unfold afterMass cutMass
      simp only [before_zero,if_true,path_sum p hp,one_mul]
      rw [sum_trace_succ]
      apply Finset.sum_congr rfl
      intro b _
      simp only [massAt_cons,Fin.cons_zero]
      have h (x : Word A n) : first p b* massAt (rest p b) x*F b =
          (first p b*F b)*massAt (rest p b) x := by ring
      simp only [h,←Finset.mul_sum,path_sum (rest p b) (rest_normal p hp b),mul_one]
      exact congrArg (fun y : Word A 0 => p 0 y b * F b) (Subsingleton.elim _ _)
    | succ j =>
      have factor (G : Word A n → ℚ) (b : A) :
          (∑ x : Word A n,if before j.succ (Fin.cons a t) (Fin.cons b x) then
            massAt p (Fin.cons b x)*G x else 0)=
          if a=b then first p a*(∑ x : Word A n,if before j t x then massAt (rest p a) x*G x else 0) else 0 := by
        by_cases ab : a=b
        · subst b
          simp only [before_cons,true_and,if_true,massAt_cons,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : before j t x <;> simp [h,mul_assoc]
        · simp [before_cons,ab]
      have hA : afterMass p j.succ (Fin.cons a t) F=
          first p a*afterMass (rest p a) j t F := by
        rw [afterMass,sum_trace_succ]
        simp_rw [Fin.cons_succ,factor (fun x=>F (x j))]
        rw [Finset.sum_ite_eq]
        simp [afterMass]
      have hB : cutMass p j.succ (Fin.cons a t)=first p a*cutMass (rest p a) j t := by
        rw [cutMass,sum_trace_succ]
        have he (b : A) :
            (∑ x : Word A n,if before j.succ (Fin.cons a t) (Fin.cons b x) then massAt p (Fin.cons b x) else 0)=
              if a=b then first p a*cutMass (rest p a) j t else 0 := by
          simpa only [cutMass,mul_one] using factor (fun _=>1) b
        simp only [he]
        rw [Finset.sum_ite_eq]
        simp
      rw [hA,hB,ih _ (rest_normal p hp a),prefix_cons]
      unfold rest
      ring

def push {A B : Type} [Fintype A] (r : A → B) (μ : A → ℚ) (b : B) := (Finset.univ.filter (fun a=>r a=b)).sum μ

theorem push_sum {A B : Type} [Fintype A] [Fintype B] (r : A → B) (μ : A → ℚ) (F : B → ℚ) :
    (∑ b,push r μ b*F b)=∑ a,μ a*F (r a) := by
  unfold push
  simp_rw [Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have he (b : B) : (if r a=b then μ a else 0)*F b=if r a=b then μ a*F b else 0 := by
    by_cases h : r a=b <;> simp [h]
  simp only [he]
  rw [Finset.sum_ite_eq]
  simp

theorem push_filter {A B : Type} [Fintype A] [Fintype B]
    (r : A → B) (μ : A → ℚ) (P : B → Prop) :
    (Finset.univ.filter P).sum (push r μ)=(Finset.univ.filter (fun a=>P (r a))).sum μ := by
  let F (b : B) : ℚ := if P b then 1 else 0
  have h := push_sum r μ F
  simp_rw [F,mul_ite,mul_one,mul_zero,←Finset.sum_filter] at h
  exact h

def complete {A : Type} [Nonempty A] {n : ℕ} (i : Fin n) (s : Word A i.val) : Word A n :=
  fun j=>if h : j < i then s ⟨j.val,h⟩ else Classical.choice inferInstance

theorem complete_prefix {A : Type} [Nonempty A] {n : ℕ} (i : Fin n) (s : Word A i.val) :
    initial i (complete i s)=s := by
  funext j
  have h : j.castLE i.isLt.le < i := j.isLt
  simp [initial,complete,h]

theorem sumByPrefix {A : Type} [Fintype A] [Nonempty A] {n : ℕ} (i : Fin n) (F : Word A n → ℚ) :
    (∑ x,F x)=∑ u : Word A i.val,∑ x,if before i (complete i u) x then F x else 0 := by
  have H (u : Word A i.val) (x : Word A n) : before i (complete i u) x ↔ initial i x=u := by
    rw [←prefix_eq,complete_prefix,eq_comm]
  calc
    (∑ x,F x) = ∑ u : Word A i.val,(Finset.univ.filter (fun x=>initial i x=u)).sum F :=
      (sum_fibers Finset.univ (initial i) F).symm
    _ = _ := by simp only [Finset.sum_filter,H]

def restrictedSum {A : Type} [Fintype A] (F : A → ℚ) (P : A → Prop) : ℚ :=
  (Finset.univ.filter P).sum F

theorem rest_sum {A : Type} [Fintype A] (F : A → ℚ) (P : A → Prop) :
    restrictedSum F P=∑ x,if P x then F x else 0 := by rw [restrictedSum,Finset.sum_filter]

theorem rest_congr {A : Type} [Fintype A] (F : A → ℚ) (P Q : A → Prop) (h : ∀ a,P a ↔ Q a) :
    restrictedSum F P=restrictedSum F Q := by
  apply congrArg (fun s : Finset A=>s.sum F)
  ext x
  simp only [Finset.mem_filter,h]

theorem rest_pred {A : Type} [Fintype A] (S : Finset A) (F : A → ℚ) (P : A → Prop)
    (h : ∀ a,a ∈ S ↔ P a) : S.sum F=restrictedSum F P := by
  apply congrArg (fun s : Finset A=>s.sum F)
  ext a
  simp only [h,Finset.mem_filter,Finset.mem_univ,true_and]

theorem rest_push {A B : Type} [Fintype A] [Fintype B]
    (r : A → B) (μ : A → ℚ) (P : B → Prop) :
    restrictedSum (push r μ) P=restrictedSum μ (P ∘ r) := push_filter r μ P

theorem after_indicator {A B : Type} [Fintype A] {n : ℕ} (p : Kernel A n) (hp : normalized p)
    (i : Fin n) (s : Word A n) (π : A → B) (x : B) :
    restrictedSum (massAt p) (fun t=>before i s t∧π (t i)=x)=
      restrictedSum (massAt p) (before i s) *
        restrictedSum (p i (initial i s)) (fun a=>π a=x) := by
  let F (a : A) : ℚ := if π a=x then 1 else 0
  have h := after_mass p hp i s F
  have l : afterMass p i s F=restrictedSum (massAt p) (fun t=>before i s t∧π (t i)=x) := by
    rw [afterMass,rest_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h₀ : before i s a <;> by_cases h₁ : π (a i)=x <;> simp [h₀,h₁,F]
  have r : (∑ b,p i (initial i s) b*F b)=restrictedSum (p i (initial i s)) (fun a=>π a=x) := by
    rw [rest_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : π a=x <;> simp [h,F]
  rw [l,r] at h
  rw [cutMass,←rest_sum] at h
  exact h

def takeMass {A : Type} (μ : A → ℚ) (P : A → Prop) (a : A) : ℚ := if P a then μ a else 0

theorem rest_take {A : Type} [Fintype A] (μ : A → ℚ) (P : A → Prop) :
    restrictedSum μ P=∑ a,takeMass μ P a := rest_sum _ _

theorem outer_factor {A : Type} [Fintype A] [Nonempty A] {n : ℕ} (μ : Word A n → ℚ)
    (i : Fin n) (T : Word A n → Prop) (G : Word A n → Prop) (d : ℚ)
    (ht : ∀ s t,before i s t → (T s ↔ T t))
    (hf : ∀ s,T s → restrictedSum μ (fun t=>before i s t∧G t)=restrictedSum μ (before i s)*d) :
    restrictedSum μ (fun x=>T x∧G x)=restrictedSum μ T*d := by
  rw [rest_take,rest_take,
    sumByPrefix i (takeMass μ (fun x=>T x∧G x)),sumByPrefix i (takeMass μ T),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  let s := complete i a
  by_cases he : T s
  · have h₁ : (∑ x,if before i s x then takeMass μ (fun y=>T y∧G y) x else 0)=
        restrictedSum μ (fun x=>before i s x∧G x) := by
      rw [rest_take]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : before i s x
      · simp [takeMass,hx,(ht s x hx).1 he]
      · simp [takeMass,hx]
    have h₂ : (∑ x,if before i s x then takeMass μ T x else 0)=
        restrictedSum μ (before i s) := by
      rw [rest_take]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : before i s x
      · simp [takeMass,hx,(ht s x hx).1 he]
      · simp [takeMass,hx]
    exact h₁.trans ((hf s he).trans (congrArg (·*d) h₂.symm))
  · have heq (x : Word A n) (Q : Word A n → Prop) :
        (if before i s x then takeMass μ (fun a=>T a∧Q a) x else 0)=0 := by
      by_cases h : before i s x
      · have hn : ¬T x := fun h'=>he ((ht s x h).2 h')
        simp [takeMass,h,hn]
      · simp [h]
    have heq' (x : Word A n) : (if before i s x then takeMass μ T x else 0)=0 := by
      by_cases h : before i s x
      · have hn : ¬T x := fun h'=>he ((ht s x h).2 h')
        simp [takeMass,h,hn]
      · simp [h]
    change (∑ x,if before i s x then takeMass μ (fun a=>T a∧G a) x else 0)=
      (∑ x,if before i s x then takeMass μ T x else 0)*d
    simp only [heq,heq',Finset.sum_const_zero,zero_mul]

def tally {A : Type} {n : ℕ} (M : A → Bool) (s : Word A n) : ℕ :=
  (Finset.univ.filter (fun i=>M (s i)=true)).card

theorem tally_succ {A : Type} {n : ℕ} (M : A → Bool) (a : A) (s : Word A n) :
    tally M (Fin.cons a s)=tally M s+(M a).toNat := by
  let F (i : Fin (n+1)) : ℕ := if M (Fin.cons (α:=fun _=>A) a s i)=true then 1 else 0
  unfold tally
  rw [Finset.card_filter]
  change (∑ i,F i)=_
  rw [Fin.sum_univ_succ F,Finset.card_filter]
  cases h : M a <;> simp [F,h,Nat.add_comm]

def coin (d : ℚ) (b : Bool) : ℚ := if b then d else 1-d

def coinProb (d : ℚ) {n : ℕ} (s : Word Bool n) : ℚ := ∏ i,coin d (s i)

theorem coin_cons (d : ℚ) {n : ℕ} (b : Bool) (s : Word Bool n) :
    coinProb d (Fin.cons b s)=coin d b*coinProb d s := by
  let f (i : Fin (n+1)) := coin d (Fin.cons (α:=fun _=>Bool) b s i)
  change (∏ i,f i)=_
  rw [Fin.prod_univ_succ f]
  simp only [f,Fin.cons_zero,Fin.cons_succ,coinProb]

theorem tally_dist {A : Type} [Fintype A] {n : ℕ} (p : Kernel A n) (M : A → Bool) (d : ℚ)
    (hM : ∀ i x b,(Finset.univ.filter (fun a=>M a=b)).sum (p i x)=coin d b) (F : ℕ → ℚ) :
    (∑ s : Word A n,massAt p s*F (tally M s))=∑ s : Word Bool n,coinProb d s*F (tally id s) := by
  induction n generalizing F with
  | zero =>
    have H (β : Type) [Fintype β] (f : Word β 0 → ℚ) (w : ℚ) (h : ∀ x,f x=w) : ∑ x,f x=w := by
      have e : (Finset.univ : Finset (Word β 0))={Fin.elim0} := Finset.univ_unique
      rw [e,Finset.sum_singleton,h]
    trans F 0
    · apply H
      intro x
      simp [massAt,tally]
    · symm
      apply H
      intro x
      simp [coinProb,tally]
  | succ n ih =>
    rw [sum_trace_succ,sum_trace_succ]
    let g (b : Bool) : ℚ := ∑ s : Word Bool n,coinProb d s*F (tally id s+b.toNat)
    have e (a : A) : (∑ s : Word A n,massAt p (Fin.cons a s)*F (tally M (Fin.cons a s)))=first p a*g (M a) := by
      simp_rw [massAt_cons,tally_succ,mul_assoc,←Finset.mul_sum]
      rw [ih (rest p a) (fun i x b=>hM _ _ b) (fun t=>F (t+(M a).toNat))]
    have ee (b : Bool) : (∑ s : Word Bool n,coinProb d (Fin.cons b s)*F (tally id (Fin.cons b s)))=coin d b*g b := by
      simp_rw [coin_cons,tally_succ,id_eq,mul_assoc,←Finset.mul_sum]
      rfl
    simp only [e,ee]
    have hp (b : Bool) : push M (first p) b=coin d b := by
      unfold push first
      refine Eq.trans ?_ (hM 0 Fin.elim0 b)
      apply Finset.sum_congr
      · ext a; simp only [Finset.mem_filter]
      · intro a _; rfl
    simpa only [hp] using (push_sum M (first p) g).symm

def subsetBits {n : ℕ} (S : Finset (Fin n)) : Word Bool n := fun i=>decide (i ∈ S)
def trueSet {n : ℕ} (x : Word Bool n) := Finset.univ.filter (fun i=>x i=true)

def coinsEquiv (n : ℕ) : Finset (Fin n)≃Word Bool n :=
  ⟨subsetBits,trueSet,
    by intro S; ext i; simp [trueSet,subsetBits],
    by intro x; funext i; apply Bool.eq_iff_iff.mpr; simp [subsetBits,trueSet]⟩

theorem coin_val {n : ℕ} (d : ℚ) (S : Finset (Fin n)) :
    coinProb d (subsetBits S)=d^S.card*(1-d)^(n-S.card) := by
  have hsize : (Finset.univ \ S).card=n-S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  let p (i : Fin n) := coin d (subsetBits S i)
  have hp (i : Fin n) : p i=if i ∈ S then d else 1-d := by
    by_cases hi : i ∈ S <;> simp [p,coin,subsetBits,hi]
  have h : (Finset.univ.filter (fun i=>i ∈ S))=S := by ext i; simp
  have h' : (Finset.univ.filter (fun i=>i ∉ S))=Finset.univ\S := by ext i; simp
  change (∏ i,p i)=_
  rw [←Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i=>i ∈ S) p,h,h']
  have hL : (∏ i ∈ S,p i)=d^S.card := by
    rw [Finset.prod_congr rfl (fun i hi=>by rw [hp,if_pos hi]),Finset.prod_const]
  have hR : (∏ i ∈ Finset.univ\S,p i)=(1-d)^(n-S.card) := by
    rw [Finset.prod_congr rfl (fun i hi=>by rw [hp,if_neg (Finset.mem_sdiff.mp hi).2]),Finset.prod_const,hsize]
  rw [hL,hR]

theorem tally_bits {n : ℕ} (S : Finset (Fin n)) : tally id (subsetBits S)=S.card := by
  unfold tally
  congr 1
  ext i
  simp [subsetBits]

def binTail (n lim : ℕ) (d : ℚ) : ℚ :=
  ((Finset.range (n+1)).filter (fun k=>lim < k)).sum (fun k=>(n.choose k:ℚ)*d^k*(1-d)^(n-k))

theorem coin_tail (n lim : ℕ) (d : ℚ) :
    ((Finset.univ.filter (fun s : Word Bool n=>lim < tally id s)).sum (coinProb d))=binTail n lim d := by
  let F (k : ℕ) := if lim < k then d^k*(1-d)^(n-k) else 0
  have hL : ((Finset.univ.filter (fun s : Word Bool n=>lim < tally id s)).sum (coinProb d))=
      ∑ S : Finset (Fin n),F S.card := by
    rw [Finset.sum_filter]
    let g (s : Word Bool n) := if lim < tally id s then coinProb d s else 0
    change (∑ s,g s)=_
    rw [←Equiv.sum_comp (coinsEquiv n) g]
    apply Finset.sum_congr rfl
    intro S _
    simp only [g,coinsEquiv,Equiv.coe_fn_mk,tally_bits,F,coin_val]
  have cover : (Finset.univ : Finset (Finset (Fin n)))=
      (Finset.range (n+1)).biUnion ((Finset.univ : Finset (Fin n)).powersetCard) := by
    ext S
    constructor
    · intro _
      exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
    · exact fun _=>Finset.mem_univ _
  have hd : ((Finset.range (n+1)):Set ℕ).PairwiseDisjoint ((Finset.univ : Finset (Fin n)).powersetCard) := by
    intro i hi j hj h
    change Disjoint ((Finset.univ : Finset (Fin n)).powersetCard i) (Finset.univ.powersetCard j)
    rw [Finset.disjoint_left]
    intro S hI hJ
    exact h (((Finset.mem_powersetCard.mp hI).2).symm.trans (Finset.mem_powersetCard.mp hJ).2)
  rw [hL,cover,Finset.sum_biUnion hd,binTail,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have h : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,F S.card)=
      (n.choose k:ℚ)*F k := by
    rw [Finset.sum_congr rfl (fun S hS=>congrArg F (Finset.mem_powersetCard.mp hS).2),Finset.sum_const,
      nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rw [h]
  by_cases hk : lim < k <;> simp [F,hk,mul_assoc]

section KernelCoupling

variable {X : Type} [Fintype X]

def slack (p q : X → ℚ) (x : X) := min (p x) (q x)
def common (p q : X → ℚ) := ∑ x,slack p q x

def couple (p q : X → ℚ) (d : ℚ) (b : Bool) (x y : X) : ℚ :=
  if b then
    (if x=y then slack p q x-(1-d)*slack p q x/common p q else 0) +
      (p x-slack p q x)*(q y-slack p q y)/(1-common p q)
  else if x=y then (1-d)*slack p q x/common p q else 0

theorem law_couple [DecidableEq X] (p q : X → ℚ) (d : ℚ) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : ∀ x,0 ≤ p x) (hq : ∀ x,0 ≤ q x) (hp₁ : ∑ x,p x=1) (hq₁ : ∑ x,q x=1)
    (hgap : (∑ x,|p x-q x|) ≤ 2*d) :
    (∀ b x y,0 ≤ couple p q d b x y) ∧
    (∀ x y,x≠y → couple p q d false x y=0) ∧
    (∀ x,∑ b : Bool,∑ y,couple p q d b x y=p x) ∧
    (∀ y,∑ b : Bool,∑ x,couple p q d b x y=q y) ∧
    ∀ b, ∑ x,∑ y,couple p q d b x y=coin d b := by
  let m := slack p q
  let s := common p q
  let a (x : X) := p x-m x
  let b (y : X) := q y-m y
  let t (x : X) := (1-d)*m x/s
  have hm (x : X) : 0 ≤ m x ∧ m x ≤ p x ∧ m x ≤ q x := by
    exact ⟨le_min (hp x) (hq x),min_le_left _ _,min_le_right _ _⟩
  have hsum : (∑ x,m x)=s := rfl
  have ha : (∑ x,a x)=1-s := by unfold a; rw [Finset.sum_sub_distrib,hp₁,hsum]
  have hb : (∑ x,b x)=1-s := by unfold b; rw [Finset.sum_sub_distrib,hq₁,hsum]
  have hs₀ : 0 ≤ s := Finset.sum_nonneg (fun x _=>(hm x).1)
  have hs₁ : s ≤ 1 := by
    rw [←hp₁]
    exact Finset.sum_le_sum (fun x _=>(hm x).2.1)
  have hs₂ : 1-d ≤ s := by
    have h := overlap p q hp₁ hq₁
    change _=1-s at h
    linarith
  have hT (x : X) : 0 ≤ t x ∧ t x ≤ m x := by
    refine ⟨div_nonneg (mul_nonneg (by linarith) (hm x).1) hs₀,?_⟩
    by_cases he : s=0
    · simp [t,he,(hm x).1]
    · exact (div_le_iff₀ (lt_of_le_of_ne hs₀ (Ne.symm he))).2 (by
        simpa only [mul_comm (m x)] using mul_le_mul_of_nonneg_right hs₂ (hm x).1)
  have hTsum : ∑ x,t x=1-d := by
    unfold t
    rw [←Finset.sum_div,←Finset.mul_sum,hsum]
    by_cases he : s=0
    · have H : d=1 := by linarith
      simp [H,he]
    · exact mul_div_cancel_right₀ _ he
  have hA (x : X) : 0 ≤ a x := sub_nonneg.mpr (hm x).2.1
  have hB (y : X) : 0 ≤ b y := sub_nonneg.mpr (hm y).2.2
  have asd (x : X) : (∑ y,a x*b y/(1-s))=a x := by
    rw [←Finset.sum_div,←Finset.mul_sum,hb]
    by_cases H : 1-s=0
    · have hZ : a x=0 := by
        have he := Finset.single_le_sum (fun y _=>hA y) (Finset.mem_univ x)
        rw [ha,H] at he
        exact le_antisymm he (hA x)
      simp [H,hZ]
    · exact mul_div_cancel_right₀ _ H
  have bsd (y : X) : (∑ x,a x*b y/(1-s))=b y := by
    rw [←Finset.sum_div,←Finset.sum_mul,ha]
    by_cases H : 1-s=0
    · have hZ : b y=0 := by
        have he := Finset.single_le_sum (fun x _=>hB x) (Finset.mem_univ y)
        rw [hb,H] at he
        exact le_antisymm he (hB y)
      simp [H,hZ]
    · rw [mul_comm,mul_div_cancel_right₀ _ H]
  have pos (x y : X) : 0 ≤ a x*b y/(1-s) := div_nonneg (mul_nonneg (hA x) (hB y)) (by linarith)
  have hF (x y : X) : couple p q d false x y=if x=y then t x else 0 := by
    by_cases h : x=y <;> simp [couple,t,s,m,h]
  have hT' (x y : X) : couple p q d true x y=(if x=y then m x-t x else 0)+a x*b y/(1-s) := by
    by_cases h : x=y <;> simp [couple,t,s,m,a,b,h]
  have hxF (x : X) : ∑ y,couple p q d false x y=t x := by
    simp only [hF,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hxT (x : X) : ∑ y,couple p q d true x y=m x-t x+a x := by
    simp only [hT',Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,asd]
  refine ⟨?_,fun x y h=>by rw [hF,if_neg h],?_,?_,?_⟩
  · intro B x y
    cases B
    · rw [hF]; split <;> simp [(hT x).1]
    · rw [hT']
      apply add_nonneg _ (pos x y)
      split <;> simp [sub_nonneg.mpr (hT x).2]
  · intro x
    rw [Fintype.sum_bool,hxF,hxT]
    unfold a
    ring
  · intro y
    rw [Fintype.sum_bool]
    simp only [hF,hT',Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,bsd]
    unfold b
    ring
  · intro B
    cases B
    · simp only [hxF,hTsum,coin,Bool.false_eq_true,ite_false]
    · simp only [hxT,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum,hTsum,ha,coin,if_true]
      ring

end KernelCoupling

section Editor
variable {X Q : Type} [Fintype X]

abbrev Tape (X : Type) := Bool×X×X
abbrev History (X : Type) := X×Option X

def reports {n : ℕ} (x : Word (History X) n) : Word (Option X) n := fun i=>(x i).2

def causal {n : ℕ} (f : Fin n → Word (Option X) n → Q) :=
  ∀ i s t,before i s t → f i s=f i t

def Experiment (p q : Q → X → ℚ) (d : ℚ) : Prop :=
  ∀ u, (∀ x,0 ≤ p u x ∧ 0 ≤ q u x) ∧ (∑ x,p u x)=1 ∧
    (∑ x,q u x)=1 ∧ (∑ x,|p u x-q u x|) ≤ 2*d

def pairedReport (z h : ℕ) {n : ℕ} (b : Bool) (s : Word (Tape X) n) (i : Fin n) : History X :=
  let x := (s i).2.1
  let y := (s i).2.2
  let actual := if b then y else x
  let j := tally Prod.fst (initial i s)
  let report := if (s i).1 then
    if j < z then none
    else if j < z+h then some x
    else if j < z+2*h then some y
    else some actual
    else some actual
  (actual,report)

theorem report_prior {n : ℕ} (z h : ℕ) (b : Bool) {j : Fin n} {s t : Word (Tape X) n}
    (he : before j s t) (k : Fin n) (hk : k < j) :
    pairedReport z h b s k=pairedReport z h b t k := by
  have hb : initial k s=initial k t := (prefix_eq _ _ _).2 (fun l hl=>he l (hl.trans hk))
  unfold pairedReport
  rw [he k hk,hb]

def legalEdit {n : ℕ} (z h : ℕ) (s : Word (History X) n) :=
  (Finset.univ.filter (fun i=>reports s i=none)).card ≤ z ∧
  (Finset.univ.filter (fun i=>(reports s i).isSome ∧ reports s i≠some (s i).1)).card ≤ h

def countAt {n : ℕ} (s : Word (Tape X) n) (i : Fin n) := tally Prod.fst (initial i s)

theorem count_lt {n : ℕ} (s : Word (Tape X) n) (i j : Fin n) (hi : i < j) (h : (s i).1=true) :
    countAt s i < countAt s j := by
  have e (i : Fin n) : countAt s i=(Finset.univ.filter (fun k : Fin n=>k < i ∧ (s k).1=true)).card := by
    unfold countAt tally
    let f : Fin i.val↪Fin n := ⟨fun j=>j.castLE i.isLt.le,Fin.castLE_injective _⟩
    have hm : (Finset.univ.filter (fun k : Fin i.val=>(initial i s k).1=true)).map f=
        Finset.univ.filter (fun k : Fin n=>k < i ∧ (s k).1=true) := by
      ext j
      constructor
      · intro h
        obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.isLt,(Finset.mem_filter.mp hk).2⟩
      · intro h
        obtain ⟨_,hJ,hS⟩ := Finset.mem_filter.mp h
        exact Finset.mem_map.mpr ⟨⟨j.val,hJ⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩,Fin.ext rfl⟩
    exact (Finset.card_map f).symm.trans (congrArg Finset.card hm)
  rw [e,e]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro k hk
    obtain ⟨_,hk,hk'⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans hi,hk'⟩
  · intro he
    have hm : i ∈ Finset.univ.filter (fun k : Fin n=>k < j ∧ (s k).1=true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,h⟩
    exact (lt_irrefl i) (Finset.mem_filter.mp (he.symm ▸ hm)).2.1

theorem count_below {n : ℕ} (s : Word (Tape X) n) (i : Fin n) (hi : (s i).1=true) :
    countAt s i < tally Prod.fst s := by
  unfold countAt tally
  have h := Finset.card_le_card_of_injOn
    (s:=Finset.univ.filter (fun k : Fin i.val=>(initial i s k).1=true))
    (t:=(Finset.univ.filter (fun k : Fin n=>(s k).1=true)).erase i)
    (fun k : Fin i.val=>k.castLE i.isLt.le)
    (fun k hk=>Finset.mem_erase.mpr ⟨fun e=>k.isLt.ne (congrArg Fin.val e),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩⟩)
    (Fin.castLE_injective _).injOn
  have hmem : i ∈ Finset.univ.filter (fun k : Fin n=>(s k).1=true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [Finset.card_erase_of_mem hmem] at h
  by_contra! h'
  have hPos := Finset.card_pos.mpr ⟨i,hmem⟩
  omega

theorem limited_positions {n : ℕ} (s : Word (Tape X) n) (a k : ℕ) (S : Finset (Fin n))
    (hs : ∀ i ∈ S,(s i).1=true ∧ a ≤ countAt s i ∧ countAt s i < a+k) : S.card ≤ k := by
  by_cases hK : 0 < k
  · let g (i : Fin n) : Fin k := if hi : i ∈ S then ⟨countAt s i-a,by have := (hs i hi).2; omega⟩ else ⟨0,hK⟩
    apply (Finset.card_le_card_of_injOn (t:=Finset.univ) g (fun _ _=>Finset.mem_univ _) ?_).trans_eq
      (by simp)
    intro i hi j hj he
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have e : countAt s i-a=countAt s j-a := by
      have eq := congrArg Fin.val he
      simpa [g,hi',hj'] using eq
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab|hab
    · have := count_lt s i j hab (hs i hi').1
      have := (hs i hi').2.1
      have := (hs j hj').2.1
      omega
    · have := count_lt s j i hab (hs j hj').1
      have := (hs i hi').2.1
      have := (hs j hj').2.1
      omega
  · have he : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := (hs i hi).2
      omega
    simp [he]

theorem paired_legal {n : ℕ} (z h : ℕ) (b : Bool) (s : Word (Tape X) n) :
    legalEdit (X:=X) z h (pairedReport z h b s) := by
  unfold legalEdit
  constructor
  · apply limited_positions s 0 z
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    change (pairedReport z h b s i).2=none at he
    by_cases c : (s i).1=true
    · by_cases hz : countAt s i < z
      · exact ⟨c,Nat.zero_le _,by simpa using hz⟩
      · have hz' : ¬tally Prod.fst (initial i s) < z := hz
        simp only [pairedReport,c,ite_true,if_neg hz'] at he
        split at he
        · contradiction
        · split at he <;> contradiction
    · unfold pairedReport at he
      simp [c] at he
  · cases b
    · apply limited_positions s (z+h) h
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      change ((pairedReport z h false s i).2).isSome ∧
        (pairedReport z h false s i).2≠some (pairedReport z h false s i).1 at he
      unfold pairedReport at he
      by_cases hB : (s i).1=true
      · by_cases hz : countAt s i < z
        · simp [hB,show tally Prod.fst (initial i s) < z from hz] at he
        · by_cases hM : countAt s i < z+h
          · simp [hB,show ¬tally Prod.fst (initial i s) < z from hz,
              show tally Prod.fst (initial i s) < z+h from hM] at he
          · by_cases hT : countAt s i < z+2*h
            · exact ⟨hB,by omega,by omega⟩
            · simp [hB,show ¬tally Prod.fst (initial i s) < z from hz,
                show ¬tally Prod.fst (initial i s) < z+h from hM,
                show ¬tally Prod.fst (initial i s) < z+2*h from hT] at he
      · simp [hB] at he
    · apply limited_positions s z h
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      change ((pairedReport z h true s i).2).isSome ∧
        (pairedReport z h true s i).2≠some (pairedReport z h true s i).1 at he
      unfold pairedReport at he
      by_cases hB : (s i).1=true
      · by_cases hz : countAt s i < z
        · simp [hB,show tally Prod.fst (initial i s) < z from hz] at he
        · by_cases hM : countAt s i < z+h
          · exact ⟨hB,by omega,hM⟩
          · simp only [hB,if_true,show ¬tally Prod.fst (initial i s) < z from hz,if_neg,
              show ¬tally Prod.fst (initial i s) < z+h from hM] at he
            split at he <;> simp_all
      · simp [hB] at he

theorem paired_eq {n : ℕ} (z h : ℕ) (s : Word (Tape X) n) (i : Fin n)
    (hL : (s i).1=false → (s i).2.1=(s i).2.2)
    (hS : (s i).1=true → countAt s i < z+2*h) :
    reports (pairedReport z h false s) i=reports (pairedReport z h true s) i := by
  unfold reports pairedReport
  cases he : (s i).1
  · simp [he,hL he]
  · have hT : tally Prod.fst (initial i s) < z+2*h := hS he
    simp only [he,if_true,if_pos hT]

def observations {n : ℕ} (z h : ℕ) (b : Bool) (s : Word (Tape X) n) := reports (pairedReport z h b s)

def joint (p q : Q → X → ℚ) (d : ℚ) (r₀ r₁ : Q) (a : Tape X) : ℚ :=
  if r₀=r₁ then couple (p r₀) (q r₁) d a.1 a.2.1 a.2.2
  else coin d a.1 * p r₀ a.2.1 * q r₁ a.2.2

def axis (b : Bool) (a : Tape X) : X := if b then a.2.2 else a.2.1

theorem joint_law [DecidableEq X] (p q : Q → X → ℚ) (d : ℚ) (h : Experiment p q d)
    (hd : 0 ≤ d) (hD : d ≤ 1) (r₀ r₁ : Q) :
    (∀ a,0 ≤ joint p q d r₀ r₁ a) ∧
    (∀ b,(Finset.univ.filter (fun a : Tape X=>a.1=b)).sum (joint p q d r₀ r₁)=coin d b) ∧
    (∀ b x,(Finset.univ.filter (fun a : Tape X=>axis b a=x)).sum (joint p q d r₀ r₁)=
      if b then q r₁ x else p r₀ x) ∧
    ∀ a,r₀=r₁ → a.1=false → a.2.1≠a.2.2 → joint p q d r₀ r₁ a=0 := by
  have hC (b : Bool) : 0 ≤ coin d b := by cases b <;> simp [coin,hd,sub_nonneg.mpr hD]
  have hCoin : (∑ b,coin d b)=1 := by simp [Fintype.sum_bool,coin]
  have first (F : Tape X → ℚ) (b : Bool) :
      (Finset.univ.filter (fun a : Tape X=>a.1=b)).sum F=∑ x : X,∑ y : X,F (b,x,y) := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have second (F : Tape X → ℚ) (x : X) :
      (Finset.univ.filter (fun a : Tape X=>axis false a=x)).sum F=
        ∑ b : Bool,∑ y : X,F (b,x,y) := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,axis,Bool.false_eq_true,if_false]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have third (F : Tape X → ℚ) (y : X) :
      (Finset.univ.filter (fun a : Tape X=>axis true a=y)).sum F=
        ∑ b : Bool,∑ x : X,F (b,x,y) := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,axis,if_true,Finset.sum_ite_eq',Finset.mem_univ]
  by_cases he : r₀=r₁
  · subst r₁
    have k := law_couple (p r₀) (q r₀) d hd hD (fun x=>(h r₀).1 x |>.1) (fun x=>(h r₀).1 x |>.2)
      (h r₀).2.1 (h r₀).2.2.1 (h r₀).2.2.2
    refine ⟨fun a=>?_,fun b=>?_,fun b x=>?_,fun a _ h' hd=>?_⟩
    · simpa [joint] using k.1 a.1 a.2.1 a.2.2
    · rw [first]
      simpa only [joint,if_pos rfl,ite_true] using k.2.2.2.2 b
    · cases b
      · rw [second]
        simpa only [joint,if_pos rfl,ite_true,Bool.false_eq_true,ite_false] using k.2.2.1 x
      · rw [third]
        simpa only [joint,if_pos rfl,if_true] using k.2.2.2.1 x
    · simpa only [joint,if_pos rfl,ite_true,h'] using k.2.1 a.2.1 a.2.2 hd
  · have norm₀ := (h r₀).2.1
    have norm₁ := (h r₁).2.2.1
    refine ⟨fun a=>?_,fun b=>?_,fun b x=>?_,fun _ hr=> (he hr).elim⟩
    · rw [joint,if_neg he]
      exact mul_nonneg (mul_nonneg (hC _) ((h r₀).1 _).1) ((h r₁).1 _).2
    · rw [first]
      simp only [joint,if_neg he,←Finset.mul_sum,norm₀,norm₁,mul_one]
    · cases b
      · rw [second]
        simp only [joint,if_neg he,←Finset.mul_sum,←Finset.sum_mul,norm₁,hCoin,one_mul,mul_one,Bool.false_eq_true,if_false]
      · rw [third]
        simp only [joint,if_neg he,←Finset.mul_sum,←Finset.sum_mul,norm₀,hCoin,one_mul,mul_one,if_true]

def fill [Nonempty X] {n : ℕ} (i : Fin n) (v : Word (Tape X) i.val) : Word (Tape X) n :=
  fun j=>if hj : j < i then v ⟨j.val,hj⟩ else (false,Classical.choice inferInstance,Classical.choice inferInstance)

theorem fill_agree [Nonempty X] {n : ℕ} (i : Fin n) (s : Word (Tape X) n) : before i (fill i (initial i s)) s := by
  intro j hj
  simp only [fill,dif_pos hj]
  rfl

def queried [Nonempty X] {n : ℕ} (p q : Q → X → ℚ) (d : ℚ) (f : Fin n → Word (Option X) n → Q) (z h : ℕ) :
    Kernel (Tape X) n :=
  fun i v a =>
    let raw := fill i v
    joint p q d (f i (observations z h false raw)) (f i (observations z h true raw)) a

theorem queried_eq [Nonempty X] {n : ℕ} (p q : Q → X → ℚ) (d : ℚ) (f : Fin n → Word (Option X) n → Q)
    (hf : causal f) (z h : ℕ) (i : Fin n) (s : Word (Tape X) n) (a : Tape X) :
    queried p q d f z h i (initial i s) a=
    joint p q d (f i (observations z h false s)) (f i (observations z h true s)) a := by
  let raw := fill i (initial i s)
  have hRaw : before i raw s := fill_agree i s
  have hQ (b : Bool) := hf i (observations z h b raw) (observations z h b s)
    (fun j hj=>congrArg Prod.snd (report_prior z h b hRaw j hj))
  unfold queried
  change joint p q d (f i (observations z h false raw)) (f i (observations z h true raw)) a=_
  rw [hQ false,hQ true]

theorem early_share [Nonempty X] [DecidableEq X] {n : ℕ} (p q : Q → X → ℚ) (d : ℚ)
    (h : Experiment p q d) (h₀ : 0 ≤ d) (h₁ : d ≤ 1) (f : Fin n → Word (Option X) n → Q) (hf : causal f)
    (z h' : ℕ) (s : Word (Tape X) n) (hm : massAt (queried p q d f z h') s≠0)
    (hs : tally Prod.fst s ≤ z+2*h') :
    observations z h' false s=observations z h' true s := by
  funext i
  generalize hk : i.val=j
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    have hq : f i (observations z h' false s)=f i (observations z h' true s) :=
      hf i _ _ (by
        intro k hk'
        have hK : k.val < i.val := hk'
        exact ih k.val (hk ▸ hK) k rfl)
    apply paired_eq
    · intro he
      by_contra hn
      apply hm
      unfold massAt
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [queried_eq p q d f hf]
      exact (joint_law p q d h h₀ h₁ _ _).2.2.2 _ hq he hn
    · exact fun hc=>(count_below s i hc).trans_le hs

end Editor

section Experiments

variable {X Q : Type} [Fintype X]

def validLaw {n : ℕ} (z h : ℕ) (p : Q → X → ℚ) (f : Fin n → Word (Option X) n → Q)
    (μ : Word (History X) n → ℚ) : Prop :=
  (∀ s,0 ≤ μ s) ∧ (∑ s,μ s)=1 ∧ (∀ s,μ s≠0 → legalEdit z h s) ∧
    ∀ i s x, restrictedSum μ (fun t=>before i s t ∧ (t i).1=x)=
      restrictedSum μ (before i s)*p (f i (reports s)) x

def viewLaw {n : ℕ} (μ : Word (History X) n → ℚ) (t : Word (Option X) n) := push reports μ t

def lawGap {n : ℕ} (μ ν : Word (History X) n → ℚ) :=
  ∑ t,|viewLaw μ t-viewLaw ν t|

theorem edited_valid [Nonempty X] [DecidableEq X] {n : ℕ} (p q : Q → X → ℚ) (d : ℚ)
    (hExp : Experiment p q d) (hd : 0 ≤ d) (hD : d ≤ 1)
    (f : Fin n → Word (Option X) n → Q) (hf : causal f) (z h : ℕ) :
    let K := queried p q d f z h
    let μ (b : Bool) := push (pairedReport z h b) (massAt K)
    (∀ b,validLaw z h (if b then q else p) f (μ b)) ∧
      lawGap (μ false) (μ true) ≤ 2*binTail n (z+2*h) d := by
  intro K μ
  have hMarg (i : Fin n) (s : Word (Tape X) i.val) :=
    joint_law p q d hExp hd hD (f i (observations z h false (fill i s)))
      (f i (observations z h true (fill i s)))
  have hCoin (i : Fin n) (s : Word (Tape X) i.val) (b : Bool) :
      (Finset.univ.filter (fun a : Tape X=>a.1=b)).sum (K i s)=coin d b := (hMarg i s).2.1 b
  have norm : normalized K := by
    intro i s
    have h := push_sum (fun a : Tape X=>a.1) (K i s) (fun _ : Bool=>(1:ℚ))
    simp only [push,one_mul,mul_one,hCoin] at h
    exact h.symm.trans (by simp [Fintype.sum_bool,coin])
  have hp (s : Word (Tape X) n) : 0 ≤ massAt K s :=
    Finset.prod_nonneg (fun i _=>(hMarg i (initial i s)).1 (s i))
  have hSum : (∑ s,massAt K s)=1 := path_sum _ norm
  constructor
  · intro b
    refine ⟨fun s=>Finset.sum_nonneg (fun t _=>hp t),?_,fun s _=>?_ ,?_⟩
    · calc
        _ = ∑ s,massAt K s := by
          simpa only [μ,mul_one] using push_sum (pairedReport z h b) (massAt K) (fun _=>(1:ℚ))
        _ = 1 := hSum
    · have h (s : Word (History X) n) (hn : ¬legalEdit z h s) : μ b s=0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have he : pairedReport z h b t=s := by
          simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using ht
        exact (hn (he ▸ paired_legal z h b t)).elim
      by_contra hn
      exact ‹μ b s≠0› (h s hn)
    · intro i s x
      let T (v : Word (Tape X) n) := before i s (pairedReport z h b v)
      let G (v : Word (Tape X) n) := axis b (v i)=x
      rw [rest_push,rest_push]
      change restrictedSum (massAt K) (fun v=>T v∧G v)=
        restrictedSum (massAt K) T*((if b then q else p) (f i (reports s)) x)
      apply outer_factor
      · intro v w hv
        constructor
        · intro hT j hj
          exact (hT j hj).trans (report_prior z h b hv j hj)
        · intro hT j hj
          exact (hT j hj).trans (report_prior z h b hv j hj).symm
      · intro v hV
        rw [after_indicator K norm i v (axis b) x]
        congr 1
        have hQ (b : Bool) : f i (observations z h b (fill i (initial i v)))=f i (observations z h b v) :=
          hf i _ _ (fun j hj=>congrArg Prod.snd (report_prior z h b (fill_agree i v) j hj))
        have e' : restrictedSum (K i (initial i v)) (fun a=>axis b a=x)=
            if b then q (f i (observations z h true (fill i (initial i v)))) x else
              p (f i (observations z h false (fill i (initial i v)))) x := by
          unfold restrictedSum
          refine Eq.trans ?_ ((hMarg i (initial i v)).2.2.1 b x)
          apply Finset.sum_congr
          · ext a
            simp only [Finset.mem_filter]
          · intro a _
            rfl
        rw [hQ false,hQ true] at e'
        have e : f i (observations z h b v)=f i (reports s) :=
          (hf i _ _ (fun j hj=>congrArg Prod.snd (hV j hj))).symm
        cases b <;> simpa [e] using e'
  · let R (b : Bool) : Word (Tape X) n → Word (Option X) n := observations z h b
    have visible (b : Bool) (t : Word (Option X) n) :
        viewLaw (μ b) t=∑ s,if R b s=t then massAt K s else 0 := by
      unfold viewLaw push
      change restrictedSum (μ b) (fun s=>reports s=t)=_
      rw [rest_push,rest_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases he : R b s=t
      · have he' : reports (pairedReport z h b s)=t := he
        simp only [Function.comp_apply,if_pos he,if_pos he']
      · have he' : reports (pairedReport z h b s)≠t := he
        simp only [Function.comp_apply,if_neg he,if_neg he']
    have each (t : Word (Option X) n) :
        |viewLaw (μ false) t-viewLaw (μ true) t| ≤ 
          ∑ s,if R false s=R true s then 0 else
            (if R false s=t then massAt K s else 0)+(if R true s=t then massAt K s else 0) := by
      rw [visible false,visible true,←Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _=>?_))
      by_cases hh : R false s=R true s
      · simp [hh]
      · rw [if_neg hh]
        have hR (b : Bool) : 0 ≤ (if R b s=t then massAt K s else 0) := by
          split <;> simp [hp s]
        exact abs_le.mpr ⟨by linarith [hR false],by linarith [hR true]⟩
    have align (s : Word (Tape X) n) :
        (∑ t : Word (Option X) n,if R false s=R true s then 0 else
            (if R false s=t then massAt K s else 0)+(if R true s=t then massAt K s else 0)) ≤ 
          if z+2*h < tally Prod.fst s then 2*massAt K s else 0 := by
      by_cases hR : R false s=R true s
      · by_cases he : z+2*h < tally Prod.fst s <;> simp [hR,he,hp s]
      · have eq : (∑ t : Word (Option X) n,if R false s=R true s then 0 else
            (if R false s=t then massAt K s else 0)+(if R true s=t then massAt K s else 0))=2*massAt K s := by
          simp only [hR,if_false,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,two_mul]
        rw [eq]
        by_cases he : z+2*h < tally Prod.fst s
        · simp [he]
        · have hZ : massAt K s=0 := by
            by_contra hn
            exact hR (early_share p q d hExp hd hD f hf z h s hn (Nat.le_of_not_gt he))
          simp [he,hZ]
    have hD' := tally_dist K Prod.fst d hCoin (fun k=>if z+2*h < k then 1 else 0)
    have conv (A : Type) [Fintype A] (s : Word A n → ℚ) (m : A → Bool) :
        (∑ t,s t*(if z+2*h < tally m t then 1 else 0))=
          restrictedSum s (fun t=>z+2*h < tally m t) := by
      rw [rest_sum]
      apply Finset.sum_congr rfl
      intro t _
      split <;> simp
    rw [conv,conv] at hD'
    have he : restrictedSum (coinProb d) (fun s : Word Bool n=>z+2*h < tally id s)=binTail n (z+2*h) d := by
      refine Eq.trans ?_ (coin_tail n (z+2*h) d)
      unfold restrictedSum
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter]
      · intro s _
        rfl
    calc
      _ ≤ ∑ t,∑ s,if R false s=R true s then 0 else
            (if R false s=t then massAt K s else 0)+(if R true s=t then massAt K s else 0) :=
        Finset.sum_le_sum (fun t _=>each t)
      _ = _ := Finset.sum_comm
      _ ≤ ∑ s,if z+2*h < tally Prod.fst s then 2*massAt K s else 0 :=
        Finset.sum_le_sum (fun s _=>align s)
      _ = 2*restrictedSum (massAt K) (fun s=>z+2*h < tally Prod.fst s) := by
        rw [rest_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        split <;> simp
      _ = 2*binTail n (z+2*h) d := congrArg (fun t : ℚ => 2*t) (hD'.trans he)

end Experiments

section Experiments
variable {X Q : Type} [Fintype X]
theorem flag_history [Nonempty X] {n : ℕ} {z h : ℕ} (p : Q → X → ℚ)
    (f : Fin n → Word (Option X) n → Q) (μ : Word (History X) n → ℚ) (hv : validLaw z h p f μ)
    (a : X) (d : ℚ) (ha : ∀ u,p u a=d)
    (i : Fin n) (s : Word (History X) n) (b : Bool) :
    restrictedSum μ (fun t=>before i s t ∧ decide ((t i).1=a)=b)=
      restrictedSum μ (before i s)*coin d b := by
  cases b
  · have he := hv.2.2.2 i s a
    rw [ha] at he
    have hE : restrictedSum μ (fun t=>before i s t∧(t i).1=a)+
        restrictedSum μ (fun t=>before i s t∧(t i).1≠a)=restrictedSum μ (before i s) := by
      rw [rest_sum,rest_sum,rest_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h' : before i s t <;> by_cases hx : (t i).1=a <;> simp [h',hx]
    rw [rest_congr μ _ (fun t=>before i s t ∧ (t i).1≠a) (fun t=>and_congr_right (fun _=>decide_eq_false_iff_not))]
    simp only [coin,Bool.false_eq_true,if_false]
    nlinarith
  · rw [rest_congr μ _ (fun t=>before i s t∧(t i).1=a) (fun t=>and_congr_right (fun _=>by simp))]
    rw [hv.2.2.2 i s a,ha]
    rfl

theorem bool_product_law {A : Type} [Fintype A] [Nonempty A] {n : ℕ}
    (μ : Word A n → ℚ) (hn : ∑ t,μ t=1) (L : A → Bool) (d : ℚ)
    (h : ∀ i s b,restrictedSum μ (fun t=>before i s t∧L (t i)=b)=restrictedSum μ (before i s)*coin d b)
    (u : Word Bool n) :
    restrictedSum μ (fun t=>∀ j,L (t j)=u j)=coinProb d u := by
  let E (m : ℕ) (t : Word A n) : Prop := ∀ j,j.val < m → L (t j)=u j
  have hh : ∀ m ≤ n,restrictedSum μ (E m)=∏ j ∈ Finset.range m,
      if h : j < n then coin d (u ⟨j,h⟩) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.range_zero,Finset.prod_empty]
      rw [rest_sum]
      simpa [E] using hn
    | succ m ih =>
      intro hm
      let j : Fin n := ⟨m,by omega⟩
      have hE (t : Word A n) : E (m+1) t ↔ E m t ∧ L (t j)=u j := by
        constructor
        · intro H
          exact ⟨fun k hk=>H k (by omega),H j (by change m < m+1; omega)⟩
        · rintro ⟨hL,hT⟩ k hk
          by_cases he : k.val < m
          · exact hL k he
          · have hEq : k=j := Fin.ext (show k.val=m by omega)
            simpa only [hEq] using hT
      rw [rest_congr μ _ _ hE]
      have hF : restrictedSum μ (fun t=>E m t∧L (t j)=u j)=restrictedSum μ (E m)*coin d (u j) := by
        apply outer_factor μ j
        · intro a b he
          unfold E
          apply forall_congr'
          intro i
          by_cases hi : i.val < m
          · simp [hi,he i hi]
          · simp [hi]
        · intro s _
          exact h j s (u j)
      rw [hF,ih (by omega),Finset.prod_range_succ]
      rw [dif_pos (show m < n by omega)]
  have hE (t : Word A n) : (∀ j,L (t j)=u j) ↔ E n t := ⟨fun hh j _=>hh j,fun hh j=>hh j j.isLt⟩
  rw [rest_congr μ _ _ hE,hh n le_rfl,coinProb]
  let F (j : ℕ) := if h : j < n then coin d (u ⟨j,h⟩) else 0
  have hF (j : Fin n) : F j.val=coin d (u j) := dif_pos j.isLt
  simpa only [hF] using (Fin.prod_univ_eq_prod_range F n).symm

theorem flag_tail [Nonempty X] {n : ℕ} {z h : ℕ} (p : Q → X → ℚ)
    (f : Fin n → Word (Option X) n → Q) (μ : Word (History X) n → ℚ) (hv : validLaw z h p f μ)
    (a : X) (d : ℚ) (ha : ∀ u,p u a=d) (lim : ℕ) :
    restrictedSum μ (fun t=>lim < tally (fun b=>decide (b.1=a)) t)=binTail n lim d := by
  let L (t : Word (History X) n) (i : Fin n) := decide ((t i).1=a)
  have eq (u : Word Bool n) : push L μ u=coinProb d u := by
    have he (t : Word (History X) n) : L t=u ↔ ∀ j,L t j=u j := ⟨fun h=>congrFun h,funext⟩
    have hh := bool_product_law μ hv.2.1 (fun b : History X=>decide (b.1=a)) d
      (flag_history p f μ hv a d ha) u
    exact (rest_congr μ _ _ he).trans hh
  have h := rest_push L μ (fun s=>lim < tally id s)
  rw [show push L μ=coinProb d from funext eq] at h
  refine h.symm.trans (Eq.trans ?_ (coin_tail n lim d))
  unfold restrictedSum
  apply Finset.sum_congr
  · ext s
    simp only [Finset.mem_filter]
  · intro s _
    rfl

theorem no_raw [Nonempty X] {n : ℕ} {z h : ℕ} (p : Q → X → ℚ) (f : Fin n → Word (Option X) n → Q)
    (μ : Word (History X) n → ℚ) (hv : validLaw z h p f μ)
    (a : X) (ha : ∀ u,p u a=0) (s : Word (History X) n) (hs : μ s≠0) (i : Fin n) : (s i).1≠a := by
  intro hx
  have h := hv.2.2.2 i s a
  rw [ha,mul_zero] at h
  let P (t : Word (History X) n) := before i s t∧(t i).1=a
  let S := @Finset.filter _ P (fun t=>Classical.propDecidable (P t)) Finset.univ
  have he : s ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun _ _=>rfl,hx⟩
  have hz : S.sum μ=0 := h
  have hlu : μ s ≤ S.sum μ := Finset.single_le_sum (fun t _=>hv.1 t) he
  exact hs (le_antisymm (hlu.trans_eq hz) (hv.1 s))

def rawCount {n : ℕ} (a : X) (s : Word (History X) n) := tally (fun v=>decide (v.1=a)) s
def repCount {n : ℕ} (a : X) (s : Word (Option X) n) := tally (fun v=>decide (v=some a)) s

theorem raw_loss {n : ℕ} (a : X) (z h : ℕ) (x : Word (History X) n) (hx : legalEdit z h x) :
    rawCount a x ≤ repCount a (reports x)+z+h := by
  let T := Finset.univ.filter (fun i=>reports x i=some a)
  let Z := Finset.univ.filter (fun i=>reports x i=none)
  let H := Finset.univ.filter (fun i=>(reports x i).isSome ∧ reports x i≠some (x i).1)
  let S := Finset.univ.filter (fun i=>(x i).1=a)
  have e : rawCount a x=S.card := by
    unfold rawCount tally S
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
  have e' : repCount a (reports x)=T.card := by
    unfold repCount tally T
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
  have hSub : S ⊆ T∪Z∪H := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    by_cases hR : reports x i=some a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩))
    · cases h' : reports x i with
      | none => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))
      | some y => exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by rw [h']; rfl,fun h=>hR (h.trans (congrArg some he))⟩)
  have hh := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hz : Z.card ≤ z := hx.1
  have hm : H.card ≤ h := hx.2
  have hU := Finset.card_union_le T Z
  rw [e,e']
  omega

theorem no_rep [Nonempty X] {n : ℕ} {z h : ℕ} (p : Q → X → ℚ) (f : Fin n → Word (Option X) n → Q)
    (μ : Word (History X) n → ℚ) (hv : validLaw z h p f μ)
    (a : X) (ha : ∀ u,p u a=0) (s : Word (History X) n) (hs : μ s≠0) :
    repCount a (reports s) ≤ h := by
  have hL := (hv.2.2.1 s hs).2
  apply le_trans _ hL
  unfold repCount tally
  apply Finset.card_le_card
  intro i hi
  have hR := of_decide_eq_true (Finset.mem_filter.mp hi).2
  have hn := no_raw p f μ hv a ha s hs i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hR]; rfl,
    fun he=>hn (Option.some.inj (hR.symm.trans he)).symm⟩

theorem gap_for_event {Y : Type} [Fintype Y] (μ ν : Y → ℚ)
    (hμ : ∑ y,μ y=1) (hν : ∑ y,ν y=1) (E : Finset Y) :
    2*(E.sum ν-E.sum μ) ≤ ∑ y,|μ y-ν y| := by
  let F := (Finset.univ : Finset Y)\E
  have hu : E∪F=Finset.univ := by
    ext y
    simp only [F,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
    exact em _
  have hd : Disjoint E F := Finset.disjoint_left.mpr (fun y he hf=>(Finset.mem_sdiff.mp hf).2 he)
  have sum_all (g : Y → ℚ) : (∑ y,g y)=E.sum g+F.sum g := by rw [←Finset.sum_union hd,hu]
  have h₀ := Finset.sum_le_sum (s:=E) (fun y _=>neg_le_abs (μ y-ν y))
  have h₁ := Finset.sum_le_sum (s:=F) (fun y _=>le_abs_self (μ y-ν y))
  have tie (g : Y → ℚ) (hg : ∑ y,g y=1) : E.sum g+F.sum g=1 := (sum_all g).symm.trans hg
  rw [sum_all]
  simp only [neg_sub,Finset.sum_sub_distrib] at h₀ h₁
  linarith [tie μ hμ,tie ν hν]

theorem exact_tail_lower [Nonempty X] {n : ℕ} {z h : ℕ} (p q : Q → X → ℚ)
    (f : Fin n → Word (Option X) n → Q) (μ ν : Word (History X) n → ℚ)
    (ha : validLaw z h p f μ) (hb : validLaw z h q f ν) (a : X) (d : ℚ)
    (h₀ : ∀ u,p u a=0) (h₁ : ∀ u,q u a=d) :
    2*binTail n (z+2*h) d ≤ lawGap μ ν := by
  let P (t : Word (Option X) n) := h < repCount a t
  let E := @Finset.filter _ P (fun t=>Classical.propDecidable (P t)) Finset.univ
  have zero : E.sum (viewLaw μ)=0 := by
    unfold viewLaw
    change restrictedSum (push reports μ) (fun t=>h < repCount a t)=0
    rw [rest_push,rest_sum]
    apply Finset.sum_eq_zero
    intro s _
    split
    · rename_i h'
      by_contra hn
      exact (not_lt_of_ge (no_rep p f μ ha a h₀ s hn)) h'
    · rfl
  have tail : binTail n (z+2*h) d ≤ E.sum (viewLaw ν) := by
    rw [←flag_tail q f ν hb a d h₁]
    change restrictedSum ν (fun s=>z+2*h < rawCount a s) ≤ 
      restrictedSum (push reports ν) (fun t=>h < repCount a t)
    rw [rest_push,rest_sum,rest_sum]
    apply Finset.sum_le_sum
    intro s _
    by_cases hr : z+2*h < rawCount a s
    · by_cases hs : ν s=0
      · simp [hs]
      · have hR := raw_loss a z h s (hb.2.2.1 s hs)
        have hh : h < repCount a (reports s) := by omega
        simp [Function.comp_apply,hr,hh]
    · simp only [if_neg hr,Function.comp_apply]
      split <;> simp [hb.1 s]
  have push_mass (t : Word (History X) n → ℚ) (ht : ∑ s,t s=1) : ∑ s,viewLaw t s=1 := by
    calc
      _ = ∑ s,t s := by simpa only [viewLaw,mul_one] using push_sum reports t (fun _=>(1:ℚ))
      _ = 1 := ht
  have he := gap_for_event (viewLaw μ) (viewLaw ν) (push_mass μ ha.2.1) (push_mass ν hb.2.1) E
  rw [zero,sub_zero] at he
  exact (mul_le_mul_of_nonneg_left tail (by norm_num)).trans he

end Experiments

theorem exists_editors {X Q : Type} [Fintype X] [DecidableEq X] {n : ℕ} (p q : Q → X → ℚ) (d : ℚ)
    (hExp : Experiment p q d) (hd : 0 ≤ d) (hD : d ≤ 1)
    (f : Fin n → Word (Option X) n → Q) (hf : causal f) (z h : ℕ) :
    ∃ μ ν,validLaw z h p f μ ∧ validLaw z h q f ν ∧ lawGap μ ν ≤ 2*binTail n (z+2*h) d := by
  by_cases hX : Nonempty X
  · letI : Nonempty X := hX
    have e := edited_valid p q d hExp hd hD f hf z h
    dsimp only at e
    exact ⟨_,_,e.1 false,e.1 true,e.2⟩
  · letI : IsEmpty X := ⟨fun x=>hX ⟨x⟩⟩
    have hn : n=0 := by
      by_contra hi
      let u := f ⟨0,Nat.pos_of_ne_zero hi⟩ (fun _=>none)
      have h₁ := (hExp u).2.1
      simp at h₁
    subst n
    let μ : Word (History X) 0 → ℚ := fun _=>1
    have hL (p : Q → X → ℚ) : validLaw z h p f μ := by
      refine ⟨fun _=>zero_le_one,?_,fun s _=>?_,fun i=>Fin.elim0 i⟩
      · rw [show (Finset.univ : Finset (Word (History X) 0))={Fin.elim0} from Finset.univ_unique,
          Finset.sum_singleton]
      · simp [legalEdit]
    refine ⟨μ,μ,hL p,hL q,?_⟩
    have hT : 0 ≤ binTail 0 (z+2*h) d := by
      unfold binTail
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hd _)) (pow_nonneg (sub_nonneg.mpr hD) _)
    simpa [lawGap] using mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hT

set_option maxHeartbeats 1400000 in

theorem finish1923 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ a q n z h : Nat,
  let X := Fin a
  let Query := Fin q
  let Obs := Option X
  let Trace := Fin n → Obs
  let Hist := Fin n → X × Obs
  let rep := fun (s : Hist) (i : Fin n) => (s i).2
  let agrees := fun (i : Fin n) (s t : Hist) => ∀ j : Fin n, j < i → s j = t j
  let legalReport := fun (s : Hist) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => rep s i = none)).card ≤ z ∧
    ((Finset.univ : Finset (Fin n)).filter (fun i =>
      (rep s i).isSome ∧ rep s i ≠ some (s i).1)).card ≤ h
  let Policy := Fin n → Trace → Query
  let causal := fun (f : Policy) => ∀ (i : Fin n) (s t : Trace),
    (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
  let valid := fun (p : Query → X → ℚ) (f : Policy) (μ : Hist → ℚ) =>
    (∀ s, 0 ≤ μ s) ∧ Finset.univ.sum μ = 1 ∧ (∀ s, μ s ≠ 0 → legalReport s) ∧
    ∀ (i : Fin n) (s : Hist) (x : X),
      ((Finset.univ : Finset Hist).filter (fun t => agrees i s t ∧ (t i).1 = x)).sum μ =
        ((Finset.univ : Finset Hist).filter (agrees i s)).sum μ * p (f i (rep s)) x
  ∀ (p₀ p₁ : Query → X → ℚ) (d : ℚ), 0 ≤ d → d ≤ 1 → 
  (∀ u, (∀ x, 0 ≤ p₀ u x ∧ 0 ≤ p₁ u x) ∧
    Finset.univ.sum (p₀ u) = 1 ∧ Finset.univ.sum (p₁ u) = 1 ∧
    (Finset.univ.sum (fun x => |p₀ u x - p₁ u x|)) ≤ 2*d) → 
  ∀ f : Policy, causal f → 
  let visible := fun (μ : Hist → ℚ) (t : Trace) =>
    ((Finset.univ : Finset Hist).filter (fun s => rep s = t)).sum μ
  let gap := fun (μ ν : Hist → ℚ) =>
    Finset.univ.sum (fun t => |visible μ t - visible ν t|)
  let tail := ((Finset.range (n+1)).filter (fun k => z+2*h < k)).sum
    (fun k => (n.choose k : ℚ)*d^k*(1-d)^(n-k))
  (∃ μ ν : Hist → ℚ, valid p₀ f μ ∧ valid p₁ f ν ∧ gap μ ν ≤ 2*tail) ∧
  ((∃ x : X, ∀ u, p₀ u x = 0 ∧ p₁ u x = d) → 
    ∀ μ ν : Hist → ℚ, valid p₀ f μ → valid p₁ f ν → 2*tail ≤ gap μ ν) := by
  intro a q n z h X Query Obs Trace Hist rep agrees legalReport Policy causal' valid p₀ p₁ d hd hD hExp f hf visible gap tail
  have hLegal (s : Hist) : legalReport s ↔ legalEdit z h s := by
    unfold legalReport legalEdit
    apply and_congr
    · apply Iff.of_eq
      apply congrArg (fun j : ℕ => j ≤ z)
      apply congrArg Finset.card
      ext i
      refine (mem_filter_univ_any _ (fun i=>rep s i=none) _ i).trans ?_
      exact (mem_filter_univ_any _ (fun i=>reports s i=none) _ i).symm
    · apply Iff.of_eq
      apply congrArg (fun j : ℕ => j ≤ h)
      apply congrArg Finset.card
      ext i
      refine (mem_filter_univ_any _ (fun i=>(rep s i).isSome ∧ rep s i≠some (s i).1) _ i).trans ?_
      exact (mem_filter_univ_any _ (fun i=>(reports s i).isSome ∧ reports s i≠some (s i).1) _ i).symm
  have hValid (p : Query → X → ℚ) (μ : Hist → ℚ) : valid p f μ ↔ validLaw z h p f μ := by
    unfold valid validLaw
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
    · apply Iff.of_eq
      apply congrArg (fun v : ℚ => v=1)
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_univ]
      · intro s _
        rfl
    · exact forall_congr' (fun s=>imp_congr Iff.rfl (hLegal s))
    · apply forall_congr'
      intro i
      apply forall_congr'
      intro s
      apply forall_congr'
      intro x
      apply Iff.of_eq
      apply congrArg₂ (fun l r : ℚ => l=r)
      · apply rest_pred
        intro t
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,agrees,before]
      · apply congrArg (fun y : ℚ => y * p (f i (reports s)) x)
        apply rest_pred
        intro t
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,agrees,before]
  have hVisible (μ : Hist → ℚ) (s : Trace) : visible μ s=viewLaw μ s := by
    unfold visible viewLaw push
    apply Finset.sum_congr
    · ext t
      refine (mem_filter_univ_any _ (fun t=>rep t=s) _ t).trans ?_
      exact (mem_filter_univ_any _ (fun t=>reports t=s) _ t).symm
    · intro t _
      rfl
  have hGap (μ ν : Hist → ℚ) : gap μ ν=lawGap μ ν := by
    unfold gap lawGap
    apply Finset.sum_congr
    · ext t
      simp only [Finset.mem_univ]
    · intro t _
      exact congrArg abs (congrArg₂ (· - ·) (hVisible μ t) (hVisible ν t))
  have hTail : tail=binTail n (z+2*h) d := by
    unfold tail binTail
    apply Finset.sum_congr
    · ext k
      simp only [Finset.mem_filter]
    · intro k _
      rfl
  have hExperiment : Experiment p₀ p₁ d := by
    intro u
    obtain ⟨hp,hp₁,hq₁,hg⟩ := hExp u
    exact ⟨hp,hp₁,hq₁,hg⟩
  refine ⟨?_,?_⟩
  · obtain ⟨μ,ν,hA,hB,hv⟩ := exists_editors p₀ p₁ d hExperiment hd hD f hf z h
    exact ⟨μ,ν,(hValid _ _).2 hA,(hValid _ _).2 hB,by rw [hGap,hTail]; exact hv⟩
  · rintro ⟨x,hx⟩ μ ν hA hB
    letI : Nonempty X := ⟨x⟩
    rw [hTail,hGap]
    exact exact_tail_lower p₀ p₁ f μ ν ((hValid _ _).1 hA) ((hValid _ _).1 hB)
      x d (fun u=>(hx u).1) (fun u=>(hx u).2)

end
end PEqualNP.Outside.L_lib_1923_aux


theorem PEqualNP.Outside.L_lib_1923 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ a q n z h : Nat,
  let X := Fin a
  let Query := Fin q
  let Obs := Option X
  let Trace := Fin n → Obs
  let Hist := Fin n → X × Obs
  let rep := fun (s : Hist) (i : Fin n) => (s i).2
  let agrees := fun (i : Fin n) (s t : Hist) => ∀ j : Fin n, j < i → s j = t j
  let legalReport := fun (s : Hist) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => rep s i = none)).card ≤ z ∧
    ((Finset.univ : Finset (Fin n)).filter (fun i =>
      (rep s i).isSome ∧ rep s i ≠ some (s i).1)).card ≤ h
  let Policy := Fin n → Trace → Query
  let causal := fun (f : Policy) => ∀ (i : Fin n) (s t : Trace),
    (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
  let valid := fun (p : Query → X → ℚ) (f : Policy) (μ : Hist → ℚ) =>
    (∀ s, 0 ≤ μ s) ∧ Finset.univ.sum μ = 1 ∧ (∀ s, μ s ≠ 0 → legalReport s) ∧
    ∀ (i : Fin n) (s : Hist) (x : X),
      ((Finset.univ : Finset Hist).filter (fun t => agrees i s t ∧ (t i).1 = x)).sum μ =
        ((Finset.univ : Finset Hist).filter (agrees i s)).sum μ * p (f i (rep s)) x
  ∀ (p₀ p₁ : Query → X → ℚ) (d : ℚ), 0 ≤ d → d ≤ 1 →
  (∀ u, (∀ x, 0 ≤ p₀ u x ∧ 0 ≤ p₁ u x) ∧
    Finset.univ.sum (p₀ u) = 1 ∧ Finset.univ.sum (p₁ u) = 1 ∧
    (Finset.univ.sum (fun x => |p₀ u x - p₁ u x|)) ≤ 2*d) →
  ∀ f : Policy, causal f →
  let visible := fun (μ : Hist → ℚ) (t : Trace) =>
    ((Finset.univ : Finset Hist).filter (fun s => rep s = t)).sum μ
  let gap := fun (μ ν : Hist → ℚ) =>
    Finset.univ.sum (fun t => |visible μ t - visible ν t|)
  let tail := ((Finset.range (n+1)).filter (fun k => z+2*h < k)).sum
    (fun k => (n.choose k : ℚ)*d^k*(1-d)^(n-k))
  (∃ μ ν : Hist → ℚ, valid p₀ f μ ∧ valid p₁ f ν ∧ gap μ ν ≤ 2*tail) ∧
  ((∃ x : X, ∀ u, p₀ u x = 0 ∧ p₁ u x = d) →
    ∀ μ ν : Hist → ℚ, valid p₀ f μ → valid p₁ f ν → 2*tail ≤ gap μ ν) := by
  exact PEqualNP.Outside.L_lib_1923_aux.finish1923
