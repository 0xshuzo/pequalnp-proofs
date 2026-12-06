import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1588_aux

open Finset PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def GateOK (N : ℕ) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 ∧ ∀ w∈g.inputs, w < N

def seq (n : ℕ) (gs : List Gate) : Prop :=
  ∀ i : Fin gs.length, GateOK (n+i.val) gs[i]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) := gs.foldl step w

theorem run_len (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  unfold run
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

theorem step_old (w : List Bool) (g : Gate) {i : ℕ} (h : i<w.length) :
    (step w g).getD i false = w.getD i false := by
  have hk : i < (step w g).length := by simp [step]; omega
  rw [List.getD_eq_getElem _ _ hk,List.getD_eq_getElem _ _ h]
  exact List.getElem_append_left h

theorem step_new (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step,List.getD_append_right]

theorem run_old (gs : List Gate) (w : List Bool) {i : ℕ} (h : i<w.length) :
    (run gs w).getD i false = w.getD i false := by
  unfold run
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (step w g) (by simp [step]; omega),step_old _ _ h]

theorem seq_cons {n : ℕ} {g : Gate} {gs : List Gate} :
    seq n (g::gs) ↔ GateOK n g ∧ seq (n+1) gs := by
  constructor
  · intro h
    refine ⟨by simpa using h ⟨0,by simp⟩,?_⟩
    intro j
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h ⟨j.val+1,by simpa using j.isLt⟩
  · rintro ⟨h,hg⟩ ⟨j,hj⟩
    cases j with
    | zero => exact h
    | succ j =>
      have e := hg ⟨j,by simpa using hj⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e

theorem seq_append {n : ℕ} {a b : List Gate} :
    seq n (a++b) ↔ seq n a ∧ seq (n+a.length) b := by
  induction a generalizing n with
  | nil => simp [seq]
  | cons g a ih =>
    simp only [List.cons_append,seq_cons,List.length_cons,ih]
    rw [show n + (a.length + 1) = (n+1)+a.length by omega]
    exact and_assoc.symm

theorem ok_of_circuit (C : Circuit) {n : ℕ} (h : Monotone2 C) (b : ReadsBack n C) :
    seq n C.gates := by
  intro i
  obtain ⟨h₁,h₂⟩ := h _ (List.getElem_mem i.isLt)
  refine ⟨by simpa using h₁,h₂,?_⟩
  have a : gateAt C i.val = C.gates[i.val] := List.getD_eq_getElem _ _ i.isLt
  change ∀ w ∈ C.gates[i.val].inputs, w < n+i.val
  rw [← a]
  exact b i.val i.isLt

theorem circuit_of_ok {n : ℕ} {gs : List Gate} (h : seq n gs) (o : ℕ) :
    Monotone2 (⟨gs,o⟩ : Circuit) ∧ ReadsBack n (⟨gs,o⟩ : Circuit) := by
  constructor
  · intro g hg
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hg
    rw [← hi']
    exact ⟨by simpa using (h ⟨i,hi⟩).1,(h ⟨i,hi⟩).2.1⟩
  · intro j hj
    have a : gateAt ⟨gs,o⟩ j = gs[j] := List.getD_eq_getElem _ _ hj
    rw [a]
    exact (h ⟨j,hj⟩).2.2


open scoped BigOperators

abbrev K := ZMod 2
abbrev Vec (d : Nat) := Fin d → K

lemma scalar_cases : ∀ x : K, x=0 ∨ x=1 := by decide +kernel
lemma self_sum : ∀ x : K, x+x=0 := by decide +kernel
lemma diff_bit : ∀ x y : K, x≠y → x+y=1 := by decide +kernel
lemma sum_cancel : ∀ x y : K, x+y+y=x := by decide +kernel
lemma bit_ext : ∀ x y : K, (x=1 ↔ y=1) → x=y := by decide +kernel

def indicator {E : Type} [DecidableEq E] (F : Finset E) : E → K :=
  fun e => if e∈F then 1 else 0

def picked {E : Type} [Fintype E] (u : E→K) : Finset E := univ.filter (fun e => u e=1)

lemma indicator_picked {E : Type} [Fintype E] [DecidableEq E] (u : E→K) :
    indicator (picked u)=u := by
  funext e
  rcases scalar_cases (u e) with he | he <;> simp [indicator,picked,he]

lemma picked_indicator {E : Type} [Fintype E] [DecidableEq E] (F : Finset E) :
    picked (indicator F)=F := by
  ext e
  by_cases he : e∈F <;> simp [picked,indicator,he]

lemma indicator_inj {E : Type} [Fintype E] [DecidableEq E] :
    Function.Injective (indicator (E:=E)) := by
  intro F H he
  simpa only [picked_indicator] using congrArg picked he

def deltaV {V : Type} [DecidableEq V] (a : V) : V → K := fun v => if v=a then 1 else 0

def linearize {E V : Type} [Fintype E] (g : E → V → K) : (E → K) →ₗ[K] (V → K) where
  toFun x j := ∑ e, x e * g e j
  map_add' x y := by
    ext j
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a x := by
    ext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

def incidence {E V : Type} [Fintype E] [DecidableEq V] (a b : E→V) : (E→K) →ₗ[K] (V→K) :=
  linearize (fun e => deltaV (a e)+deltaV (b e))

def dot {E : Type} [Fintype E] (c : E→K) : (E→K) →ₗ[K] K where
  toFun x := ∑ e, x e*c e
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

def Supported {E : Type} [DecidableEq E] (A : Finset E) : Submodule K (E→K) :=
  { carrier := {x | ∀ e∉A,x e=0}, zero_mem' := by simp, add_mem' := by
      intro x y hx hy e he
      change x e+y e=0
      rw [hx e he,hy e he,add_zero]
    smul_mem' := by
      intro a x hx e he
      change a*x e=0
      rw [hx e he,mul_zero] }

def Flow {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (a b : E→V) (A : Finset E) :
    Submodule K (E→K) := Supported A ⊓ (incidence a b).ker

def Lift {E V : Type} (a b : E→V) (c : E→K) (A : Finset E) (p q : V×K) : Prop :=
  ∃ e∈A, ((a e=p.1 ∧ b e=q.1) ∨ (a e=q.1 ∧ b e=p.1)) ∧ p.2+c e=q.2

abbrev Er {V : Type} (R : V→V→Prop) := Relation.EqvGen R

lemma lift_shift {E V : Type} (a b : E→V) (c : E→K) (A : Finset E) (z : K)
    {p q : V×K} (h : Er (Lift a b c A) p q) :
    Er (Lift a b c A) (p.1,p.2+z) (q.1,q.2+z) := by
  induction h with
  | rel x y h =>
    obtain ⟨e,he,hh,hc⟩ := h
    apply Relation.EqvGen.rel
    exact ⟨e,he,hh,by change x.2+z+c e=y.2+z; rw [add_right_comm,hc]⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact ih.symm _ _
  | trans x y u h₁ h₂ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

lemma edge_path_vector {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (a b : E→V) (c : E→K) (A : Finset E) {p q : V×K} (h : Er (Lift a b c A) p q) :
    ∃ x∈Supported A, incidence a b x=deltaV p.1+deltaV q.1 ∧ dot c x=p.2+q.2 := by
  classical
  induction h with
  | rel x y h =>
    obtain ⟨e,he,hh,hc⟩ := h
    refine ⟨deltaV e,?_,?_,?_⟩
    · intro f hf
      exact ite_eq_right (fun (heq : f=e) => hf (heq.symm ▸ he))
    · ext v
      change (∑ f, deltaV e f * (deltaV (a f) v+deltaV (b f) v)) = deltaV x.1 v+deltaV y.1 v
      simp only [deltaV,mul_ite,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
      rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · simp [ha,hb]
      · rw [ha,hb,add_comm]
    · change (∑ f, deltaV e f * c f) = x.2+y.2
      rw [← hc,← add_assoc,self_sum,zero_add]
      simp [deltaV,ite_mul]
  | refl x =>
    refine ⟨0,(Supported A).zero_mem,?_,?_⟩
    · ext j
      simp only [map_zero,Pi.zero_apply,Pi.add_apply,self_sum]
    · rw [map_zero,self_sum]
  | symm x y h ih =>
    obtain ⟨f,hf,hf',hfc⟩ := ih
    exact ⟨f,hf,hf'.trans (add_comm ..),hfc.trans (add_comm ..)⟩
  | trans x y z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨f,hf,ha,hc⟩ := ih₁
    obtain ⟨g,hg,hb,hd⟩ := ih₂
    refine ⟨f+g,(Supported A).add_mem hf hg,?_,?_⟩
    · rw [map_add,ha,hb]
      ext j
      simp only [Pi.add_apply]
      rw [← add_assoc, sum_cancel]
    · rw [map_add,hc,hd,← add_assoc,sum_cancel]

lemma incidence_potential {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (a b : E→V) (c : E→K) (A : Finset E) (p : V→K)
    (he : ∀ e∈A,c e=p (a e)+p (b e)) (x : E→K) (hx : x∈Flow a b A) : dot c x=0 := by
  classical
  have hh : dot c x=dot p (incidence a b x) := by
    change (∑ e, x e*c e) =
      ∑ v, (∑ e, x e * (deltaV (a e) v+deltaV (b e) v))*p v
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    by_cases hE : e∈A
    · rw [he e hE]
      have hcalc : (∑ v, (deltaV (a e) v+deltaV (b e) v)*p v) = p (a e)+p (b e) := by
        simp [add_mul,sum_add_distrib,deltaV,ite_mul]
      rw [← hcalc,mul_sum]
      apply sum_congr rfl
      intro v _
      rw [mul_assoc]
    · rw [show x e=0 from hx.1 e hE]
      simp
  rw [hh,(LinearMap.mem_ker.1 hx.2),map_zero]

lemma build_potential {E V : Type} [Fintype V] [LinearOrder V]
    (a b : E→V) (c : E→K) (A : Finset E)
    (h : ∀ v, ¬Er (Lift a b c A) (v,0) (v,1)) :
    ∃ p : V→K, ∀ e∈A, c e=p (a e)+p (b e) := by
  classical
  let R := Lift a b c A
  let parents (v : V) := univ.filter (fun u => ∃ z, Er R (u,0) (v,z))
  have nonempty (v : V) : (parents v).Nonempty :=
    ⟨v,mem_filter.2 ⟨mem_univ _,0,Relation.EqvGen.refl _⟩⟩
  let base (v : V) := (parents v).min' (nonempty v)
  have solve (v : V) : ∃ z, Er R (base v,0) (v,z) :=
    (mem_filter.1 (min'_mem _ (nonempty v))).2
  choose p hp using solve
  refine ⟨p,fun e he => ?_⟩
  have het (z : K) : Er R (a e,z) (b e,z+c e) :=
    Relation.EqvGen.rel _ _ ⟨e,he,Or.inl ⟨rfl,rfl⟩,rfl⟩
  have hback (z : K) : Er R (b e,z) (a e,z+c e) :=
    Relation.EqvGen.rel _ _ ⟨e,he,Or.inr ⟨rfl,rfl⟩,rfl⟩
  have hb : parents (a e)=parents (b e) := by
    ext u
    simp only [parents,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨z,hz⟩ => ⟨z+c e,Relation.EqvGen.trans _ _ _ hz (het z)⟩,
      fun ⟨z,hz⟩ => ⟨z+c e,Relation.EqvGen.trans _ _ _ hz (hback z)⟩⟩
  have base_eq : base (a e)=base (b e) := by
    unfold base
    congr 1
  have h₂ : Er R (base (b e),0) (b e,p (a e)+c e) := by
    rw [← base_eq]
    exact Relation.EqvGen.trans _ _ _ (hp (a e)) (het (p (a e)))
  have same : p (a e)+c e=p (b e) := by
    by_contra hn
    have h₃ := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₂) (hp (b e))
    have he' := lift_shift a b c A (p (a e)+c e) h₃
    rw [self_sum,add_comm (p (b e)), diff_bit _ _ hn] at he'
    exact h (b e) he'
  rw [← same,← add_assoc,self_sum,zero_add]

lemma opposite_path_iff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [LinearOrder V]
    (a b : E→V) (c : E→K) (A : Finset E) :
    (∃ v, Er (Lift a b c A) (v,0) (v,1)) ↔ ∃ x∈Flow a b A, dot c x=1 := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨x,hx,hbd,hc⟩ := edge_path_vector a b c A hv
    refine ⟨x,⟨hx,LinearMap.mem_ker.2 ?_⟩,by simpa only [zero_add] using hc⟩
    rw [hbd]
    ext j
    exact self_sum _
  · rintro ⟨x,hx,h1⟩
    by_contra! hn
    obtain ⟨p,hp⟩ := build_potential a b c A hn
    have h0 := incidence_potential a b c A p hp x hx
    exact one_ne_zero (h1.symm.trans h0)

lemma lite_as_sum {E V : Type} [Fintype E] (g : E→V→K) (x : E→K) :
    linearize g x = ∑ e, x e • g e := by
  ext j
  simp [linearize,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma incidence_zero_total {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (a b : E→V) (x : E→K) :
    (∑ v, incidence a b x v) = 0 := by
  classical
  change (∑ v, ∑ e, x e*(deltaV (a e) v+deltaV (b e) v))=0
  rw [sum_comm]
  simp [← mul_sum,sum_add_distrib,deltaV,show (1:K)+1=0 by decide]

lemma count_mul_indicator {E : Type} [Fintype E] [DecidableEq E] (F : Finset E)
    (S : E→Prop) [DecidablePred S] :
    (∑ e, indicator F e*(if S e then (1:K) else 0)) = ((F.filter S).card : K) := by
  calc
    _ = ∑ e∈F, (if S e then (1:K) else 0) := by
      simp only [indicator,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by rw [← sum_filter,sum_const]; simp

abbrev Aug (n m : Nat) := Fin m ⊕ Fin n

def src {n m : Nat} (u : Fin m→Fin n) : Aug n m→Fin (n+1) :=
  Sum.elim (fun e => (u e).castSucc) Fin.castSucc

def dst {n m : Nat} (v : Fin m→Fin n) : Aug n m→Fin (n+1) :=
  Sum.elim (fun e => (v e).castSucc) (fun _ => Fin.last n)

def mask {n m : Nat} (eligible : Finset (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Finset (Aug n m) := A.disjSum (eligible∩B)

def bd {n m : Nat} (u v : Fin m→Fin n) (F : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter (fun i => ((F.filter (fun e => u e=i)).card+(F.filter (fun e => v e=i)).card) % 2=1)

def word {m r : Nat} (probe : Fin r→Finset (Fin m)) (F : Finset (Fin m)) : Finset (Fin r) :=
  univ.filter (fun j => (F∩probe j).card % 2=1)

def label {n m r : Nat} (probe : Fin r→Finset (Fin m)) : Aug n m → Vec r :=
  Sum.elim (fun e j => if e∈probe j then 1 else 0) (fun _ _ => 0)

def EdgePart {n m : Nat} (x : Aug n m→K) :=
  picked (fun e : Fin m => x (Sum.inl e))

def ChargePart {n m : Nat} (x : Aug n m→K) :=
  picked (fun e : Fin n => x (Sum.inr e))

lemma cast_odd (n : Nat) : (n : K) = 1 ↔ n % 2=1 := by
  simpa using ZMod.natCast_eq_natCast_iff' n 1 2

lemma support_input {n m : Nat} (eligible : Finset (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n))
    (x : Aug n m→K) :
    x∈Supported (mask eligible A B) ↔ EdgePart x⊆A ∧ ChargePart x⊆eligible∩B := by
  constructor
  · intro hx
    constructor
    · intro e he
      by_contra hn
      have one : x (Sum.inl e)=1 := (mem_filter.1 he).2
      have zero := hx (Sum.inl e) (by simpa [mask] using hn)
      exact one_ne_zero (one.symm.trans zero)
    · intro e he
      by_contra hn
      have one : x (Sum.inr e)=1 := (mem_filter.1 he).2
      have zero := hx (Sum.inr e) (by simpa [mask] using hn)
      exact one_ne_zero (one.symm.trans zero)
  · rintro ⟨he,hc⟩ x' hx'
    rcases x' with e | v
    · rcases scalar_cases (x (Sum.inl e)) with hz | hz
      · exact hz
      · exact (hx' (by simpa [mask] using he (mem_filter.2 ⟨mem_univ _,hz⟩))).elim
    · rcases scalar_cases (x (Sum.inr v)) with hz | hz
      · exact hz
      · exact (hx' (by simpa [mask] using hc (mem_filter.2 ⟨mem_univ _,hz⟩))).elim

lemma charge_eq {n m : Nat} (u v : Fin m→Fin n) (x : Aug n m→K) (i : Fin n) :
    incidence (src u) (dst v) x i.castSucc =
      (((((EdgePart x).filter (fun e => u e=i)).card + ((EdgePart x).filter (fun e => v e=i)).card : Nat) : K))
        + x (Sum.inr i) := by
  classical
  have e₀ : ∀ e : Fin m, x (Sum.inl e)=indicator (EdgePart x) e :=
    fun e => (congrFun (indicator_picked (fun j : Fin m => x (Sum.inl j))) e).symm
  have hzero : (if i.castSucc=Fin.last n then (1:K) else 0)=0 := by
    simp [Fin.castSucc_ne_last]
  change (∑ e : Aug n m, x e * (deltaV (src u e) i.castSucc+deltaV (dst v e) i.castSucc))=_
  rw [Fintype.sum_sum_type]
  have hc (w : Fin m→Fin n) :
      (∑ e, x (Sum.inl e)*deltaV (w e).castSucc i.castSucc) =
        (((EdgePart x).filter (fun e => w e=i)).card : K) := by
    simp only [deltaV,Fin.castSucc_inj,e₀]
    simpa only [← eq_comm (a:=i)] using
      (count_mul_indicator (EdgePart x) (fun e => w e=i))
  have hi : (∑ j : Fin n, x (Sum.inr j)*deltaV j.castSucc i.castSucc)=x (Sum.inr i) := by
    simp [deltaV,Fin.castSucc_inj,mul_ite]
  simp only [src,dst,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib, hc, hi]
  simp only [deltaV,hzero,mul_zero,sum_const_zero,add_zero,Nat.cast_add]

lemma flow_charge {n m : Nat} (u v : Fin m→Fin n) (x : Aug n m→K) :
    incidence (src u) (dst v) x=0 ↔ ChargePart x=bd u v (EdgePart x) := by
  constructor
  · intro hx
    ext i
    have he := congrFun hx i.castSucc
    rw [charge_eq u v x i] at he
    change _ + x (Sum.inr i)=0 at he
    have he' := congrArg (·+x (Sum.inr i)) he
    rw [sum_cancel,zero_add] at he'
    simp only [ChargePart,picked,bd,mem_filter,mem_univ,true_and,← cast_odd, ← he']
  · intro hx
    have hI (i : Fin n) : incidence (src u) (dst v) x i.castSucc=0 := by
      rw [charge_eq]
      have he : x (Sum.inr i) = ((((EdgePart x).filter (fun e => u e=i)).card +
          ((EdgePart x).filter (fun e => v e=i)).card : Nat) : K) := by
        have h := Finset.ext_iff.1 hx i
        simp only [ChargePart,picked,bd,mem_filter,mem_univ,true_and,← cast_odd] at h
        exact bit_ext _ _ h
      rw [← he,self_sum]
    have hh := incidence_zero_total (src u) (dst v) x
    rw [Fin.sum_univ_castSucc] at hh
    simp only [hI,sum_const_zero,zero_add] at hh
    ext j
    exact Fin.lastCases hh hI j

lemma word_report {n m r : Nat} (probe : Fin r→Finset (Fin m)) (x : Aug n m→K) :
    linearize (label (n:=n) probe) x = indicator (word probe (EdgePart x)) := by
  classical
  ext j
  have e₀ : ∀ e : Fin m, x (Sum.inl e)=indicator (EdgePart x) e :=
    fun e => (congrFun (indicator_picked (fun i : Fin m => x (Sum.inl i))) e).symm
  change (∑ e : Aug n m, x e*label probe e j)=_
  rw [Fintype.sum_sum_type]
  simp only [label,Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero,e₀]
  rw [count_mul_indicator]
  have he : (EdgePart x).filter (fun e => e∈probe j) = EdgePart x ∩ probe j := by ext e; simp
  rw [he]
  have hbit := cast_odd (EdgePart x∩probe j).card
  simp only [indicator,word,mem_filter,mem_univ,true_and]
  split_ifs with h
  · exact hbit.2 h
  · exact (scalar_cases _).resolve_right (fun hh => h (hbit.1 hh))

def Reports {n m r : Nat} (u v : Fin m→Fin n) (probe : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)) : Submodule K (Vec r) :=
  (Flow (src u) (dst v) (mask eligible A B)).map (linearize (label probe))

lemma report_iff {n m r : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)) (w : Finset (Fin r)) :
    indicator w∈Reports u v p eligible A B ↔
      ∃ F : Finset (Fin m), F⊆A ∧ bd u v F⊆eligible∩B ∧ word p F=w := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨hA,hB⟩ := (support_input eligible A B x).1 hx.1
    have hbd := (flow_charge u v x).1 (LinearMap.mem_ker.1 hx.2)
    rw [hbd] at hB
    have hw := indicator_inj ((word_report p x).symm.trans he)
    exact ⟨EdgePart x,hA,hB,hw⟩
  · rintro ⟨F,hA,hB,rfl⟩
    let x : Aug n m→K := Sum.elim (indicator F) (indicator (bd u v F))
    have hx : EdgePart x=F := picked_indicator _
    have hy : ChargePart x=bd u v F := picked_indicator _
    refine ⟨x,⟨(support_input eligible A B x).2 ⟨hx.symm ▸ hA,hy.symm ▸ hB⟩,
      LinearMap.mem_ker.2 ((flow_charge u v x).2 (by rw [hx,hy]))⟩,?_⟩
    rw [word_report,hx]

lemma report_mono {n m r : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Reports u v p eligible A B ≤ Reports u v p eligible univ univ := by
  intro x h
  rw [← indicator_picked x] at h ⊢
  obtain ⟨F,_,hB,hF⟩ := (report_iff u v p eligible A B _).1 h
  exact (report_iff u v p eligible univ univ _).2
    ⟨F,subset_univ _,fun _ hx => mem_inter.2 ⟨(mem_inter.1 (hB hx)).1,mem_univ _⟩,hF⟩

noncomputable def report_words {n m r : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) : Finset (Finset (Fin r)) := by
  classical
  exact ((univ : Finset (Finset (Fin m))).filter (fun F => bd u v F⊆eligible)).image (word p)

lemma count_reports {n m r : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) :
    Nat.card ↥(Reports u v p eligible univ univ)=(report_words u v p eligible).card := by
  classical
  let W := Reports u v p eligible univ univ
  let L := report_words u v p eligible
  have he (w : Finset (Fin r)) : w∈L ↔ indicator w∈W := by simp [L,report_words,W,report_iff]
  let d : ↥L≃W := ⟨fun w => ⟨indicator w.val,(he _).1 w.prop⟩,
    fun x => ⟨picked x.val,(he _).2 (by rw [indicator_picked]; exact x.prop)⟩,
    fun w => Subtype.ext (picked_indicator _),fun x => Subtype.ext (indicator_picked _)⟩
  rw [←Nat.card_congr d,Nat.card_eq_fintype_card,Fintype.card_coe]

lemma coordinate_exists {r : Nat} (W : Submodule K (Vec r)) :
    ∃ d, ∃ E : Vec r→ₗ[K] Vec d, Set.InjOn E W ∧ Nat.card W=2^d := by
  classical
  let d := Module.finrank K W
  let f : W≃ₗ[K] Vec d := (Module.finBasis K W).equivFun
  obtain ⟨E,hE⟩ := f.toLinearMap.exists_extend
  have he (x : W) : E x.val=f x := congrArg (fun g : W→ₗ[K] Vec d => g x) hE
  refine ⟨d,E,?_,?_⟩
  · intro x hx y hy h
    have hh : f ⟨x,hx⟩=f ⟨y,hy⟩ := (he ⟨x,hx⟩).symm.trans (h.trans (he ⟨y,hy⟩))
    exact congrArg Subtype.val (f.injective hh)
  · rw [Nat.card_congr f.toEquiv,Nat.card_eq_fintype_card]
    simp [Vec,ZMod.card]

lemma compose_dot {E : Type} [Fintype E] {r d : Nat} (g : E→Vec r) (f : Vec r→ₗ[K] Vec d)
    (y : Vec d) (x : E→K) :
    dot y (f (linearize g x)) = dot (fun e => dot y (f (g e))) x := by
  simp only [lite_as_sum,map_sum,map_smul,smul_eq_mul]
  rfl

lemma dual_iff (d : Nat) (U : Submodule K (Vec d)) (z : Vec d) :
    z∈U ↔ ∀ y : Vec d, dot y z=1 → ∃ x∈U,dot y x=1 := by
  constructor
  · exact fun h y h1 => ⟨z,h,h1⟩
  · intro h
    by_contra hn
    obtain ⟨f,hf,hker⟩ := U.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let y (i : Fin d) := f (deltaV i)
    have hx (x : Vec d) : dot y x=f x := by
      have he : (∑ i, x i • deltaV i)=x := by
        ext j
        simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,deltaV,mul_ite]
      calc
        _ = f (∑ i, x i • deltaV i) := by simp [dot,map_sum,map_smul,smul_eq_mul,y]
        _ = _ := by rw [he]
    have hf' : f z=1 := (scalar_cases _).resolve_left hf
    obtain ⟨x,hxU,h₁⟩ := h y ((hx z).trans hf')
    have hm : f x∈U.map f := ⟨x,hxU,rfl⟩
    rw [hker,Submodule.mem_bot] at hm
    rw [hx x,hm] at h₁
    exact zero_ne_one h₁

lemma test_character {n m r d : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n))
    (E : Vec r→ₗ[K] Vec d) (y : Vec d) :
    (∃ i, Er (Lift (src u) (dst v) (fun e => dot y (E (label p e))) (mask eligible A B)) (i,0) (i,1)) ↔
      ∃ x∈(Reports u v p eligible A B).map E,dot y x=1 := by
  rw [opposite_path_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨E (linearize (label p) x),⟨_,⟨x,hx,rfl⟩,rfl⟩,(compose_dot _ E y x).trans h⟩
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,h⟩
    exact ⟨x,hx,(compose_dot _ E y x).symm.trans h⟩

structure Prog (N : Nat) where
  gs : List Gate
  ok : seq N gs

def Extend {N : Nat} (P Q : Prog N) (k : Nat) : Prop :=
  ∃ more : List Gate, Q.gs=P.gs++more ∧ more.length≤k

def Prefix {N : Nat} (P Q : Prog N) : Prop := ∃ k, Extend P Q k

lemma extend_refl {N : Nat} (P : Prog N) : Extend P P 0 := ⟨[],by simp,by simp⟩

lemma extend_trans {N : Nat} {P Q R : Prog N} {i j : Nat}
    (hp : Extend P Q i) (hq : Extend Q R j) : Extend P R (i+j) := by
  obtain ⟨l,hl,hc⟩ := hp
  obtain ⟨m,hm,hd⟩ := hq
  exact ⟨l++m,by simp [hm,hl,List.append_assoc],by simp only [List.length_append]; omega⟩

lemma extend_bound {N : Nat} {P Q : Prog N} {i j : Nat}
    (h : Extend P Q i) (he : i≤j) : Extend P Q j :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.trans he⟩

lemma prefix_trans {N : Nat} {P Q R : Prog N} (a : Prefix P Q) (b : Prefix Q R) : Prefix P R :=
  ⟨_,extend_trans a.choose_spec b.choose_spec⟩

def Sends {N : Nat} {X : Type} (input : X→List Bool) (P : Prog N) (j : Nat) (f : X→Prop) : Prop :=
  j<N+P.gs.length ∧ ∀ x,(run P.gs (input x)).getD j false=true ↔ f x

lemma keep {X : Type} {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    {P Q : Prog N} (h : Prefix P Q) {j : Nat} {f : X→Prop} (s : Sends input P j f) :
    Sends input Q j f := by
  obtain ⟨_,tail,hcat,_⟩ := h
  constructor
  · rw [hcat,List.length_append]
    have := s.1
    omega
  · intro x
    rw [hcat,run,List.foldl_append]
    change (run tail (run P.gs (input x))).getD j false=true ↔ _
    rw [run_old _ _ (by rw [run_len,hlen]; exact s.1)]
    exact s.2 x

lemma wires_in {X : Type} {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (P : Prog N) (j : Nat) (hj : j<N) (f : X→Prop)
    (h : ∀ x,(input x).getD j false=true ↔ f x) : Sends input P j f := by
  refine ⟨by omega,fun x => ?_⟩
  rw [run_old _ _ (by rw [hlen]; exact hj)]
  exact h x

lemma equiv_send {X : Type} {N : Nat} {input : X→List Bool} {P : Prog N} {j : Nat}
    {f g : X→Prop} (h : Sends input P j f) (he : ∀ x,f x↔g x) : Sends input P j g :=
  ⟨h.1,fun x => (h.2 x).trans (he x)⟩

lemma fresh_gate {X : Type} {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (P : Prog N) (a b : Nat) (A B : X→Prop) (ha : Sends input P a A) (hb : Sends input P b B)
    (op : Bool) :
    ∃ Q : Prog N, Extend P Q 1 ∧
      ∃ j, Sends input Q j (fun x => if op then A x∧B x else A x∨B x) := by
  let g : Gate := ⟨if op then .and else .or,[a,b]⟩
  have hg : GateOK (N+P.gs.length) g := by
    have hgap : ∀ w∈[a,b], w<N+P.gs.length := by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact ha.1
      · exact hb.1
    refine ⟨?_,by simp [g],hgap⟩
    cases op <;> simp [g]
  let Q : Prog N := ⟨P.gs++[g],seq_append.2 ⟨P.ok,seq_cons.2 ⟨hg,by simp [seq]⟩⟩⟩
  refine ⟨Q,⟨[g],rfl,by simp⟩,N+P.gs.length,?_,?_⟩
  · simp [Q]
  · intro x
    change (run (P.gs++[g]) (input x)).getD (N+P.gs.length) false=true ↔ _
    have hw : (run P.gs (input x)).length=N+P.gs.length := by rw [run_len,hlen]
    rw [← hw]
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (step (run P.gs (input x)) g).getD (run P.gs (input x)).length false=true ↔ _
    rw [step_new]
    cases op
    · simpa [g,GateOp.eval,List.getD_eq_getElem?_getD] using or_congr (ha.2 x) (hb.2 x)
    · simpa [g,GateOp.eval,List.getD_eq_getElem?_getD] using and_congr (ha.2 x) (hb.2 x)

lemma binary_and {X : Type} {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (P : Prog N) {a b : Nat} {A B : X→Prop} (ha : Sends input P a A) (hb : Sends input P b B) :
    ∃ Q : Prog N, Extend P Q 1 ∧ ∃ j,Sends input Q j (fun x => A x∧B x) :=
  fresh_gate input hlen P a b A B ha hb true

lemma binary_or {X : Type} {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (P : Prog N) {a b : Nat} {A B : X→Prop} (ha : Sends input P a A) (hb : Sends input P b B) :
    ∃ Q : Prog N, Extend P Q 1 ∧ ∃ j,Sends input Q j (fun x => A x∨B x) :=
  fresh_gate input hlen P a b A B ha hb false

lemma program_family {X I : Type} [DecidableEq I] {N : Nat} (input : X→List Bool)
    (hlen : ∀ x,(input x).length=N) (P : Prog N) (S : Finset I) (f : I→X→Prop) (cost : I→Nat)
    (h : ∀ i∈S,∀ Q : Prog N, Prefix P Q →
      ∃ Q', Extend Q Q' (cost i) ∧ ∃ j, Sends input Q' j (f i)) :
    ∃ Q, Extend P Q (∑ i∈S,cost i) ∧ ∀ i∈S,∃ j,Sends input Q j (f i) := by
  classical
  have go : ∀ Q : Prog N, Prefix P Q →
      ∃ Q', Extend Q Q' (∑ i∈S,cost i) ∧ ∀ i∈S,∃ j,Sends input Q' j (f i) := by
    induction S using Finset.induction_on with
    | empty =>
      intro Q _
      exact ⟨Q,by simpa using extend_refl Q,by simp⟩
    | @insert a S ha ih =>
      intro Q hQ
      obtain ⟨Q',hq,j,hj⟩ := h a (mem_insert_self ..) Q hQ
      obtain ⟨R,hR,hs⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) Q' (prefix_trans hQ ⟨_,hq⟩)
      refine ⟨R,by rw [sum_insert ha]; exact extend_trans hq hR,?_⟩
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact ⟨j,keep input hlen ⟨_,hR⟩ hj⟩
      · exact hs i hi
  exact go P ⟨0,extend_refl P⟩

lemma any_wires {X I : Type} [DecidableEq I] {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (P : Prog N) (S : Finset I) (f : I→X→Prop)
    (hzero : ∃ z,Sends input P z (fun _ => False)) (h : ∀ i∈S,∃ j,Sends input P j (f i)) :
    ∃ Q, Extend P Q S.card ∧ ∃ j,Sends input Q j (fun x => ∃ i∈S,f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨j,hj⟩ := hzero
    exact ⟨P,extend_refl P,j,equiv_send hj (by simp)⟩
  | @insert a S ha ih =>
    obtain ⟨Q,hq,j,hj⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨z,hz⟩ := h a (mem_insert_self ..)
    obtain ⟨R,hR,o,ho⟩ := binary_or input hlen Q (keep input hlen ⟨_,hq⟩ hz) hj
    refine ⟨R,by rw [card_insert_of_notMem ha]; exact extend_trans hq hR,o,equiv_send ho ?_⟩
    intro x
    constructor
    · rintro (h₁ | ⟨i,hi,h₂⟩)
      · exact ⟨a,mem_insert_self ..,h₁⟩
      · exact ⟨i,mem_insert_of_mem hi,h₂⟩
    · rintro ⟨i,hi,he⟩
      rcases mem_insert.1 hi with rfl | hi
      · exact Or.inl he
      · exact Or.inr ⟨i,hi,he⟩

def Floyd {V : Type} (R : V→V→Prop) (pivot : Nat→V) : Nat→V→V→Prop
  | 0,x,y => x=y ∨ R x y
  | k+1,x,y => Floyd R pivot k x y ∨
      (Floyd R pivot k x (pivot k) ∧ Floyd R pivot k (pivot k) y)

lemma floyd_edges {V : Type} (R : V→V→Prop) (pivot : Nat→V) (k : Nat) (x y : V) :
    (x=y ∨ R x y) → Floyd R pivot k x y := by
  induction k with
  | zero => exact id
  | succ k ih => exact fun h => Or.inl (ih h)

lemma floyd_through {V : Type} (R : V→V→Prop) (pivot : Nat→V) (k : Nat) (x y z : V)
    (h : ∃ j<k,pivot j=y) :
    Floyd R pivot k x y → Floyd R pivot k y z → Floyd R pivot k x z := by
  induction k generalizing x y z with
  | zero => obtain ⟨j,hj,_⟩ := h; omega
  | succ k ih =>
    intro hx hy
    obtain ⟨j,hj,rfl⟩ := h
    change Floyd R pivot k x (pivot j) ∨
      (Floyd R pivot k x (pivot k) ∧ Floyd R pivot k (pivot k) (pivot j)) at hx
    change Floyd R pivot k (pivot j) z ∨
      (Floyd R pivot k (pivot j) (pivot k) ∧ Floyd R pivot k (pivot k) z) at hy
    by_cases he : j=k
    · subst j
      exact Or.inr ⟨hx.elim id And.left,hy.elim id And.right⟩
    · have hp : ∃ j'<k,pivot j'=pivot j := ⟨j,by omega,rfl⟩
      rcases hx with hx | ⟨hx,hx'⟩ <;> rcases hy with hy | ⟨hy,hy'⟩
      · exact Or.inl (ih x _ z hp hx hy)
      · exact Or.inr ⟨ih x _ _ hp hx hy,hy'⟩
      · exact Or.inr ⟨hx,ih _ _ z hp hx' hy⟩
      · exact Or.inr ⟨hx,hy'⟩

lemma floyd_symm {V : Type} (R : V→V→Prop) (hR : ∀ x y,R x y→R y x)
    (pivot : Nat→V) (k : Nat) (x y : V) (h : Floyd R pivot k x y) :
    Floyd R pivot k y x := by
  induction k generalizing x y with
  | zero => exact h.imp Eq.symm (hR _ _)
  | succ k ih =>
    rcases h with h | ⟨h₁,h₂⟩
    · exact Or.inl (ih _ _ h)
    · exact Or.inr ⟨ih _ _ h₂,ih _ _ h₁⟩

lemma floyd_result {V : Type} (R : V→V→Prop) (hR : ∀ x y,R x y→R y x) (pivot : Nat→V) (k : Nat)
    (cover : ∀ v, ∃ j<k,pivot j=v) (x y : V) :
    Floyd R pivot k x y ↔ Er R x y := by
  constructor
  · have H : ∀ t a b, Floyd R pivot t a b → Er R a b := by
      intro t
      induction t with
      | zero =>
        intro x y h
        rcases h with rfl | h
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ h
      | succ t ih =>
        intro x y h
        rcases h with h | ⟨h₁,h₂⟩
        · exact ih _ _ h
        · exact Relation.EqvGen.trans _ _ _ (ih _ _ h₁) (ih _ _ h₂)
    exact H k x y
  · intro h
    induction h with
    | rel x y h => exact floyd_edges R pivot k x y (Or.inr h)
    | refl x => exact floyd_edges R pivot k x x (Or.inl rfl)
    | symm x y _ ih => exact floyd_symm R hR pivot k x y ih
    | trans x y z _ _ ih₁ ih₂ => exact floyd_through R pivot k x y z (cover y) ih₁ ih₂

lemma synth_floyd {X V : Type} [Fintype V] [DecidableEq V] {N : Nat}
    (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (R : X→V→V→Prop) (pivot : Nat→V) (P : Prog N)
    (h : ∀ x y,∃ j,Sends input P j (fun a => x=y ∨ R a x y)) (k : Nat) :
    ∃ Q : Prog N, Extend P Q (k*(2*(Fintype.card V)^2)) ∧
      ∀ x y,∃ j,Sends input Q j (fun a => Floyd (R a) pivot k x y) := by
  classical
  induction k with
  | zero => exact ⟨P,by simpa using extend_refl P,h⟩
  | succ k ih =>
    obtain ⟨Q,hQ,hs⟩ := ih
    have steps (i : V×V) (_ : i∈(univ : Finset (V×V))) (S : Prog N) (hS : Prefix Q S) :
        ∃ S', Extend S S' (2 : Nat) ∧
          ∃ j,Sends input S' j (fun a => Floyd (R a) pivot (k+1) i.1 i.2) := by
      obtain ⟨a,ha⟩ := hs i.1 (pivot k)
      obtain ⟨b,hb⟩ := hs (pivot k) i.2
      obtain ⟨c,hc⟩ := hs i.1 i.2
      obtain ⟨T,hT,t,ht⟩ := binary_and input hlen S (keep input hlen hS ha) (keep input hlen hS hb)
      obtain ⟨U,hU,j,hj⟩ := binary_or input hlen T (keep input hlen (prefix_trans hS ⟨_,hT⟩) hc) ht
      exact ⟨U,extend_trans hT hU,j,hj⟩
    obtain ⟨S,hS,hout⟩ := program_family input hlen Q univ _ _ steps
    have he : (∑ _i : V×V, (2 : Nat)) = 2*(Fintype.card V)^2 := by
      rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_prod,pow_two,mul_comm]
    rw [he] at hS
    refine ⟨S,?_,fun x y => hout (x,y) (mem_univ _)⟩
    simpa only [Nat.succ_mul] using extend_trans hQ hS

def Arc {E V : Type} (a b : E→V) (c : E→K) (u v : V×K) (e : E) : Prop :=
  ((a e=u.1 ∧ b e=v.1) ∨ (a e=v.1 ∧ b e=u.1)) ∧ u.2+c e=v.2

noncomputable def bucket {V E : Type} [Fintype E] (a b : E→V) (c : E→K) (p : (V×K)×(V×K)) :
    Finset E := by
  classical
  exact univ.filter (Arc a b c p.1 p.2)

lemma bucket_count {V E : Type} [Fintype V] [Fintype E]
    (a b : E→V) (c : E→K) : ∑ p : (V×K)×(V×K), (bucket a b c p).card ≤ 4*Fintype.card E := by
  classical
  let T := (univ : Finset ((V×K)×(V×K)))
  let S := (univ : Finset E)
  have hb (e : E) : (T.filter (fun p => Arc a b c p.1 p.2 e)).card≤4 := by
    let f (z : Bool×K) : (V×K)×(V×K) :=
      if z.1 then ((b e,z.2),(a e,z.2+c e)) else ((a e,z.2),(b e,z.2+c e))
    have hs : (T.filter (fun p => Arc a b c p.1 p.2 e)) ⊆ (univ : Finset (Bool×K)).image f := by
      rintro ⟨⟨x,i⟩,⟨y,j⟩⟩ hp
      obtain ⟨h,hj⟩ := (mem_filter.1 hp).2
      rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact mem_image.2 ⟨(false,i),mem_univ _,by simp [f,hx,hy,hj]⟩
      · exact mem_image.2 ⟨(true,i),mem_univ _,by simp [f,hx,hy,hj]⟩
    exact (card_le_card hs).trans (card_image_le.trans_eq (by simp [ZMod.card]))
  have h₁ (p : (V×K)×(V×K)) : (bucket a b c p).card = ∑ e∈S, if Arc a b c p.1 p.2 e then (1:Nat) else 0 := by
    rw [← sum_filter]
    simp [S,bucket]
  have h₂ (e : E) : (∑ p∈T, if Arc a b c p.1 p.2 e then (1:Nat) else 0) = (T.filter (fun p => Arc a b c p.1 p.2 e)).card := by
    rw [← sum_filter]
    simp
  calc
    _ = ∑ p∈T, ∑ e∈S, if Arc a b c p.1 p.2 e then (1:Nat) else 0 := sum_congr rfl (fun p _ => h₁ p)
    _ = ∑ e∈S, (T.filter (fun p => Arc a b c p.1 p.2 e)).card := by rw [sum_comm]; simp only [h₂]
    _ ≤ ∑ _e∈S, (4 : Nat) := sum_le_sum (fun e _ => hb e)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl),show S.card=Fintype.card E from card_univ,mul_comm]

lemma lift_symm {E V : Type} (a b : E→V) (c : E→K) (A : Finset E) (u v : V×K) :
    Lift a b c A u v → Lift a b c A v u := by
  rintro ⟨e,he,ha,hc⟩
  exact ⟨e,he,ha.symm,by rw [←hc,sum_cancel]⟩

lemma synth_test {X E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Nonempty V]
    {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (allowed : X→Finset E) (a b : E→V) (c : E→K) (P : Prog N)
    (open_wire : ∀ e,∃ j,Sends input P j (fun x => e∈allowed x))
    (c₀ : ∃ j,Sends input P j (fun _ => False)) (c₁ : ∃ j,Sends input P j (fun _ => True)) :
    ∃ Q, Extend P Q (16*(Fintype.card V)^3+4*Fintype.card E+Fintype.card V) ∧
      ∃ j,Sends input Q j (fun x => ∃ v,Er (Lift a b c (allowed x)) (v,0) (v,1)) := by
  classical
  let U := V×K
  let S := (univ : Finset (U×U))
  let R (x : X) := Lift a b c (allowed x)
  have boot (p : U×U) (_ : p∈S) (Q : Prog N) (hQ : Prefix P Q) :
      ∃ Q', Extend Q Q' (bucket a b c p).card ∧
        ∃ j, Sends input Q' j (fun x => p.1=p.2 ∨ R x p.1 p.2) := by
    by_cases h : p.1=p.2
    · obtain ⟨j,hj⟩ := c₁
      exact ⟨Q,extend_bound (extend_refl Q) (Nat.zero_le _),j,
        equiv_send (keep input hlen hQ hj) (fun _ => by simp [h])⟩
    · obtain ⟨z,hz⟩ := c₀
      obtain ⟨Q',hQ',o,ho⟩ := any_wires input hlen Q (bucket a b c p)
        (fun e x => e∈allowed x) ⟨z,keep input hlen hQ hz⟩ (fun e _ => by
          obtain ⟨j,hj⟩ := open_wire e
          exact ⟨j,keep input hlen hQ hj⟩)
      refine ⟨Q',hQ',o,equiv_send ho (fun x => ?_)⟩
      simp only [bucket,mem_filter,mem_univ,true_and,h,false_or,R,Lift,Arc]
      exact ⟨fun ⟨e,a,b⟩ => ⟨e,b,a⟩,fun ⟨e,a,b⟩ => ⟨e,b,a⟩⟩
  obtain ⟨P₁,hP₁,h₁⟩ := program_family input hlen P S _ (fun p => (bucket a b c p).card) boot
  have hboot : Extend P P₁ (4*Fintype.card E) := extend_bound hP₁ (bucket_count a b c)
  let base : U := (Classical.choice (inferInstance : Nonempty V),0)
  let piv : Nat→U := fun i => if h : i<Fintype.card U then (Fintype.equivFin U).symm ⟨i,h⟩ else base
  have covered (v : U) : ∃ i<Fintype.card U,piv i=v := by
    let i := Fintype.equivFin U v
    exact ⟨i.val,i.isLt,by simp [piv,i.isLt,i]⟩
  obtain ⟨P₂,hP₂,h₂⟩ := synth_floyd input hlen R piv P₁
    (fun x y => h₁ (x,y) (mem_univ _)) (Fintype.card U)
  have hsize : Fintype.card U*(2*Fintype.card U^2)=16*Fintype.card V^3 := by
    simp only [U,Fintype.card_prod,ZMod.card]
    ring
  rw [hsize] at hP₂
  have hP12 := extend_trans hboot hP₂
  have odd (v : V) : ∃ j, Sends input P₂ j (fun x => Er (R x) (v,0) (v,1)) := by
    obtain ⟨j,hj⟩ := h₂ (v,0) (v,1)
    exact ⟨j,equiv_send hj (fun x => floyd_result (R x) (lift_symm a b c (allowed x)) piv _ covered _ _)⟩
  obtain ⟨f,hf⟩ := c₀
  obtain ⟨Q,hQ,j,hj⟩ := any_wires input hlen P₂ (univ : Finset V)
    (fun v x => Er (R x) (v,0) (v,1)) ⟨f,keep input hlen ⟨_,hP12⟩ hf⟩ (fun v _ => odd v)
  rw [card_univ] at hQ
  refine ⟨Q,?_,j,equiv_send hj (by simp [R])⟩
  simpa only [Nat.add_comm (4*Fintype.card E) (16*Fintype.card V^3)] using extend_trans hP12 hQ

lemma dot_cons {d : Nat} (s : K) (v : Vec d) (u : Vec (d+1)) :
    dot (Fin.cons s v) u = u 0*s + dot v (Fin.tail u) := by
  change (∑ i, u i * Fin.cons (α:=fun _ => K) s v i) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,dot,LinearMap.coe_mk,AddHom.coe_mk,Fin.tail]

lemma split_char {X : Type} {d : Nat} (f : Vec (d+1)→X→Prop) (x : X) (u : Vec (d+1)) (b : K) :
    ((∀ v : Vec d,dot v (Fin.tail u)=b → f (Fin.cons 0 v) x) ∧
      (∀ v : Vec d,dot v (Fin.tail u)=b-u 0 → f (Fin.cons 1 v) x)) ↔
      ∀ v : Vec (d+1),dot v u=b → f v x := by
  constructor
  · intro h v hv
    have he := Fin.cons_self_tail v
    rcases scalar_cases (v 0) with h₀ | h₁
    · rw [h₀] at he
      rw [← he,dot_cons,mul_zero,zero_add] at hv
      exact he ▸ h.1 _ hv
    · rw [h₁] at he
      rw [← he,dot_cons,mul_one,add_comm] at hv
      exact he ▸ h.2 _ (eq_sub_of_add_eq hv)
  · intro h
    constructor
    · intro v hv
      apply h _
      rw [dot_cons,mul_zero,zero_add,hv]
    · intro v hv
      apply h _
      rw [dot_cons,mul_one,add_comm,hv,sub_add_cancel]

lemma synth_char {X : Type} {N : Nat} (input : X→List Bool) (hlen : ∀ x,(input x).length=N)
    (d : Nat) (P : Prog N) (f : Vec d→X→Prop)
    (h₁ : ∃ j,Sends input P j (fun _ => True)) (h : ∀ v,∃ j,Sends input P j (f v)) :
    ∃ Q, Extend P Q (2^d*(2*d)) ∧
      ∀ (u : Vec d) (b : K),∃ j,Sends input Q j (fun x => ∀ v : Vec d,dot v u=b → f v x) := by
  classical
  induction d generalizing P with
  | zero =>
    refine ⟨P,by simpa using extend_refl P,?_⟩
    intro u b
    have hzero (v : Vec 0) : v=0 := funext (fun i => Fin.elim0 i)
    have hz (v : Vec 0) : dot v u=0 := by simp [hzero v,dot]
    by_cases hb : b=0
    · obtain ⟨j,hj⟩ := h (0 : Vec 0)
      exact ⟨j,equiv_send hj (fun x => ⟨fun hf v _ => (hzero v).symm ▸ hf,
        fun hf => hf 0 ((hz _).trans hb.symm)⟩)⟩
    · obtain ⟨j,hj⟩ := h₁
      exact ⟨j,equiv_send hj (fun x => ⟨fun _ v hv => (hb (hv.symm.trans (hz v))).elim,
        fun _ => True.intro⟩)⟩
  | succ d ih =>
    obtain ⟨P₀,hP₀,h₀⟩ := ih P (fun v => f (Fin.cons 0 v)) h₁ (fun v => h _)
    obtain ⟨one,hone⟩ := h₁
    have hp : Prefix P P₀ := ⟨_,hP₀⟩
    obtain ⟨P₁,hP₁,hA⟩ := ih P₀ (fun v => f (Fin.cons 1 v)) ⟨one,keep input hlen hp hone⟩
      (fun v => by obtain ⟨j,hj⟩ := h (Fin.cons 1 v); exact ⟨j,keep input hlen hp hj⟩)
    let J := (Vec (d+1)) × K
    have combine (j : J) (_ : j∈(univ : Finset J)) (Q : Prog N) (hQ : Prefix P₁ Q) :
        ∃ Q', Extend Q Q' (1:Nat) ∧
          ∃ o,Sends input Q' o (fun x => ∀ v : Vec (d+1),dot v j.1=j.2 → f v x) := by
      obtain ⟨a,ha⟩ := h₀ (Fin.tail j.1) j.2
      obtain ⟨b,hb⟩ := hA (Fin.tail j.1) (j.2-j.1 0)
      obtain ⟨R,hR,o,ho⟩ := binary_and input hlen Q
        (keep input hlen (prefix_trans ⟨_,hP₁⟩ hQ) ha) (keep input hlen hQ hb)
      exact ⟨R,hR,o,equiv_send ho (fun x => split_char f x j.1 j.2)⟩
    obtain ⟨Q,hQ,hout⟩ := program_family input hlen P₁ univ _ _ combine
    have hcost : (∑ _i : J, (1:Nat))=2^ (d+1)*2 := by
      rw [sum_const_nat (fun _ _ => rfl),card_univ,Nat.mul_one]
      simp [J,Vec,ZMod.card]
    rw [hcost] at hQ
    refine ⟨Q,?_,fun u b => hout (u,b) (mem_univ _)⟩
    have he : 2^d*(2*d)+2^d*(2*d)+2^(d+1)*2=2^(d+1)*(2*(d+1)) := by rw [pow_succ]; ring
    rw [← he]
    exact extend_trans (extend_trans hP₀ hP₁) hQ

abbrev OpenInput (n m : Nat) := Finset (Fin m) × Finset (Fin n)

def bits {n m : Nat} (x : OpenInput n m) :=
  (List.ofFn (fun e : Fin m => decide (e∈x.1)) ++ List.ofFn (fun i : Fin n => decide (i∈x.2))) ++ [false,true]

lemma bits_len {n m : Nat} (x : OpenInput n m) : (bits x).length=m+n+2 := by simp [bits,Nat.add_assoc]

lemma ofFn_get {n : Nat} (f : Fin n→Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false=f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

lemma bits_m {n m : Nat} (x : OpenInput n m) (e : Fin m) :
    (bits x).getD e.val false=true ↔ e∈x.1 := by
  have hm : e.val < m+n := by have := e.isLt; omega
  unfold bits
  rw [List.getD_append _ _ _ _ (by simpa using hm),
    List.getD_append _ _ _ _ (by simp),ofFn_get,decide_eq_true_eq]

lemma bits_n {n m : Nat} (x : OpenInput n m) (e : Fin n) :
    (bits x).getD (m+e.val) false=true ↔ e∈x.2 := by
  have hm : m+e.val < m+n := by have := e.isLt; omega
  unfold bits
  rw [List.getD_append _ _ _ _ (by simpa using hm),List.getD_append_right _ _ _ _ (by simp),
    List.length_ofFn,Nat.add_sub_cancel_left,ofFn_get,decide_eq_true_eq]

lemma bits_tail {n m : Nat} (x : OpenInput n m) (i : Nat) :
    (bits x).getD (m+n+i) false = ([false,true] : List Bool).getD i false := by
  unfold bits
  rw [List.getD_append_right _ _ _ _ (by simp),List.length_append,List.length_ofFn,List.length_ofFn,Nat.add_sub_cancel_left]

lemma constants {n m : Nat} (P : Prog (m+n+2)) :
    Sends (bits (n:=n) (m:=m)) P (m+n) (fun _ => False) ∧
    Sends (bits (n:=n) (m:=m)) P (m+n+1) (fun _ => True) := by
  constructor
  · apply wires_in bits bits_len P _ (by omega)
    intro x
    rw [show m+n=m+n+0 by simp,bits_tail]
    decide
  · apply wires_in bits bits_len P _ (by omega)
    intro x
    rw [bits_tail]
    decide

lemma aug_sends {n m : Nat} (eligible : Finset (Fin n)) (P : Prog (m+n+2)) :
    ∀ e : Aug n m,∃ j,Sends bits P j (fun x => e∈mask eligible x.1 x.2) := by
  rintro (i | i)
  · have h : i.val < m+n+2 := by have := i.isLt; omega
    exact ⟨i.val,equiv_send (wires_in bits bits_len P _ h _ (fun x => bits_m x i)) (fun x => by simp [mask])⟩
  · by_cases hi : i∈eligible
    · have h : m+i.val < m+n+2 := by have := i.isLt; omega
      exact ⟨m+i.val,equiv_send (wires_in bits bits_len P _ h _ (fun x => bits_n x i))
        (fun x => by simp [mask,hi])⟩
    · exact ⟨m+n,equiv_send (constants P).1 (fun x => by simp [mask,hi])⟩

lemma pow_dom (n : Nat) : n+1 ≤ (n+1)^3 := by
  have h1 : 1 ≤ n+1 := by omega
  calc
    n+1 = (n+1)*1 := by rw [mul_one]
    _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h1)
    _ = _ := by ring

lemma character_circuit {n m r d : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) (E : Vec r→ₗ[K] Vec d) :
    let T (y : Vec d) (x : OpenInput n m) :=
      ∃ w∈(Reports u v p eligible x.1 x.2).map E,dot y w=1
    ∃ Q : Prog (m+n+2), Q.gs.length ≤ 2^d*(17*(n+1)^3+4*(m+n)+2*d) ∧
      ∀ (s : Vec d) (b : K),∃ j,Sends bits Q j (fun x => ∀ y : Vec d,dot y s=b → T y x) := by
  classical
  intro T
  let N := m+n+2
  let P : Prog N := ⟨[],by simp [seq]⟩
  let cost := 17*(n+1)^3+4*(m+n)
  have calc_test (y : Vec d) (_ : y∈(univ : Finset (Vec d))) (P₀ : Prog N) (_ : Prefix P P₀) :
      ∃ Q, Extend P₀ Q cost ∧ ∃ j,Sends bits Q j (T y) := by
    obtain ⟨Q,hQ,j,hj⟩ := synth_test bits bits_len (fun x : OpenInput n m => mask eligible x.1 x.2)
      (src u) (dst v) (fun e => dot y (E (label p e))) P₀ (aug_sends eligible P₀)
      ⟨_,(constants P₀).1⟩ ⟨_,(constants P₀).2⟩
    have H : 16*Fintype.card (Fin (n+1))^3+4*Fintype.card (Aug n m)+Fintype.card (Fin (n+1)) ≤ cost := by
      simp only [Fintype.card_fin,Fintype.card_sum,Aug,cost]
      have := pow_dom n
      omega
    exact ⟨Q,extend_bound hQ H,j,equiv_send hj (fun x => test_character u v p eligible x.1 x.2 E y)⟩
  obtain ⟨Q,hQ,tests⟩ := program_family bits bits_len P univ T (fun _ => cost) calc_test
  have hsum : (∑ _i : Vec d, cost)=2^d*cost := by
    rw [sum_const_nat (fun _ _ => rfl),card_univ]
    simp [Vec,ZMod.card]
  rw [hsum] at hQ
  obtain ⟨R,hR,outputs⟩ := synth_char bits bits_len d Q T ⟨_,(constants Q).2⟩ (fun y => tests y (mem_univ _))
  obtain ⟨l,hl,hcost⟩ := extend_trans hQ hR
  refine ⟨R,?_,outputs⟩
  rw [hl]
  change l.length ≤ 2^d*(cost+2*d)
  rw [Nat.mul_add]
  exact hcost

lemma inductive_result {n m r : Nat} (u v : Fin m→Fin n) (p : Fin r→Finset (Fin m))
    (eligible : Finset (Fin n)) :
    let D := (report_words u v p eligible).card
    ∃ (C : Circuit) (tap : Finset (Fin r)→Nat), Monotone2 C ∧ ReadsBack (m+n+2) C ∧
      C.size ≤ D*(17*(n+1)^3+4*(m+n)+2*Nat.log2 D) ∧
      C.output=tap ∅ ∧ (∀ w,tap w < m+n+2+C.size) ∧
      ∀ (x : OpenInput n m) w,
        (C.wires (bits x)).getD (tap w) false=true ↔
          ∃ F : Finset (Fin m),F⊆x.1 ∧ bd u v F⊆eligible∩x.2 ∧ word p F=w := by
  classical
  intro D
  let W := Reports u v p eligible univ univ
  obtain ⟨d,E,hinj,hcard⟩ := coordinate_exists W
  have hD : D=2^d := (count_reports u v p eligible).symm.trans hcard
  obtain ⟨Q,hsize,hW⟩ := character_circuit u v p eligible E
  have outputs (s : Vec d) : ∃ j,Sends bits Q j (fun x => s∈(Reports u v p eligible x.1 x.2).map E) := by
    obtain ⟨j,hj⟩ := hW s 1
    exact ⟨j,equiv_send hj (fun x => (dual_iff d ((Reports u v p eligible x.1 x.2).map E) s).symm)⟩
  choose out hout using outputs
  let tap (w : Finset (Fin r)) := if indicator w∈W then out (E (indicator w)) else m+n
  let C : Circuit := ⟨Q.gs,tap ∅⟩
  obtain ⟨hMono,hReads⟩ := circuit_of_ok Q.ok (tap ∅)
  refine ⟨C,tap,hMono,hReads,?_,rfl,?_,?_⟩
  · rw [hD,Nat.log2_two_pow]
    exact hsize
  · intro w
    by_cases h : indicator w∈W
    · simpa only [tap,ite_eq_left h,C,Circuit.size] using (hout (E (indicator w))).1
    · simp only [tap,ite_eq_right h,C,Circuit.size]
      omega
  · intro x w
    rw [← report_iff u v p eligible x.1 x.2 w]
    by_cases hw : indicator w∈W
    · have he := (hout (E (indicator w))).2 x
      change (run Q.gs (bits x)).getD (tap w) false=true ↔ _
      simp only [tap,ite_eq_left hw]
      rw [he]
      constructor
      · rintro ⟨z,hz,heq⟩
        have hzw : z∈W := report_mono u v p eligible x.1 x.2 hz
        exact (hinj hzw hw heq) ▸ hz
      · intro h
        exact ⟨_,h,rfl⟩
    · change (run Q.gs (bits x)).getD (tap w) false=true ↔ _
      simp only [tap,ite_eq_right hw]
      exact (constants Q).1.2 x |>.trans (iff_false_intro (fun hh => hw (report_mono u v p eligible x.1 x.2 hh))).symm

end PEqualNP.Outside.L_lib_1588_aux

theorem PEqualNP.Outside.L_lib_1588 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m r : Nat) (u v : Fin m → Fin n) (eligible : Finset (Fin n))
    (probe : Fin r → Finset (Fin m)),
let bd := fun (F : Finset (Fin m)) => Finset.univ.filter (fun i : Fin n =>
  ((F.filter (fun e => u e = i)).card + (F.filter (fun e => v e = i)).card) % 2 = 1)
 let word := fun (F : Finset (Fin m)) => Finset.univ.filter
  (fun j : Fin r => (F ∩ probe j).card % 2 = 1)
 let D := (((Finset.univ : Finset (Finset (Fin m))).filter
  (fun F => bd F ⊆ eligible)).image word).card
 ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Finset (Fin r) → Nat),
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (m+n+2) C ∧
  C.size ≤ D * (17*(n+1)^3 + 4*(m+n) + 2*Nat.log2 D) ∧
  C.output = tap ∅ ∧ (∀ w, tap w < m+n+2+C.size) ∧
  ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
    let ws := C.wires (List.ofFn (fun e : Fin m => decide (e ∈ A)) ++
      List.ofFn (fun i : Fin n => decide (i ∈ B)) ++ [false,true])
    ∀ w, ws.getD (tap w) false = true ↔
      ∃ F : Finset (Fin m), F ⊆ A ∧ bd F ⊆ eligible ∩ B ∧ word F = w := by
  classical
  intro n m r u v eligible probe bd word D
  obtain ⟨C,tap,hM,hB,hs,ho,ht,hr⟩ := PEqualNP.Outside.L_lib_1588_aux.inductive_result u v probe eligible
  have hbd (F : Finset (Fin m)) : bd F=PEqualNP.Outside.L_lib_1588_aux.bd u v F := by
    ext i
    simp only [bd,PEqualNP.Outside.L_lib_1588_aux.bd,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.of_eq (congrArg₂ (fun a b : Finset (Fin m) => (a.card+b.card) % 2=1)
      (Finset.filter_congr_decidable ..) (Finset.filter_congr_decidable ..))
  have hword (F : Finset (Fin m)) : word F=PEqualNP.Outside.L_lib_1588_aux.word probe F := by
    ext j
    simp only [word,PEqualNP.Outside.L_lib_1588_aux.word,Finset.mem_filter,Finset.mem_univ,true_and]
    refine Iff.of_eq (congrArg (fun S : Finset (Fin m) => S.card % 2=1) ?_)
    ext i
    simp only [Finset.mem_inter]
  have hD : D=(PEqualNP.Outside.L_lib_1588_aux.report_words u v probe eligible).card := by
    unfold D
    apply congrArg Finset.card
    ext w
    simp only [PEqualNP.Outside.L_lib_1588_aux.report_words,Finset.mem_image,
      Finset.mem_filter,Finset.mem_univ,true_and,hbd,hword]
  refine ⟨C,tap,hM,hB,hD.symm ▸ hs,ho,ht,?_⟩
  intro A B ws w
  have dec_same (p : Prop) (s t : Decidable p) : @decide p s=@decide p t := by
    rw [Subsingleton.elim s t]
  have he : ws=C.wires (PEqualNP.Outside.L_lib_1588_aux.bits (A,B)) := by
    unfold ws PEqualNP.Outside.L_lib_1588_aux.bits
    congr 3 <;> apply congrArg List.ofFn <;> funext i <;> exact dec_same _ _ _
  rw [he]
  simpa only [hbd,hword,Finset.subset_iff,Finset.mem_inter] using hr (A,B) w

