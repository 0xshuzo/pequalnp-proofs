import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1685_aux

noncomputable section

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev T (k : ℕ) := Fin k → Bool

def bx {A : Type} (f g : A → Bool) : A → Bool := fun i => Bool.xor (f i) (g i)

theorem bx_cancel {A : Type} (f g : A → Bool) : bx f (bx f g) = g := by
  funext i
  unfold bx
  cases f i <;> cases g i <;> rfl

def pairTwist (f : Fin 2 → Bool) : Fin 2 → Bool := ![f 1, Bool.xor (f 0) (f 1)]
def tripleTwist (f : Fin 3 → Bool) : Fin 3 → Bool :=
  ![f 1, f 2, Bool.xor (f 0) (f 1)]

theorem pair_inj : Function.Injective pairTwist := by decide +kernel
theorem triple_inj : Function.Injective tripleTwist := by decide +kernel
theorem pair_bx_inj : Function.Injective (fun f => bx f (pairTwist f)) := by decide +kernel
theorem triple_bx_inj : Function.Injective (fun f => bx f (tripleTwist f)) := by decide +kernel

def tailStart (m : ℕ) := m+3*(m%2)
def countPairs (k m : ℕ) := k/2-tailStart m/2

-- The quotient uses adjacent pairs and, if its dimension is odd, one initial triple.
abbrev Free (k m : ℕ) := Fin m ⊕ Fin (k%2)
abbrev Core (k m : ℕ) := (Fin (m%2) × Fin 3) ⊕ (Fin (countPairs k m) × Fin 2)
abbrev Code (k m : ℕ) := Free k m ⊕ Core k m

def rowNum {k m : ℕ} : Code k m → ℕ
  | .inl (.inl i) => i.val
  | .inl (.inr i) => 2*(k/2)+i.val
  | .inr (.inl (_,i)) => m+i.val
  | .inr (.inr (j,i)) => tailStart m + 2*j.val+i.val

theorem row_lt {k m : ℕ} (hm : m+4≤k) (a : Code k m) : rowNum a < k := by
  rcases a with (a|a) | (⟨j,i⟩|⟨j,i⟩)
  · simp only [rowNum]; omega
  · simp only [rowNum]; omega
  · simp only [rowNum]; omega
  · have hj := j.isLt
    have hi := i.isLt
    unfold countPairs at hj
    simp only [rowNum,tailStart] at *
    omega

theorem row_inj {k m : ℕ} (hm : m+4≤k) : Function.Injective (@rowNum k m) := by
  intro a b hab
  rcases a with (a|a) | (⟨j,i⟩|⟨j,i⟩) <;> rcases b with (b|b) | (⟨l,h⟩|⟨l,h⟩)
  all_goals simp only [rowNum,tailStart] at hab
  all_goals first | have := a.isLt | have := j.isLt
  all_goals first | have := b.isLt | have := l.isLt
  all_goals try (have := i.isLt)
  all_goals try (have := h.isLt)
  all_goals try (unfold countPairs at *)
  all_goals try (unfold tailStart at *)
  all_goals try (exact False.elim (by omega))
  · have he : a=b := Fin.ext (by omega)
    subst b
    rfl
  · have he : a=b := Fin.ext (by omega)
    subst b
    rfl
  · have he : j=l := Fin.ext (by omega)
    have he' : i=h := Fin.ext (by omega)
    subst l h
    rfl
  · have he : j=l := Fin.ext (by omega)
    have he' : i=h := Fin.ext (by omega)
    subst l h
    rfl

theorem code_card {k m : ℕ} (hm : m+4≤k) : Fintype.card (Code k m)=k := by
  rw [←Nat.card_eq_fintype_card]
  simp only [Code,Free,Core,Nat.card_sum,Nat.card_prod,Nat.card_fin,countPairs,tailStart]
  omega

def rowEquiv {k m : ℕ} (hm : m+4≤k) : Code k m ≃ Fin k := by
  let f : Code k m → Fin k := fun a => ⟨rowNum a,row_lt hm a⟩
  have hi : Function.Injective f := fun _ _ h => row_inj hm (congrArg Fin.val h)
  have h := Fintype.bijective_iff_injective_and_card (f := f)
  exact Equiv.ofBijective f (h.mpr ⟨hi,by rw [code_card hm,Fintype.card_fin]⟩)

def core {k m : ℕ} (hm : m+4≤k) (f : T k) : Core k m → Bool :=
  fun i => f (rowEquiv hm (.inr i))

def free {k m : ℕ} (hm : m+4≤k) (f : T k) : Free k m → Bool :=
  fun i => f (rowEquiv hm (.inl i))

def fill {k m : ℕ} (hm : m+4≤k) (u : Free k m → Bool) (v : Core k m → Bool) : T k :=
  fun i => Sum.elim u v ((rowEquiv hm).symm i)

theorem fill_free {k m : ℕ} (hm : m+4≤k) (u : Free k m → Bool) (v : Core k m → Bool) :
    free hm (fill hm u v) = u := by funext i; simp [free,fill]

theorem fill_core {k m : ℕ} (hm : m+4≤k) (u : Free k m → Bool) (v : Core k m → Bool) :
    core hm (fill hm u v) = v := by funext i; simp [core,fill]

theorem eq_parts {k m : ℕ} (hm : m+4≤k) {f g : T k}
    (hf : free hm f=free hm g) (hc : core hm f=core hm g) : f=g := by
  funext i
  obtain ⟨j,rfl⟩ := (rowEquiv hm).surjective i
  rcases j with j|j
  · exact congrFun hf j
  · exact congrFun hc j

def twist {k m : ℕ} (f : Core k m → Bool) : Core k m → Bool
  | .inl ⟨j,i⟩ => tripleTwist (fun h => f (.inl (j,h))) i
  | .inr ⟨j,i⟩ => pairTwist (fun h => f (.inr (j,h))) i

theorem twist_inj {k m : ℕ} : Function.Injective (@twist k m) := by
  intro f g h
  funext a
  rcases a with ⟨j,i⟩|⟨j,i⟩
  · have he : tripleTwist (fun i => f (.inl (j,i))) = tripleTwist (fun i => g (.inl (j,i))) :=
      funext fun i => congrFun h (.inl (j,i))
    exact congrFun (triple_inj he) i
  · have he : pairTwist (fun i => f (.inr (j,i))) = pairTwist (fun i => g (.inr (j,i))) :=
      funext fun i => congrFun h (.inr (j,i))
    exact congrFun (pair_inj he) i

theorem twist_bx_inj {k m : ℕ} : Function.Injective (fun f : Core k m → Bool => bx f (twist f)) := by
  intro f g h
  funext a
  rcases a with ⟨j,i⟩|⟨j,i⟩
  · exact congrFun (triple_bx_inj (funext fun i => congrFun h (.inl (j,i)))) i
  · exact congrFun (pair_bx_inj (funext fun i => congrFun h (.inr (j,i)))) i

theorem twist_surj {k m : ℕ} : Function.Surjective (@twist k m) :=
  Finite.surjective_of_injective twist_inj

theorem twist_bx_surj {k m : ℕ} : Function.Surjective (fun f : Core k m → Bool => bx f (twist f)) :=
  Finite.surjective_of_injective twist_bx_inj

def adj {k m : ℕ} (hm : m+4≤k) (f g : T k) : Prop := twist (core hm f) = core hm g

noncomputable def adjSet {k m : ℕ} (hm : m+4≤k) : Finset (T k × T k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun z => adj hm z.1 z.2)

theorem adj_mem {k m : ℕ} (hm : m+4≤k) (z : T k × T k) :
    z∈adjSet hm ↔ adj hm z.1 z.2 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [adjSet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem fiber_card {A B : Type} [Fintype A] [Fintype B] (S : Finset A) (p : A → Prop)
    [DecidablePred p] (f : A → B)
    (hi : Set.InjOn f {a | a∈S ∧ p a}) (hs : ∀ b, ∃ a∈S, p a ∧ f a=b) :
    (S.filter p).card = Fintype.card B := by
  let F : ↥(S.filter p) → B := fun a => f a.val
  have inj : Function.Injective F := fun a b e => Subtype.ext
    (hi (Finset.mem_filter.mp a.property) (Finset.mem_filter.mp b.property) e)
  have surj : Function.Surjective F := fun b => by
    obtain ⟨a,ha,hp,he⟩ := hs b
    exact ⟨⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩⟩,he⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective F ⟨inj,surj⟩)

theorem stats {k m : ℕ} (hm : m+4≤k) (f : T k) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((adjSet hm).filter (fun z => z.1 = f)).card = 2^(m+k%2) ∧
    ((adjSet hm).filter (fun z => z.2 = f)).card = 2^(m+k%2) ∧
    ((adjSet hm).filter (fun z => bx z.1 z.2 = f)).card = 2^(m+k%2) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hB : Fintype.card (Free k m → Bool) = 2^(m+k%2) := by
    simp [Fintype.card_fun]
  constructor
  · rw [←hB]
    apply fiber_card _ _ (fun z => free hm z.2)
    · intro ⟨a,b⟩ ⟨ha,he⟩ ⟨c,d⟩ ⟨hc,he'⟩ hf
      change a=f at he
      change c=f at he'
      subst a c
      have hb := (adj_mem hm (f,b)).mp ha
      have hd := (adj_mem hm (f,d)).mp hc
      exact Prod.ext rfl (eq_parts hm hf (hb.symm.trans hd))
    · intro u
      let a := fill hm u (twist (core hm f))
      exact ⟨(f,a),(adj_mem _ _).mpr (fill_core _ _ _).symm,rfl,fill_free _ _ _⟩
  constructor
  · rw [←hB]
    apply fiber_card _ _ (fun z => free hm z.1)
    · intro ⟨a,b⟩ ⟨ha,he⟩ ⟨c,d⟩ ⟨hc,he'⟩ hf
      change b=f at he
      change d=f at he'
      subst b d
      have hb := (adj_mem hm (a,f)).mp ha
      have hd := (adj_mem hm (c,f)).mp hc
      exact Prod.ext (eq_parts hm hf (twist_inj (hb.trans hd.symm))) rfl
    · intro u
      obtain ⟨v,hv⟩ := twist_surj (core hm f)
      let a := fill hm u v
      exact ⟨(a,f),(adj_mem _ _).mpr ((congrArg twist (fill_core _ _ _)).trans hv),
        rfl,fill_free _ _ _⟩
  · rw [←hB]
    apply fiber_card _ _ (fun z => free hm z.1)
    · intro ⟨a,b⟩ ⟨ha,he⟩ ⟨c,d⟩ ⟨hc,he'⟩ hf
      change bx a b=f at he
      change bx c d=f at he'
      have hb : core hm b = twist (core hm a) := ((adj_mem _ _).mp ha).symm
      have hd : core hm d = twist (core hm c) := ((adj_mem _ _).mp hc).symm
      have e₁ : bx (core hm a) (core hm b) = core hm f := congrArg (core hm) he
      have e₂ : bx (core hm c) (core hm d) = core hm f := congrArg (core hm) he'
      rw [hb] at e₁
      rw [hd] at e₂
      have h : a=c := eq_parts hm hf (twist_bx_inj (e₁.trans e₂.symm))
      subst c
      have hbd := congrArg (bx a) (he.trans he'.symm)
      rw [bx_cancel,bx_cancel] at hbd
      exact Prod.ext rfl hbd
    · intro u
      obtain ⟨v,hv⟩ := twist_bx_surj (core hm f)
      let a := fill hm u v
      have hA : core hm a=v := fill_core _ _ _
      let b := bx a f
      have hB : core hm b = twist (core hm a) := by
        change bx (core hm a) (core hm f) = twist (core hm a)
        rw [hA,←hv,bx_cancel]
      exact ⟨(a,b),(adj_mem _ _).mpr hB.symm,bx_cancel _ _,fill_free _ _ _⟩

open Finset

def raw (k t : ℕ) (a : Fin k) : List Bool :=
  List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]

def evalGate (s : List Bool) (g : Gate) :=
  s++[g.op.eval (g.inputs.map (fun i => s.getD i false))]

def vals (G : List Gate) (s : List Bool) := G.foldl evalGate s

theorem raw_len {k t : ℕ} (a : Fin k) : (raw k t a).length=t+2 := by simp [raw]

theorem val_len (s : List Bool) (G : List Gate) : (vals G s).length=s.length+G.length := by
  induction G generalizing s with
  | nil => simp [vals]
  | cons g G ih =>
    simp only [vals,List.foldl_cons]
    rw [show List.foldl evalGate (evalGate s g) G=vals G (evalGate s g) by rfl,ih]
    simp [evalGate,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem vals_app (s : List Bool) (G H : List Gate) :
    vals (G++H) s=vals H (vals G s) := by simp [vals,List.foldl_append]

theorem val_prefix (s : List Bool) (G : List Gate) : s <+: vals G s := by
  induction G generalizing s with
  | nil => exact List.prefix_rfl
  | cons g G ih =>
    have he : s <+: evalGate s g := ⟨[_],rfl⟩
    exact he.trans (ih (evalGate s g))

theorem val_old (s : List Bool) (G : List Gate) (i : ℕ) (hi : i < s.length) :
    (vals G s).getD i false=s.getD i false := by
  obtain ⟨E,hE⟩ := val_prefix s G
  rw [←hE,List.getD_append _ _ _ _ hi]

def good (n : ℕ) (G : List Gate) :=
  FanInTwo (⟨G,0⟩ : Circuit) ∧ ReadsBack n (⟨G,0⟩ : Circuit)

def extend (n : ℕ) (G H : List Gate) (s : ℕ) :=
  ∃ E : List Gate,H=G++E ∧ good (n+G.length) E ∧ E.length ≤ s

theorem good_append {n : ℕ} {G H : List Gate} (hG : good n G) (hH : good (n+G.length) H) :
    good n (G++H) := by
  obtain ⟨hb,hr⟩ := hG
  obtain ⟨hb',hr'⟩ := hH
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (hb g) (hb' g)
  · intro j hj i hi
    change j < (G++H).length at hj
    change i∈((G++H).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < G.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hr j h i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      simp only [List.length_append] at hj
      have hJ := hr' (j-G.length) (by change j-G.length < H.length; omega) i hi
      omega

theorem extend_zero (n : ℕ) (G : List Gate) : extend n G G 0 :=
  ⟨[],by simp,by simp [good,FanInTwo,ReadsBack],le_rfl⟩

theorem extend_trans {n a b : ℕ} {G H J : List Gate}
    (h : extend n G H a) (h' : extend n H J b) : extend n G J (a+b) := by
  obtain ⟨E,rfl,he,ha⟩ := h
  obtain ⟨F,rfl,hf,hb⟩ := h'
  have hG : good (n+G.length+E.length) F := by simpa [Nat.add_assoc] using hf
  exact ⟨E++F,by rw [List.append_assoc],good_append he hG,by simpa using Nat.add_le_add ha hb⟩

theorem extend_cost {n a b : ℕ} {G H : List Gate} (h : extend n G H a) (hb : a≤b) :
    extend n G H b := by obtain ⟨E,hE,hD,hL⟩ := h; exact ⟨E,hE,hD,hL.trans hb⟩

def Has {k : ℕ} (t : ℕ) (G : List Gate) (f : T k) :=
  ∃ i < t+2+G.length, ∀ a, (vals G (raw k t a)).getD i false=f a

theorem moved {k t s : ℕ} {G H : List Gate} {f : T k}
    (h : extend (t+2) G H s) (hf : Has t G f) : Has t H f := by
  obtain ⟨E,rfl,_,_⟩ := h
  obtain ⟨i,hi,hs⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun a => ?_⟩
  rw [vals_app,val_old _ _ _ (by rw [val_len,raw_len]; exact hi),hs]

theorem has_initial {k t : ℕ} (G : List Gate) {f : T k}
    (i : ℕ) (hi : i<t+2) (hf : ∀ a, (raw k t a).getD i false=f a) : Has t G f :=
  ⟨i,by omega,fun a => (val_old _ _ _ (by rw [raw_len]; exact hi)).trans (hf a)⟩

theorem has_input (k t : ℕ) (G : List Gate) (j : Fin t) :
    Has t G (fun a : Fin k => a.val.testBit j.val) := by
  refine has_initial G j.val (by have := j.isLt; omega) (fun a => ?_)
  unfold raw
  rw [List.getD_append _ _ _ _ (by simpa using j.isLt)]
  simp [List.getD_eq_getElem?_getD,j.isLt]

theorem has_const (k t : ℕ) (G : List Gate) (b : Bool) : Has t G (fun _ : Fin k => b) := by
  refine has_initial G (t+b.toNat) (by cases b <;> simp <;> omega) (fun a => ?_)
  unfold raw
  rw [List.getD_append_right _ _ _ _ (by simp)]
  have he : t+b.toNat-(List.ofFn (fun j : Fin t => a.val.testBit j.val)).length=b.toNat := by simp
  rw [he]
  cases b <;> rfl

theorem select_taps {k t : ℕ} {G : List Gate} (fs : List (T k)) (h : ∀ f∈fs,Has t G f) :
    ∃ is : List ℕ,is.length=fs.length ∧ (∀ i∈is,i < t+2+G.length) ∧
      ∀ a,is.map (fun i => (vals G (raw k t a)).getD i false)=fs.map (fun f => f a) := by
  induction fs with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨j,hj,hJ⟩ := h f (List.mem_cons_self ..)
    obtain ⟨l,hl,ha,hS⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨j::l,by simp [hl],?_,fun a => by simp only [List.map_cons,hJ,hS]⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hj
    · exact ha _ hi

theorem one_gate {k t : ℕ} (G : List Gate) (o : GateOp)
    (ho : o=.and ∨ o=.or ∨ o=.not) (fs : List (T k)) (hf : fs.length≤2)
    (hF : ∀ f∈fs,Has t G f) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => o.eval (fs.map (fun f => f a))) := by
  obtain ⟨is,hi,hs,hV⟩ := select_taps fs hF
  let g : Gate := ⟨o,is⟩
  have hG : good (t+2+G.length) [g] := by
    constructor
    · intro h hh
      have he := List.mem_singleton.mp hh
      subst h
      exact ⟨by rcases ho with rfl|rfl|rfl <;> simp [g],by simpa [g,hi] using hf⟩
    · intro j hj i hI
      have he : j=0 := by change j<1 at hj; omega
      subst j
      exact hs i hI
  refine ⟨G++[g],⟨[g],rfl,hG,le_rfl⟩,⟨t+2+G.length,by simp,fun a => ?_⟩⟩
  rw [vals_app]
  change (evalGate (vals G (raw k t a)) g).getD _ false=_
  unfold evalGate
  rw [List.getD_append_right _ _ _ _ (by rw [val_len,raw_len])]
  have he : t+2+G.length-(vals G (raw k t a)).length=0 := by rw [val_len,raw_len,Nat.sub_self]
  rw [he]
  exact congrArg o.eval (hV a)

theorem same_tap {k t : ℕ} {G : List Gate} {f g : T k} (hf : Has t G f) (h : ∀ a,f a=g a) :
    Has t G g := funext h ▸ hf

theorem and_tap {k t : ℕ} {G : List Gate} {f g : T k} (hf : Has t G f) (hg : Has t G g) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => f a && g a) := by
  simpa [GateOp.eval] using one_gate G .and (Or.inl rfl) [f,g] (by simp)
    (by intro f h; simp at h; rcases h with rfl|rfl <;> assumption)

theorem or_tap {k t : ℕ} {G : List Gate} {f g : T k} (hf : Has t G f) (hg : Has t G g) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => f a || g a) := by
  simpa [GateOp.eval] using one_gate G .or (Or.inr (Or.inl rfl)) [f,g] (by simp)
    (by intro f h; simp at h; rcases h with rfl|rfl <;> assumption)

theorem not_tap {k t : ℕ} {G : List Gate} {f : T k} (hf : Has t G f) :
    ∃ H,extend (t+2) G H 1 ∧ Has t H (fun a => !(f a)) := by
  simpa [GateOp.eval] using one_gate G .not (Or.inr (Or.inr rfl)) [f] (by simp) (by simpa)

theorem xor_tap {k t : ℕ} {G : List Gate} {f h : T k} (hf : Has t G f) (hh : Has t G h) :
    ∃ J,extend (t+2) G J 4 ∧ Has t J (bx f h) := by
  obtain ⟨A,hA,hO⟩ := or_tap hf hh
  obtain ⟨B,hB,hD⟩ := and_tap (moved hA hf) (moved hA hh)
  obtain ⟨C,hC,hN⟩ := not_tap hD
  obtain ⟨J,hJ,hF⟩ := and_tap (moved (extend_trans hB hC) hO) hN
  exact ⟨J,extend_trans (extend_trans (extend_trans hA hB) hC) hJ,
    same_tap hF (fun a => by unfold bx; cases f a <;> cases h a <;> decide)⟩

theorem mux_tap {k t : ℕ} {G : List Gate} {c f g : T k}
    (hc : Has t G c) (hf : Has t G f) (hg : Has t G g) :
    ∃ J,extend (t+2) G J 4 ∧ Has t J (fun i => if c i then f i else g i) := by
  obtain ⟨A,hA,hN⟩ := not_tap hc
  obtain ⟨B,hB,hF⟩ := and_tap (moved hA hc) (moved hA hf)
  obtain ⟨C,hC,hG⟩ := and_tap (moved hB hN) (moved (extend_trans hA hB) hg)
  obtain ⟨J,hJ,hV⟩ := or_tap (moved hC hF) hG
  exact ⟨J,extend_trans (extend_trans (extend_trans hA hB) hC) hJ,
    same_tap hV (fun i => by cases c i <;> simp)⟩

theorem batch {α : Type} {k t : ℕ} (xs : Finset α) (F : α→T k) (a : α→ℕ)
    (G : List Gate) (h : ∀ i∈xs,∀ H u, extend (t+2) G H u →
      ∃ J,extend (t+2) H J (a i) ∧ Has t J (F i)) :
    ∃ H,extend (t+2) G H (∑ i∈xs,a i) ∧ ∀ i∈xs, Has t H (F i) := by
  classical
  induction xs using Finset.induction_on with
  | empty => exact ⟨G,by simpa using extend_zero (t+2) G,by simp⟩
  | insert i xs hi ih =>
    obtain ⟨H,hH,hT⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨J,hJ,hF⟩ := h i (mem_insert_self _ _) H _ hH
    refine ⟨J,by simpa only [sum_insert hi,Nat.add_comm] using extend_trans hH hJ,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hF
    · exact moved hJ (hT _ hj)

noncomputable def sumOr {α : Type} {k : ℕ} (xs : Finset α) (F : α→T k) : T k :=
  fun x => decide (∃ i∈xs,F i x=true)

theorem append_or {α : Type} {k t : ℕ} (xs : Finset α) (F : α→T k) (G : List Gate)
    (h : ∀ i∈xs,Has t G (F i)) :
    ∃ H,extend (t+2) G H xs.card ∧ Has t H (sumOr xs F) := by
  classical
  induction xs using Finset.induction_on with
  | empty =>
    exact ⟨G,by simpa using extend_zero (t+2) G,same_tap (has_const k t G false) (by intro; simp [sumOr])⟩
  | insert i xs hi ih =>
    obtain ⟨H,hH,hO⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨J,hJ,hF⟩ := or_tap (moved hH (h i (mem_insert_self _ _))) hO
    refine ⟨J,by simpa only [card_insert_of_notMem hi] using extend_trans hH hJ,same_tap hF (fun x => ?_)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,sumOr,decide_eq_true_eq,mem_insert]
    aesop

theorem append_patterns {α : Type} {k t : ℕ} (xs : Finset α) (F : α→T k) (G : List Gate)
    (h : ∀ i∈xs,Has t G (F i)) :
    ∃ H,extend (t+2) G H (2^xs.card-1) ∧ ∀ S⊆xs,Has t H (sumOr S F) := by
  classical
  induction xs using Finset.induction_on with
  | empty =>
    refine ⟨G,by simpa using extend_zero (t+2) G,fun S h => ?_⟩
    have he : S=∅ := subset_empty.mp h
    subst S
    exact same_tap (has_const k t G false) (fun x => by simp [sumOr])
  | insert i xs hi ih =>
    obtain ⟨H,hH,hS⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    let U := xs.powerset
    let P (S : Finset α) := sumOr (insert i S) F
    have hu (S : Finset α) (hU : S∈U) (J : List Gate) (s : ℕ) (hJ : extend (t+2) H J s) :
        ∃ L,extend (t+2) J L 1 ∧ Has t L (P S) := by
      obtain ⟨L,hL,hF⟩ := or_tap (moved (extend_trans hH hJ) (h i (mem_insert_self _ _)))
        (moved hJ (hS _ (mem_powerset.mp hU)))
      refine ⟨L,hL,same_tap hF (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,P,sumOr,decide_eq_true_eq,mem_insert]
      aesop
    obtain ⟨J,hJ,hU⟩ := batch U P (fun _ => 1) H hu
    refine ⟨J,?_ ,fun S h' => ?_⟩
    · have he : (∑ _a∈U,(1:ℕ))=2^xs.card := by simp [U]
      rw [he] at hJ
      refine extend_cost (extend_trans hH hJ) ?_
      rw [card_insert_of_notMem hi,pow_succ]
      have hh : 0 < 2^xs.card := by positivity
      omega
    · by_cases hm : i∈S
      · have hE : S.erase i ∈ U := mem_powerset.mpr (fun a ha =>
          (mem_insert.mp (h' (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1)
        have he := hU (S.erase i) hE
        simpa only [P,insert_erase hm] using he
      · exact moved hJ (hS _ (fun a ha => (mem_insert.mp (h' ha)).resolve_left (fun e => hm (e ▸ ha))))

noncomputable def minterm {k : ℕ} (bs : ℕ→T k) {a : ℕ} (f : Fin a→Bool) : T k :=
  fun x => decide (∀ i : Fin a,bs i.val x=f i)

theorem selector_family {k t : ℕ} (bs : ℕ→T k) (a : ℕ) (G : List Gate)
    (hB : ∀ j < a,Has t G (bs j) ∧ Has t G (fun p => !(bs j p))) :
    ∃ H,extend (t+2) G H (2*(2^a-1)) ∧ ∀ f : Fin a→Bool,Has t H (minterm bs f) := by
  classical
  induction a with
  | zero =>
    refine ⟨G,by simpa using extend_zero (t+2) G,fun f => ?_⟩
    exact same_tap (has_const k t G true) (fun x => by simp [minterm])
  | succ a ih =>
    obtain ⟨H,hH,hF⟩ := ih (fun j hj => hB j (hj.trans (Nat.lt_succ_self _)))
    let S : Finset (Fin (a+1)→Bool) := univ
    let F := fun f : Fin (a+1)→Bool => minterm bs f
    have grow (f : Fin (a+1)→Bool) (_ : f∈S) (J : List Gate) (c : ℕ) (hJ : extend (t+2) H J c) :
        ∃ L,extend (t+2) J L 1 ∧ Has t L (F f) := by
      let b := f (Fin.last a)
      let fs : Fin a→Bool := fun j => f j.castSucc
      have hf : Has t J (minterm bs fs) := moved hJ (hF fs)
      have hb : Has t J (fun p => if b then bs a p else !(bs a p)) := by
        have h := hB a (Nat.lt_succ_self a)
        cases he : b
        · simpa [he] using moved (extend_trans hH hJ) h.2
        · simpa [he] using moved (extend_trans hH hJ) h.1
      obtain ⟨L,hL,hP⟩ := and_tap hf hb
      refine ⟨L,hL,same_tap hP (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,F,minterm,decide_eq_true_eq]
      have hb' : (if b then bs a x else !(bs a x))=true ↔ bs a x=b := by cases b <;> cases bs a x <;> decide
      rw [hb']
      refine ⟨fun ⟨hl,hr⟩ j => Fin.lastCases hr (fun i => hl i) j,fun h => ⟨fun i => h i.castSucc,h (Fin.last a)⟩⟩
    obtain ⟨J,hJ,hS⟩ := batch S F (fun _ => 1) H grow
    have hs : (∑ _j∈S,(1:ℕ))=2^(a+1) := by simp [S]
    rw [hs] at hJ
    refine ⟨J,extend_cost (extend_trans hH hJ) ?_,fun f => hS f (mem_univ _)⟩
    have hn : 0 < 2^a := by positivity
    rw [pow_succ] at *
    omega

theorem bits_inj {a u v : ℕ} (hu : u < 2^a) (hv : v < 2^a)
    (h : ∀ j : Fin a,u.testBit j.val=v.testBit j.val) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<a
  · exact h ⟨j,hj⟩
  · have hP : 2^a≤2^j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hu.trans_le hP),Nat.testBit_eq_false_of_lt (hv.trans_le hP)]

theorem residue_bit {u j x : ℕ} (hj : j<u) :
    (x%2^u).testBit j=x.testBit j := by rw [Nat.testBit_mod_two_pow]; simp [hj]

theorem quotient_bit (u j x : ℕ) :
    (x/2^u).testBit j=x.testBit (u+j) := by
  rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

theorem interval_card {B w : ℕ} (V : Finset (Fin B)) (g : ℕ)
    (h : ∀ x∈V,x.val/w=g) (hw : 0 < w) : V.card≤w := by
  let J (x : Fin B) := x.val % w
  have hm (x : Fin B) : J x<w := Nat.mod_lt _ hw
  have hi : Set.InjOn J (V:Set (Fin B)) := by
    intro a ha b hb he
    have h₁ := Nat.mod_add_div a.val w
    have h₂ := Nat.mod_add_div b.val w
    change a.val % w = b.val % w at he
    rw [h a ha,he] at h₁
    rw [h b hb] at h₂
    exact Fin.ext (h₁.symm.trans h₂)
  have hS : V.image J⊆Finset.range w := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hm a)
  have hC := card_le_card hS
  rwa [card_image_of_injOn hi,card_range] at hC

theorem group_or {k t α β : ℕ}
    (Q : Fin k→Fin α) (R : Fin k→Fin β) (H : Finset (Fin α)) (D : Finset (Fin β))
    (f : Fin α→Fin β→Bool) (G : List Gate)
    (hQ : ∀ a∈H,Has t G (fun p => decide (Q p=a)))
    (hR : ∀ b∈D,Has t G (fun p => decide (R p=b))) :
    ∃ J,extend (t+2) G J (H.card+3*2^D.card) ∧
      Has t J (fun p => decide (Q p∈H ∧ R p∈D ∧ f (Q p) (R p)=true)) := by
  classical
  let P := D.powerset
  let part (a : Fin α) := D.filter (fun b => f a b)
  let pre (a : Fin α) : T k := fun p => decide (Q p=a)
  let suf (b : Fin β) : T k := fun p => decide (R p=b)
  let classOf (S : Finset (Fin β)) := H.filter (fun a => part a=S)
  let HF (S : Finset (Fin β)) := sumOr (classOf S) pre
  let LF (S : Finset (Fin β)) := sumOr S suf
  obtain ⟨A,hA,hLow⟩ := append_patterns D suf G hR
  have hHi (S : Finset (Fin β)) (_ : S∈P) (J : List Gate) (z : ℕ)
      (hJ : extend (t+2) A J z) :
      ∃ L,extend (t+2) J L (classOf S).card ∧ Has t L (HF S) :=
    append_or (classOf S) pre J (fun a ha => moved (extend_trans hA hJ) (hQ a (mem_filter.mp ha).1))
  obtain ⟨B,hB,hBT⟩ := batch P HF (fun S => (classOf S).card) A hHi
  have he : (∑ S∈P,(classOf S).card)=H.card :=
    (card_eq_sum_card_fiberwise (f:=part) (s:=H) (t:=P)
      (fun a _ => mem_powerset.mpr (filter_subset _ D))).symm
  rw [he] at hB
  let RF (S : Finset (Fin β)) : T k := fun p => HF S p && LF S p
  have hPair (S : Finset (Fin β)) (hS : S∈P) (J : List Gate) (z : ℕ)
      (hJ : extend (t+2) B J z) :
      ∃ L,extend (t+2) J L 1 ∧ Has t L (RF S) :=
    and_tap (moved hJ (hBT _ hS)) (moved (extend_trans hB hJ) (hLow _ (mem_powerset.mp hS)))
  obtain ⟨C,hC,hOut⟩ := batch P RF (fun _ => 1) B hPair
  have hP : (∑ _S∈P,(1:ℕ))=2^D.card := by simp [P]
  rw [hP] at hC
  obtain ⟨J,hJ,hF⟩ := append_or P RF C hOut
  have hPcard : P.card=2^D.card := card_powerset _
  rw [hPcard] at hJ
  refine ⟨J,extend_cost (extend_trans (extend_trans (extend_trans hA hB) hC) hJ) (by omega),
    same_tap hF (fun x => ?_)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [sumOr,decide_eq_true_eq,RF,Bool.and_eq_true,HF,LF,pre,suf,classOf,
    mem_filter,exists_eq_left,exists_eq_right]
  constructor
  · rintro ⟨S,_,⟨a,⟨hx,he⟩,ha⟩,b,hy,hb⟩
    subst a b
    have hY : R x∈part (Q x) := he.symm ▸ hy
    have hn := mem_filter.mp hY
    exact ⟨hx,hn.1,hn.2⟩
  · rintro ⟨hx,hy,hz⟩
    refine ⟨part (Q x),mem_powerset.mpr (filter_subset _ _),⟨Q x,⟨hx,rfl⟩,rfl⟩,
      R x,mem_filter.mpr ⟨hy,hz⟩,rfl⟩

def ceilQ (n q : ℕ) := (n+q-1)/q

theorem ceiling_iff {n q i : ℕ} (h : 0 < q) :
    i < ceilQ n q ↔ i*q < n := by
  unfold ceilQ
  rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le h,Nat.succ_mul]
  omega

theorem lupanov {k t α β w : ℕ}
    (hw : 0 < w) (Q : Fin k→Fin α) (R : Fin k→Fin β) (H : Finset (Fin α))
    (f : Fin α→Fin β→Bool) (G : List Gate)
    (hQ : ∀ a∈H,Has t G (fun p => decide (Q p=a)))
    (hR : ∀ b,Has t G (fun p => decide (R p=b))) :
    ∃ J,extend (t+2) G J (ceilQ β w*(H.card+3*2^w+1)) ∧
      Has t J (fun p => decide (Q p∈H ∧ f (Q p) (R p)=true)) := by
  classical
  let g := ceilQ β w
  -- Group the high address selectors by their common truth pattern on each block.
  let U : Finset (Fin g) := univ
  let D (i : Fin g) := (univ : Finset (Fin β)).filter (fun b => b.val/w=i.val)
  let A (i : Fin g) : T k := fun p => decide (Q p∈H ∧ R p∈D i ∧ f (Q p) (R p)=true)
  have hh (i : Fin g) (_ : i∈U) (B : List Gate) (s : ℕ) (hB : extend (t+2) G B s) :
      ∃ J,extend (t+2) B J (H.card+3*2^w) ∧ Has t J (A i) := by
    obtain ⟨J,hJ,hA⟩ := group_or Q R H (D i) f B (fun a ha => moved hB (hQ a ha))
      (fun b _ => moved hB (hR b))
    have hC : (D i).card≤w := interval_card (D i) i.val (fun b hb => (mem_filter.mp hb).2) hw
    have hp := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by omega) hC
    exact ⟨J,extend_cost hJ (by omega),hA⟩
  obtain ⟨J,hJ,hC⟩ := batch U A (fun _ => H.card+3*2^w) G hh
  obtain ⟨B,hB,hF⟩ := append_or U A J hC
  refine ⟨B,extend_cost (extend_trans hJ hB) ?_,same_tap hF (fun p => ?_)⟩
  · simp only [U,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    change g*(H.card+3*2^w)+g≤g*(H.card+3*2^w+1)
    rw [Nat.mul_add g _ 1,Nat.mul_one]
  · apply Bool.eq_iff_iff.mpr
    simp only [sumOr,A,decide_eq_true_eq,mem_univ,true_and]
    refine ⟨fun ⟨_,_,h,_,he⟩ => ⟨h,he⟩,fun ⟨h,he⟩ => ?_⟩
    have hI : (R p).val/w < g := (ceiling_iff hw).mpr ((Nat.div_mul_le_self _ _).trans_lt (R p).isLt)
    exact ⟨⟨(R p).val/w,hI⟩,mem_univ _,h,mem_filter.mpr ⟨mem_univ _,rfl⟩,he⟩

def lookupLen (t u w p : ℕ) :=
  t+2*2^u+2*2^(t-u)+ceilQ (2^u) w*(ceilQ p (2^u)+3*2^w+1)

theorem clip_lookup {k t : ℕ} (idx : Fin k → ℕ) (hIdx : ∀ a, idx a < 2^t)
    (u w p : ℕ) (hu : u≤t) (hw : 0 < w) (G : List Gate) (f : ℕ → Bool)
    (signals : ∀ j < t, Has t G (fun a => (idx a).testBit j)) :
    ∃ J,extend (t+2) G J (lookupLen t u w p) ∧
      Has t J (fun a => if idx a<p then f (idx a) else false) ∧
      ∀ z < 2^t, ∃ A, extend (t+2) J A 1 ∧ Has t A (fun a => decide (idx a=z)) := by
  classical
  let bits (j : ℕ) : T k := fun a => (idx a).testBit j
  have hFlip (j : ℕ) (hj : j∈Finset.range t) (H : List Gate) (r : ℕ) (hh : extend (t+2) G H r) :
      ∃ J,extend (t+2) H J 1 ∧ Has t J (fun a => !(bits j a)) := not_tap (moved hh (signals j (mem_range.mp hj)))
  obtain ⟨B,hB,hNeg⟩ := batch (Finset.range t) (fun j a => !(bits j a)) (fun _ => 1) G hFlip
  have hS : (∑ _j∈Finset.range t,(1:ℕ))=t := by simp
  rw [hS] at hB
  have hBoth (j : ℕ) (hj : j < t) : Has t B (bits j) ∧ Has t B (fun a => !(bits j a)) :=
    ⟨moved hB (signals j hj),hNeg j (mem_range.mpr hj)⟩
  obtain ⟨L,hL,hLo⟩ := selector_family bits u B (fun j hj => hBoth j (hj.trans_le hu))
  let higher (j : ℕ) := bits (u+j)
  obtain ⟨M,hM,hHi⟩ := selector_family higher (t-u) L
    (fun j hj => ⟨moved hL ((hBoth (u+j) (by omega)).1),moved hL ((hBoth (u+j) (by omega)).2)⟩)
  have hPow : 2^(t-u)*2^u=2^t := by rw [←pow_add,Nat.sub_add_cancel hu]
  let R (a : Fin k) : Fin (2^u) := ⟨idx a % 2^u,Nat.mod_lt _ (by positivity)⟩
  let Q (a : Fin k) : Fin (2^(t-u)) := ⟨idx a / 2^u,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hPow]; exact hIdx a)⟩
  have decomp (a : Fin k) : (Q a).val*2^u+(R a).val=idx a := by
    simpa [R,Q,mul_comm,add_comm] using Nat.mod_add_div (idx a) (2^u)
  have hLR (b : Fin (2^u)) : Has t M (fun a => decide (R a=b)) := by
    apply same_tap (moved hM (hLo (fun j => b.val.testBit j.val)))
    intro a
    apply Bool.eq_iff_iff.mpr
    simp only [minterm,decide_eq_true_eq]
    constructor
    · intro h
      apply Fin.ext
      apply bits_inj (R a).isLt b.isLt
      exact fun j => (residue_bit j.isLt).trans (h j)
    · intro h j
      have h' := congrArg (fun a : Fin (2^u) => a.val.testBit j.val) h
      exact (residue_bit j.isLt).symm.trans h'
  have hHQ (b : Fin (2^(t-u))) : Has t M (fun a => decide (Q a=b)) := by
    apply same_tap (hHi (fun j => b.val.testBit j.val))
    intro a
    apply Bool.eq_iff_iff.mpr
    simp only [minterm,decide_eq_true_eq]
    constructor
    · intro h
      apply Fin.ext
      apply bits_inj (Q a).isLt b.isLt
      exact fun j => (quotient_bit u j.val (idx a)).trans (h j)
    · intro h j
      have h' := congrArg (fun a : Fin (2^(t-u)) => a.val.testBit j.val) h
      exact (quotient_bit u j.val (idx a)).symm.trans h'
  let H := (univ : Finset (Fin (2^(t-u)))).filter (fun i => i.val < ceilQ p (2^u))
  let F (a : Fin (2^(t-u))) (b : Fin (2^u)) :=
    if a.val*2^u+b.val<p then f (a.val*2^u+b.val) else false
  obtain ⟨J,hJ,hOut⟩ := lupanov hw Q R H F M (fun a _ => hHQ a) hLR
  have hH : H.card≤ceilQ p (2^u) := by
    let f : ↥H → Fin (ceilQ p (2^u)) := fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩
    have hi : Function.Injective f := fun a b e => Subtype.ext
      (Fin.ext (congrArg (fun i : Fin (ceilQ p (2^u)) => i.val) e))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi
  refine ⟨J,extend_cost (extend_trans (extend_trans (extend_trans hB hL) hM) hJ) ?_,?_,?_⟩
  · unfold lookupLen
    have h := Nat.mul_le_mul_left (ceilQ (2^u) w) (show H.card+3*2^w+1≤ceilQ p (2^u)+3*2^w+1 by omega)
    omega
  · apply same_tap hOut
    intro a
    have hQ : Q a ∈ H ↔ (Q a).val*2^u < p := by simp [H,ceiling_iff (by positivity : 0<2^u)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,F,decomp,hQ]
    by_cases e : idx a<p
    · have hh : (Q a).val*2^u < p := by have := decomp a; omega
      simp [e,hh]
    · simp [e]
  · intro z hz
    let Rz : Fin (2^u) := ⟨z%2^u,Nat.mod_lt _ (by positivity)⟩
    let Qz : Fin (2^(t-u)) := ⟨z/2^u,(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [hPow])⟩
    obtain ⟨A,hA,ha⟩ := and_tap (moved hJ (hHQ Qz)) (moved hJ (hLR Rz))
    refine ⟨A,hA,same_tap ha (fun a => ?_)⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h₁,h₂⟩
      rw [←decomp a,h₁,h₂]
      simpa [Qz,Rz,mul_comm,add_comm] using Nat.mod_add_div z (2^u)
    · intro e
      exact ⟨Fin.ext (congrArg (· / 2^u) e),Fin.ext (congrArg (· % 2^u) e)⟩

open Filter

theorem exp_eventual (c : ℕ) : ∃ K : ℕ,∀ r ≥ K,c*r≤2^r := by
  have hc : 0 < (c+1:ℕ) := by omega
  have hp : 0 < (1:ℝ)/(c+1:ℕ) := div_pos zero_lt_one (by exact_mod_cast hc)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hp))
  refine ⟨K,fun r hr => ?_⟩
  have h' : (r:ℝ)/(2:ℝ)^r < 1/((c+1:ℕ):ℝ) := by simpa only [pow_one] using hK _ hr
  have hR : (0:ℝ)<(2:ℝ)^r := by positivity
  have hP : 0<((c+1:ℕ):ℝ) := by exact_mod_cast hc
  have hI : (r:ℝ) < ((2:ℝ)^r)/((c+1:ℕ):ℝ) := by
    simpa [div_eq_mul_inv,mul_comm] using (div_lt_iff₀ hR).mp h'
  have hh : ((c+1:ℕ):ℝ)*(r:ℝ)<(2:ℝ)^r := by
    simpa only [mul_comm] using (lt_div_iff₀ hP).mp hI
  have he : (c+1)*r<2^r := by exact_mod_cast hh
  exact (Nat.mul_le_mul_right r (Nat.le_succ c)).trans he.le

theorem large_params (d : ℕ) (hd : 1≤d) :
    ∃ K : ℕ,∀ k t : ℕ,K≤k → k≤2^t → 1024*d≤t ∧ 100000*d*t≤2^(t/(1024*d)) := by
  let M := 1024*d
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨r,hr⟩ := exp_eventual (200000*d*M)
  let K := 2^(M*(r+1))+1
  refine ⟨K,fun k t hK hk => ?_⟩
  have ht : M*(r+1)<t := by
    by_contra! hn
    have hB := Nat.pow_le_pow_right (by omega : 0 < (2:ℕ)) hn
    dsimp [K] at hK
    omega
  have hR : r+1≤t/M := (Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using ht.le)
  have hS : 1≤t/M := by omega
  have hCut := Nat.lt_mul_div_succ t hM
  have hp : t≤(t/M)*(2*M) := by
    calc
      t ≤ M*(t/M+1) := hCut.le
      _ ≤ M*(2*(t/M)) := Nat.mul_le_mul_left M (by omega)
      _ = _ := by ring
  change M≤t ∧ 100000*d*t≤2^(t/M)
  refine ⟨by nlinarith,?_⟩
  have ha := Nat.mul_le_mul_left (100000*d) hp
  have hb := hr (t/M) (by omega)
  have he : (100000*d)*(t/M*(2*M))=(200000*d*M)*(t/M) := by ring
  rw [he] at ha
  exact ha.trans hb

theorem ceiling_real (a q : ℕ) (hq : 0<q) : (ceilQ a q:ℝ)≤(a:ℝ)/q+1 := by
  have h : ceilQ a q*q≤a+q := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hh : (ceilQ a q:ℝ)*(q:ℝ)≤(a:ℝ)+(q:ℝ) := by exact_mod_cast h
  have hP : 0<(q:ℝ) := by exact_mod_cast hq
  calc
    _ ≤ ((a:ℝ)+(q:ℝ))/q := (le_div_iff₀ hP).mpr hh
    _ = _ := by rw [add_div,div_self hP.ne']

theorem params_basic {d t : ℕ} (hd : 1≤d) (ht : 1024*d≤t) :
    let u := t/(1024*d)
    let w := t-4*u
    (1≤u ∧ u≤t-1 ∧ 2*u≤t ∧ 0<w ∧ 2*w≥t ∧ (100*d)*(4*u)≤w) := by
  dsimp only
  let u := t/(1024*d)
  have hh : u*(1024*d)≤t := Nat.div_mul_le_self _ _
  have hu : 1≤u := Nat.div_pos ht (by positivity)
  have hn : 1024*u≤t := (by nlinarith [Nat.zero_le (u*(d-1))] : 1024*u≤u*(1024*d)).trans hh
  have hv : (100*d)*(4*u)+4*u≤t := by nlinarith [Nat.zero_le (u*(d-1))]
  change 1 ≤ u ∧ u≤t-1 ∧ 2*u≤t ∧ 0 < t-4*u ∧ 2*(t-4*u)≥t ∧ (100*d)*(4*u) ≤ t-4*u
  exact ⟨hu,by omega,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 600000 in
theorem lookup_bound (d k t r : ℕ) (hd : 1≤d) (ht : 1024*d≤t)
    (hk : 2^(t-1)<k) (hr : r≤k) (hB : 100000*d*t≤2^(t/(1024*d))) :
    let u := t/(1024*d)
    let w := t-4*u
    (t:ℝ)*(lookupLen t u w r:ℝ)≤(1+1/(100*(d:ℝ)))*(r:ℝ)+(k:ℝ)/(100*(d:ℝ)) := by
  dsimp only
  let u := t/(1024*d)
  let w := t-4*u
  let B := 2^u
  let A := 2^(t-u)
  let P := 2^w
  let g := ceilQ B w
  let h := ceilQ r B
  obtain ⟨hu,hu',hut,hw,h2w,hm⟩ := params_basic hd ht
  have hU : 4*u≤t := by
    have hP := Nat.div_mul_le_self t (1024*d)
    change u*(1024*d)≤t at hP
    nlinarith
  have hum : u≤t := by omega
  have hwD : w+4*u=t := by dsimp [w]; omega
  have hBA : B≤A := Nat.pow_le_pow_right (by omega) (by omega : u≤t-u)
  have hTB : t≤B := (by nlinarith : t≤100000*d*t).trans hB
  have hTA := hTB.trans hBA
  have hAB : A*B=2^t := by change 2^(t-u)*2^u=2^t; rw [←pow_add,Nat.sub_add_cancel hum]
  have hBP : B*P≤A := by
    change 2^u*2^w≤2^(t-u)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hK : 2^t≤2*k := by
    have hT : 0<t := by nlinarith
    rw [show t=t-1+1 by omega,pow_succ]
    omega
  have hBR : 0 < (B:ℝ) := by dsimp [B]; positivity
  have hWR : 0 < (w:ℝ) := by exact_mod_cast hw
  have hDR : 0 < (100:ℝ)*(d:ℝ) := by positivity
  have hTR : 0≤(t:ℝ) := by positivity
  have hDP : 1≤(d:ℝ) := by exact_mod_cast hd
  have hhB : (h:ℝ)≤(r:ℝ)/B+1 := ceiling_real r B (by dsimp [B]; positivity)
  have hgB : (g:ℝ)≤(B:ℝ)/w+1 := ceiling_real B w hw
  have hR : (r:ℝ)≤k := by exact_mod_cast hr
  have hRatio : (t:ℝ)/w≤1+1/(100*(d:ℝ)) := by
    apply (div_le_iff₀ hWR).mpr
    have hEq : (t:ℝ)=(w:ℝ)+4*(u:ℝ) := by exact_mod_cast hwD.symm
    have hh : (100*(d:ℝ))*(4*(u:ℝ))≤(w:ℝ) := by exact_mod_cast hm
    rw [hEq,add_mul,one_mul]
    apply add_le_add le_rfl
    have tt := (le_div_iff₀ hDR).mpr (by simpa [mul_comm] using hh)
    simpa [div_eq_mul_inv,mul_comm] using tt
  have hRatio₂ : (t:ℝ)/w≤2 := (div_le_iff₀ hWR).mpr (by exact_mod_cast h2w)
  have hMain : (t:ℝ)*(g:ℝ)*(h:ℝ) ≤
      (1+1/(100*(d:ℝ)))*(r:ℝ)+2*(B:ℝ)+(t:ℝ)*(k:ℝ)/B+(t:ℝ) := by
    calc
      _ ≤ (t:ℝ)*((B:ℝ)/w+1)*((r:ℝ)/B+1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgB hTR) hhB (by positivity) (by positivity)
      _ = (t:ℝ)/w*(r:ℝ)+(t:ℝ)/w*(B:ℝ)+(t:ℝ)*(r:ℝ)/B+(t:ℝ) := by field_simp <;> ring
      _ ≤ _ := add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hRatio (show 0 ≤ (r:ℝ) by positivity))
          (mul_le_mul_of_nonneg_right hRatio₂ hBR.le))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hTR) hBR.le)) le_rfl
  have hExtra : (g:ℝ)*(3*(P:ℝ)+1)≤8*(A:ℝ) := by
    have hp : (1:ℝ)≤(P:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < P by dsimp [P]; positivity)
    have hb : (1:ℝ)≤(B:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < B by dsimp [B]; positivity)
    have hW : (1:ℝ)≤w := by exact_mod_cast (show 1≤w by omega)
    have hg : (g:ℝ)≤2*(B:ℝ) := by
      have ht : (B:ℝ)/w≤B := (div_le_iff₀ hWR).mpr (by nlinarith)
      linarith
    calc
      _ ≤ (2*(B:ℝ))*(4*(P:ℝ)) := mul_le_mul hg (by linarith) (by positivity) (by positivity)
      _ = 8*((B:ℝ)*(P:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hBP) (by norm_num)
  have hAA : (A:ℝ)≤2*(k:ℝ)/(B:ℝ) := by
    apply (le_div_iff₀ hBR).mpr
    exact_mod_cast (hAB.le.trans hK)
  have hAB' : (B:ℝ)≤A := by exact_mod_cast hBA
  have hTA' : (t:ℝ)≤A := by exact_mod_cast hTA
  have hA1 : (1:ℝ)≤A := by exact_mod_cast Nat.succ_le_of_lt (show 0 < A by dsimp [A]; positivity)
  have hT1 : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by nlinarith)
  have hM' : (t:ℝ)*((t:ℝ)+2*B+2*A+(g:ℝ)*((h:ℝ)+3*P+1)) ≤
      (1+1/(100*(d:ℝ)))*(r:ℝ)+(t:ℝ)*(k:ℝ)/B+16*(t:ℝ)*A := by
    nlinarith only [hMain,mul_le_mul_of_nonneg_left hExtra hTR,mul_le_mul_of_nonneg_left hTA' hTR,
      mul_le_mul_of_nonneg_left hAB' hTR,mul_le_mul_of_nonneg_right hT1 (show 0≤(B:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hA1 hTR]
  have hH : (33:ℝ)*(t:ℝ)*(k:ℝ)/(B:ℝ)≤(k:ℝ)/(100*(d:ℝ)) := by
    have hh : (3300:ℝ)*(d:ℝ)*(t:ℝ)≤B := by
      have hr : (100000:ℝ)*(d:ℝ)*(t:ℝ)≤B := by exact_mod_cast hB
      nlinarith only [hr,show (0:ℝ) ≤ (d:ℝ)*(t:ℝ) by positivity]
    apply (div_le_div_iff₀ hBR hDR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤k by positivity)]
  have hL : (lookupLen t u w r:ℝ)=(t:ℝ)+2*B+2*A+(g:ℝ)*((h:ℝ)+3*P+1) := by
    simp only [lookupLen,A,B,P,g,h,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  change (t:ℝ)*(lookupLen t u w r:ℝ)≤_
  rw [hL]
  apply hM'.trans
  have hh := mul_le_mul_of_nonneg_left hAA (show (0:ℝ)≤16*(t:ℝ) by positivity)
  calc
    _ ≤ (1+1/(100*(d:ℝ)))*(r:ℝ)+(t:ℝ)*(k:ℝ)/B+16*(t:ℝ)*(2*(k:ℝ)/B) := add_le_add le_rfl hh
    _ = (1+1/(100*(d:ℝ)))*(r:ℝ)+33*(t:ℝ)*(k:ℝ)/B := by simp only [div_eq_mul_inv]; ring
    _ ≤ _ := add_le_add le_rfl hH

def support (d k : ℕ) := (2*d-1)*k/(4*d)

theorem support_bound {d k t : ℕ} (hd : 1≤d) (ht : 1024*d≤t) (hK : 100000*d*t≤k) :
    ((support d k+4:ℕ):ℝ)≤(k:ℝ)/2-(k:ℝ)/(8*(d:ℝ)) := by
  set m := support d k
  have hD : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hm : m*(4*d) ≤ (2*d-1)*k := Nat.div_mul_le_self _ _
  have he : (((2*d-1:ℕ):ℝ))=2*(d:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hM : (m:ℝ)*(4*(d:ℝ))≤(2*(d:ℝ)-1)*(k:ℝ) := by
    rw [←he]
    exact_mod_cast hm
  have hp : (m:ℝ)≤(k:ℝ)/2-(k:ℝ)/(4*(d:ℝ)) := by
    calc
      (m:ℝ) ≤ ((2*(d:ℝ)-1)*(k:ℝ))/(4*d) := (le_div_iff₀ (by positivity)).mpr hM
      _ = _ := by field_simp <;> ring
  have h4 : (4:ℝ)≤(k:ℝ)/(8*(d:ℝ)) := by
    apply (le_div_iff₀ (show (0:ℝ)<8*d by positivity)).mpr
    have hn : 32*d≤k := (by nlinarith : 32*d≤100000*d*t).trans hK
    have hR : (32:ℝ)*d≤k := by exact_mod_cast hn
    linarith
  have hEq : (k:ℝ)/(4*(d:ℝ))=2*((k:ℝ)/(8*(d:ℝ))) := by field_simp <;> ring
  rw [hEq] at hp
  push_cast
  linarith

set_option maxHeartbeats 650000 in
theorem three_budget {d k t : ℕ} (hd : 1≤d) (ht : 1024*d≤t) (hk : 2^(t-1)<k)
    (hB : 100000*d*t≤2^(t/(1024*d))) :
    let u := t/(1024*d)
    let w := t-4*u
    let m := support d k
    m+4≤k ∧ lookupLen t u w ((k+1)/2)+lookupLen t u w (k/2)+lookupLen t u w (m+4)+21≤3*k/(2*t) := by
  dsimp only
  let u := t/(1024*d)
  let w := t-4*u
  let m := support d k
  let L := lookupLen t u w
  have hU := (params_basic hd ht).2.1
  have hK : 100000*d*t≤k := hB.trans ((Nat.pow_le_pow_right (by omega) hU).trans hk.le)
  have hM : ((m+4:ℕ):ℝ)≤(k:ℝ)/2-(k:ℝ)/(8*(d:ℝ)) := support_bound hd ht hK
  have hD : 0 < (100:ℝ)*(d:ℝ) := by positivity
  have hZ : 0≤(k:ℝ)/(8*(d:ℝ)) := by positivity
  have hm : m+4≤k := by
    have h : ((m+4:ℕ):ℝ)≤k := by linarith
    exact_mod_cast h
  refine ⟨hm,?_⟩
  let e : ℝ := 1/(100*(d:ℝ))
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have ex : (k:ℝ)/(100*(d:ℝ)) = (k:ℝ)*e := by simp [e,div_eq_mul_inv]
  have eq : (k:ℝ)/(8*(d:ℝ)) = (25/2:ℝ)*(k:ℝ)*e := by
    dsimp [e]
    field_simp <;> ring
  rw [eq] at hM
  have hM0 : ((m+4:ℕ):ℝ)≤(k:ℝ)/2 := by nlinarith only [hM,mul_nonneg (show 0≤(k:ℝ) by positivity) ep]
  have hM1 := mul_le_mul_of_nonneg_left hM0 ep
  have a := lookup_bound d k t ((k+1)/2) hd ht hk (by omega) hB
  have b := lookup_bound d k t (k/2) hd ht hk (Nat.div_le_self _ _) hB
  have c := lookup_bound d k t (m+4) hd ht hk hm hB
  dsimp only at a b c
  rw [ex] at a b c
  change (t:ℝ)*(L ((k+1)/2):ℝ)≤(1+e)*((((k+1)/2:ℕ):ℝ))+(k:ℝ)*e at a
  change (t:ℝ)*(L (k/2):ℝ)≤(1+e)*(((k/2:ℕ):ℝ))+(k:ℝ)*e at b
  change (t:ℝ)*(L (m+4):ℝ)≤(1+e)*(((m+4:ℕ):ℝ))+(k:ℝ)*e at c
  have hSum : ((((k+1)/2:ℕ):ℝ)) + (((k/2:ℕ):ℝ)) = (k:ℝ) := by exact_mod_cast (show (k+1)/2+k/2=k by omega)
  have hCost : (21:ℝ)*(t:ℝ)≤(k:ℝ)*e := by
    rw [←ex]
    apply (le_div_iff₀ hD).mpr
    have ha : (2100*d)*t≤k := (by nlinarith : 2100*d*t≤100000*d*t).trans hK
    have ha' : (2100:ℝ)*(d:ℝ)*(t:ℝ)≤k := by exact_mod_cast ha
    nlinarith
  have hT : ((L ((k+1)/2):ℝ)+(L (k/2):ℝ)+(L (m+4):ℝ)+21)*(2*(t:ℝ))≤3*(k:ℝ) := by
    nlinarith only [a,b,c,hCost,hM,hM1,congrArg (fun x : ℝ => x*e) hSum,hSum,
      mul_nonneg (show 0≤(k:ℝ) by positivity) ep]
  exact (Nat.le_div_iff_mul_le (by nlinarith : 0<2*t)).mpr (by exact_mod_cast hT)

def bounded {k : ℕ} (f : T k) (x : ℕ) : Bool := if h : x<k then f ⟨x,h⟩ else false

theorem bounded_at {k : ℕ} (f : T k) (a : Fin k) (x : ℕ) (h : x=a.val) :
    bounded f x=f a := by subst x; simp [bounded,a.isLt]

def part {k : ℕ} (f : T k) (b : ℕ) (a : Fin k) := bounded f (2*(a.val/2)+b)
def parity {k : ℕ} (a : Fin k) := a.val.testBit 0

theorem input_parity {k t : ℕ} (ht : 0<t) (G : List Gate) : Has t G (@parity k) :=
  has_input k t G ⟨0,ht⟩

theorem primal_match {k : ℕ} (f : T k) (a : Fin k) :
    (if parity a then part f 1 a else part f 0 a) = f a := by
  by_cases h : a.val % 2=1
  · have hp : parity a = true := by simp [parity,Nat.testBit_zero,h]
    simpa [hp,part] using bounded_at f a (2*(a.val/2)+1) (by omega)
  · have hp : parity a = false := by simp [parity,Nat.testBit_zero,h]
    simpa [hp,part] using bounded_at f a (2*(a.val/2)+0) (by omega)

def baseTwist {k : ℕ} (f : T k) (a : Fin k) : Bool :=
  if parity a then bx (part f 0) (part f 1) a else part f 1 a

theorem part_pair {k m : ℕ} (hm : m+4≤k) (f : T k) (j : Fin (countPairs k m))
    (i v : Fin 2) :
    part f v.val (rowEquiv hm (.inr (.inr (j,i)))) =
      f (rowEquiv hm (.inr (.inr (j,v)))) := by
  apply bounded_at
  change 2*((tailStart m+2*j.val+i.val)/2)+v.val=tailStart m+2*j.val+v.val
  have := i.isLt
  unfold tailStart
  omega

theorem pair_parity {k m : ℕ} (hm : m+4≤k) (j : Fin (countPairs k m)) (i : Fin 2) :
    parity (rowEquiv hm (.inr (.inr (j,i)))) = decide (i.val=1) := by
  rw [parity,Nat.testBit_zero]
  have hi := i.isLt
  have he : (rowEquiv hm (.inr (.inr (j,i)))).val % 2 = i.val := by
    change (tailStart m+2*j.val+i.val)%2=i.val
    unfold tailStart
    omega
  rw [he]

theorem base_match {k m : ℕ} (hm : m+4≤k) {f g : T k} (h : adj hm f g)
    (a : Fin k) (ha : m+4 ≤ a.val) (hl : a.val≠k-1) : baseTwist f a=g a := by
  obtain ⟨n,rfl⟩ := (rowEquiv hm).surjective a
  rcases n with (i|i) | (⟨j,i⟩|⟨j,i⟩)
  · change m+4 ≤ i.val at ha
    have := i.isLt
    omega
  · change 2*(k/2)+i.val≠k-1 at hl
    have := i.isLt
    omega
  · change m+4 ≤ m+i.val at ha
    have := i.isLt
    omega
  · have h' := congrFun h (.inr (j,i))
    change pairTwist (fun s => f (rowEquiv hm (.inr (.inr (j,s))))) i =
      g (rowEquiv hm (.inr (.inr (j,i)))) at h'
    rw [←h',baseTwist,pair_parity]
    fin_cases i
    · change part f 1 (rowEquiv hm (.inr (.inr (j,0)))) =
        f (rowEquiv hm (.inr (.inr (j,1))))
      exact part_pair hm f j 0 1
    · change Bool.xor (part f 0 (rowEquiv hm (.inr (.inr (j,1)))))
        (part f 1 (rowEquiv hm (.inr (.inr (j,1))))) =
        Bool.xor (f (rowEquiv hm (.inr (.inr (j,0)))))
          (f (rowEquiv hm (.inr (.inr (j,1)))))
      exact congrArg₂ Bool.xor (part_pair hm f j 1 0) (part_pair hm f j 1 1)

theorem shifted_signals {k t : ℕ} (hk : k≤2^t) (G : List Gate) :
    ∀ j < t, Has t G (fun a : Fin k => (a.val/2).testBit j) := by
  intro j _
  have e (a : Fin k) : (a.val/2).testBit j = a.val.testBit (1+j) := quotient_bit 1 j a.val
  by_cases h : 1+j<t
  · exact same_tap (has_input k t G ⟨1+j,h⟩) (fun a => (e a).symm)
  · apply same_tap (has_const k t G false)
    intro a
    rw [e,Nat.testBit_eq_false_of_lt]
    exact (a.isLt.trans_le hk).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem half_lookup {k t : ℕ} (hk : k≤2^t) (u w : ℕ) (hu : u≤t) (hw : 0<w)
    (G : List Gate) (f : T k) (b : Bool) :
    ∃ J, extend (t+2) G J (lookupLen t u w ((k+(!b).toNat)/2)) ∧ Has t J (part f b.toNat) := by
  obtain ⟨J,hJ,hF,_⟩ := clip_lookup (k:=k) (t:=t) (fun a => a.val/2)
    (fun a => (Nat.div_le_self a.val 2).trans_lt (a.isLt.trans_le hk))
    u w ((k+(!b).toNat)/2) hu hw G (fun j => bounded f (2*j+b.toNat)) (shifted_signals hk G)
  refine ⟨J,hJ,same_tap hF (fun a => ?_)⟩
  by_cases h : a.val/2 < (k+(!b).toNat)/2
  · rw [if_pos h]; rfl
  · rw [if_neg h]
    unfold part bounded
    have h' : ¬2*(a.val/2)+b.toNat<k := by cases b <;> simp at * <;> omega
    rw [dif_neg h']

def CircuitJoined {k : ℕ} (t s : ℕ) (f g : T k) :=
  ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t+2) C) ∧ C.size ≤ s ∧
    ∃ i j : Fin (t+2+C.size),
      (fun a => (C.wires (raw k t a)).getD i.val false) = f ∧
      (fun a => (C.wires (raw k t a)).getD j.val false) = g

theorem synth {k m t u w : ℕ} (hm : m+4≤k) (ht : 0<t) (hk : k≤2^t)
    (hu : u≤t) (hw : 0<w) (f g : T k) (h : adj hm f g) :
    CircuitJoined t
      (lookupLen t u w ((k+1)/2)+lookupLen t u w (k/2)+lookupLen t u w (m+4)+21) f g := by
  obtain ⟨A,hA,hEven⟩ := half_lookup hk u w hu hw [] f false
  obtain ⟨B,hB,hOdd⟩ := half_lookup hk u w hu hw A f true
  have hEvenB := moved hB hEven
  obtain ⟨C,hC,hRaw⟩ := mux_tap (input_parity ht B) hOdd hEvenB
  have hF : Has t C f := same_tap hRaw (primal_match f)
  obtain ⟨D,hD,hX⟩ := xor_tap (moved hC hEvenB) (moved hC hOdd)
  have hCD := extend_trans hC hD
  obtain ⟨E,hE,hBase⟩ := mux_tap (input_parity ht D) hX (moved hCD hOdd)
  let z : Fin k := ⟨k-1,by omega⟩
  let P : T k := bx (baseTwist f) g
  obtain ⟨J,hJ,hPatch,hSingle⟩ := clip_lookup Fin.val (fun a => a.isLt.trans_le hk)
    u w (m+4) hu hw E (bounded P) (fun j hj => has_input k t E ⟨j,hj⟩)
  obtain ⟨R,hR,hLast⟩ := hSingle z.val (z.isLt.trans_le hk)
  have hJR := extend_trans hJ hR
  obtain ⟨S,hS,hChanged⟩ := xor_tap (moved hJR hBase) (moved hR hPatch)
  obtain ⟨Q,hQ,hFinal⟩ := mux_tap (moved hS hLast) (has_const k t S (g z)) hChanged
  have hG : Has t Q g := same_tap hFinal (fun a => by
    change (if (decide (a.val=z.val) : Bool) then g z else
      Bool.xor (baseTwist f a) (if a.val < m+4 then bounded P a.val else false)) = g a
    by_cases he : a.val=z.val
    · have hz : a=z := Fin.ext he
      simp [hz]
    · rw [if_neg (fun h => he (of_decide_eq_true h))]
      by_cases ha : a.val < m+4
      · rw [if_pos ha,bounded_at P a _ rfl]
        exact congrFun (bx_cancel (baseTwist f) g) a
      · rw [if_neg ha,Bool.xor_false]
        exact base_match hm h a (by omega) he)
  have hEnd := extend_trans hJR (extend_trans hS hQ)
  have hAll := extend_trans (extend_trans (extend_trans hA hB) (extend_trans hCD hE)) hEnd
  have hFS := moved (extend_trans (extend_trans hD hE) hEnd) hF
  obtain ⟨i,hi,hI⟩ := hFS
  obtain ⟨j,hj,hK⟩ := hG
  obtain ⟨U,hU,hg,hs⟩ := hAll
  simp only [List.nil_append] at hU
  have hLen : Q.length ≤ lookupLen t u w ((k+1)/2)+lookupLen t u w (k/2)+lookupLen t u w (m+4)+21 := by
    rw [hU]
    simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.add_zero] at hs
    omega
  refine ⟨⟨Q,0⟩,?_,hLen,⟨i,hi⟩,⟨j,hj⟩,funext hI,funext hK⟩
  rw [hU]
  exact hg

inductive Tree where
  | leaf : ℕ → Tree
  | node : Bool → Tree → Tree → Tree

def Tree.leaves : Tree → ℕ
  | .leaf _ => 1
  | .node _ a b => a.leaves+b.leaves

def Tree.nodes : Tree → ℕ
  | .leaf _ => 0
  | .node _ a b => a.nodes+b.nodes+1

theorem Tree.count (e : Tree) : e.nodes+1=e.leaves := by
  induction e with
  | leaf => rfl
  | node _ _ _ ih ih' => simp only [nodes,leaves]; omega

def Tree.wf (n : ℕ) : Tree → Prop
  | .leaf i => i<n
  | .node _ p q => p.wf n ∧ q.wf n

theorem Tree.wf_mono {n m : ℕ} (e : Tree) (h : e.wf n) (hn : n ≤ m) : e.wf m := by
  induction e with
  | leaf => exact h.trans_le hn
  | node _ _ _ ih ih' => exact ⟨ih h.1,ih' h.2⟩

def bop (b u v : Bool) := if b then u&&v else u||v
def gate (b : Bool) (i j : ℕ) : Gate := ⟨if b then .and else .or,[i,j]⟩

def Tree.ev (s : List Bool) : Tree → Bool
  | .leaf i => s.getD i false
  | .node b p q => bop b (p.ev s) (q.ev s)

theorem Tree.ev_old {e : Tree} (G : List Gate) (s : List Bool) (h : e.wf s.length) :
    e.ev (vals G s)=e.ev s := by
  induction e with
  | leaf i => exact val_old s G i h
  | node b p q ih ih' => exact congrArg₂ (bop b) (ih h.1) (ih' h.2)

def Tree.compile : Tree → ℕ → List Gate × ℕ
  | .leaf i, _ => ([],i)
  | .node b p q, n =>
    let (L,i) := p.compile n
    let (R,j) := q.compile (n+L.length)
    ((L++R)++[gate b i j],n+(L++R).length)

theorem Tree.compile_size (e : Tree) (n : ℕ) : (e.compile n).1.length=e.nodes := by
  induction e generalizing n with
  | leaf => rfl
  | node b p q ih ih' =>
    simp only [compile,List.length_append,List.length_singleton,nodes,ih,ih']

theorem Tree.mono (e : Tree) (n : ℕ) : Monotone2 ⟨(e.compile n).1,(e.compile n).2⟩ := by
  induction e generalizing n with
  | leaf => simp [compile,Monotone2]
  | node b p q hp hq =>
    intro g hg
    change g∈(((p.compile n).1++(q.compile (n+(p.compile n).1.length)).1)++
      [gate b (p.compile n).2 (q.compile (n+(p.compile n).1.length)).2]) at hg
    rcases List.mem_append.mp hg with hg|hg
    · exact (List.mem_append.mp hg).elim (hp n g) (hq _ g)
    · have hG := List.mem_singleton.mp hg
      subst g
      cases b <;> simp [gate]

theorem Tree.output_lt (e : Tree) (n : ℕ) (h : e.wf n) :
    (e.compile n).2 < n+(e.compile n).1.length := by
  cases e with
  | leaf => simpa [compile,wf] using h
  | node b p q => simp [compile]

theorem Tree.eval_compile (e : Tree) (s : List Bool) (h : e.wf s.length) :
    (vals (e.compile s.length).1 s).getD (e.compile s.length).2 false = e.ev s := by
  induction e generalizing s with
  | leaf => rfl
  | node b p q hp hq =>
    let L := p.compile s.length
    let v := vals L.1 s
    have hv : v.length=s.length+L.1.length := val_len _ _
    let R := q.compile (s.length+L.1.length)
    have hqW : q.wf v.length := q.wf_mono h.2 (by rw [hv]; omega)
    have hleft := hp s h.1
    have hright := hq v hqW
    rw [hv] at hright
    have hleft' : (vals R.1 v).getD L.2 false = p.ev s := by
      rw [val_old _ _ _ (by rw [hv]; exact p.output_lt s.length h.1)]
      exact hleft
    have he : q.ev v=q.ev s := Tree.ev_old L.1 s h.2
    change (vals ((L.1++R.1)++[gate b L.2 R.2]) s).getD (s.length+(L.1++R.1).length) false =
      bop b (p.ev s) (q.ev s)
    rw [vals_app]
    let S := vals (L.1++R.1) s
    have hSL : S.length=s.length+(L.1++R.1).length := val_len _ _
    change (S++[_]).getD (s.length+(L.1++R.1).length) false = _
    rw [←hSL,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    have hS : S = vals R.1 v := vals_app _ _ _
    change (gate b L.2 R.2).op.eval [S.getD L.2 false,S.getD R.2 false] = _
    rw [hS]
    rw [hleft',hright,he]
    cases b <;> cases p.ev s <;> cases q.ev s <;> rfl

def disj : List Tree → Tree
  | [] => .leaf 0
  | [p] => p
  | p::q::rest => .node false p (disj (q::rest))

theorem disj_wf (l : List Tree) (h : l≠[]) (n : ℕ) (hw : ∀ p∈l,p.wf n) :
    (disj l).wf n := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    cases l with
    | nil =>
      change p.wf n
      exact hw p (List.mem_singleton_self _)
    | cons q t =>
      exact ⟨hw p (by simp),ih (by simp) (fun e he => hw e (List.mem_cons_of_mem _ he))⟩

theorem disj_leaves (l : List Tree) (h : l≠[]) : (disj l).leaves=(l.map Tree.leaves).sum := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    cases l with
    | nil => simp [disj]
    | cons q t =>
      change p.leaves+(disj (q::t)).leaves=p.leaves+(((q::t).map Tree.leaves).sum)
      rw [ih (by simp)]

theorem disj_eval (l : List Tree) (h : l≠[]) (s : List Bool) :
    (disj l).ev s=true ↔ ∃ p∈l, p.ev s=true := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    cases l with
    | nil => simp [disj]
    | cons q t =>
      change (p.ev s || (disj (q::t)).ev s)=true ↔ _
      rw [Bool.or_eq_true,ih (by simp)]
      simp only [List.mem_cons]
      aesop

open PEqualNP.Represents

theorem one_left {n : ℕ} (x y i : Fin n) : (oneEach x y).getD i.val false=decide (i=x) := by
  unfold oneEach
  rw [List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem one_right {n : ℕ} (x y i : Fin n) : (oneEach x y).getD (n+i.val) false=decide (i=y) := by
  unfold oneEach
  rw [List.getD_append_right _ _ _ _ (by simp)]
  have h : n+i.val-(List.ofFn (fun j : Fin n => decide (j=x))).length=i.val := by simp
  rw [h]
  simp [List.getD_eq_getElem?_getD,i.isLt]

noncomputable def bucket {n : ℕ} {A : Type} (f : Fin n → A) (a : A) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => f i=a)

theorem bucket_mem {n : ℕ} {A : Type} (f : Fin n → A) (a : A) (i : Fin n) :
    i∈bucket f a ↔ f i=a := by
  classical
  simp [bucket]

theorem tree_bucket {n : ℕ} {A : Type} (f : Fin n → A) (a : A)
    (s : List Bool) (off : ℕ) (i : Fin n) (hs : ∀ j : Fin n, s.getD (off+j.val) false=decide (j=i))
    (hn : (bucket f a).Nonempty) :
    (disj ((bucket f a).toList.map (fun i => Tree.leaf (off+i.val)))).ev s=true ↔ f i=a := by
  let L := (bucket f a).toList.map (fun i => Tree.leaf (off+i.val))
  have hL : L≠[] := by
    obtain ⟨j,hj⟩ := hn
    have he : Tree.leaf (off+j.val)∈L := List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩
    exact fun e => by simp [e] at he
  change (disj L).ev s=true ↔ _
  rw [disj_eval L hL]
  constructor
  · rintro ⟨p,hp,hv⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    change s.getD (off+j.val) false = true at hv
    rw [hs,decide_eq_true_eq] at hv
    subst j
    exact (bucket_mem f a i).mp (mem_toList.mp hj)
  · intro h
    refine ⟨.leaf (off+i.val),List.mem_map.mpr ⟨i,mem_toList.mpr ((bucket_mem _ _ _).mpr h),rfl⟩,?_⟩
    change s.getD (off+i.val) false=true
    rw [hs,decide_eq_true_eq]

theorem mapped_sum {A : Type} (S : Finset A) (f : A → ℕ) :
    (S.toList.map f).sum = ∑ a∈S, f a := by
  change (S.val.toList.map f).sum = (S.val.map f).sum
  rw [←Multiset.sum_coe,←Multiset.map_coe,Multiset.coe_toList]

theorem partition_circuit {n : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (l r : Fin n → A) (hl : Function.Surjective l) (hr : Function.Surjective r) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    RepSizeAtMost (fun x y => decide (l x=r y)) (2*n-1) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let K : Finset A := univ
  let L (a : A) := (bucket l a).toList.map (fun i => Tree.leaf (0+i.val))
  let R (a : A) := (bucket r a).toList.map (fun i => Tree.leaf (n+i.val))
  let B (a : A) := Tree.node true (disj (L a)) (disj (R a))
  let F := K.toList.map B
  let D := disj F
  have member {f : Fin n → A} (hf : Function.Surjective f) (a : A) : (bucket f a).Nonempty := by
    obtain ⟨i,hi⟩ := hf a
    exact ⟨i,(bucket_mem _ _ _).mpr hi⟩
  have someTree (f : Fin n → A) (a : A) (off : ℕ) (h : (bucket f a).Nonempty) :
      (bucket f a).toList.map (fun i => Tree.leaf (off+i.val)) ≠ [] := by
    obtain ⟨i,hi⟩ := h
    have hm : Tree.leaf (off+i.val) ∈
        (bucket f a).toList.map (fun j => Tree.leaf (off+j.val)) :=
      List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩
    exact fun e => by rw [e] at hm; simp at hm
  have hl' (a : A) : L a≠[] := someTree l a 0 (member hl a)
  have hr' (a : A) : R a≠[] := someTree r a n (member hr a)
  have hF : F≠[] := by
    obtain ⟨a⟩ := ‹Nonempty A›
    have hm : B a∈F := List.mem_map.mpr ⟨a,mem_toList.mpr (mem_univ _),rfl⟩
    exact fun e => by simp [e] at hm
  have hW : D.wf (n+n) := by
    refine disj_wf F hF _ (fun p hp => ?_)
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    change (disj (L a)).wf (n+n) ∧ (disj (R a)).wf (n+n)
    refine ⟨disj_wf _ (hl' a) _ ?_,disj_wf _ (hr' a) _ ?_⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      change 0+i.val < n+n
      rw [zero_add]
      exact i.isLt.trans_le (Nat.le_add_right n n)
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact Nat.add_lt_add_left i.isLt n
  have hLeaf (a : A) : (B a).leaves=(bucket l a).card+(bucket r a).card := by
    change (disj (L a)).leaves+(disj (R a)).leaves=_
    rw [disj_leaves _ (hl' a),disj_leaves _ (hr' a)]
    have count (S : Finset (Fin n)) (off : ℕ) :
        (((S.toList.map (fun i => Tree.leaf (off+i.val))).map Tree.leaves).sum)=S.card := by
      rw [List.map_map]
      change (S.toList.map (fun _ => (1:ℕ))).sum=S.card
      rw [mapped_sum]
      simp
    rw [count (bucket l a) 0,count (bucket r a) n]
  have hS (f : Fin n → A) : (∑ a∈K,(bucket f a).card)=n := by
    have h := card_eq_sum_card_fiberwise (f:=f) (s:=(univ : Finset (Fin n))) (t:=K)
      (fun i _ => mem_univ (f i))
    symm
    simpa [bucket] using h
  have hLeaves : D.leaves=2*n := by
    rw [show D=disj F from rfl,disj_leaves F hF]
    simp only [F,List.map_map,Function.comp_def]
    rw [mapped_sum,sum_congr rfl (fun a _ => hLeaf a),sum_add_distrib,hS,hS,two_mul]
  have hSize : D.nodes=2*n-1 := by
    have he := congrArg (fun x : ℕ => x-1) (D.count.trans hLeaves)
    simpa using he
  let C : Circuit := ⟨(D.compile (n+n)).1,(D.compile (n+n)).2⟩
  refine ⟨C,D.mono _,by change (D.compile (n+n)).1.length≤_; rw [Tree.compile_size,hSize],?_⟩
  intro x y
  let s := oneEach x y
  have hs : s.length=n+n := by simp [s,oneEach]
  have he := D.eval_compile s (hs.symm ▸ hW)
  rw [hs] at he
  change (vals (D.compile (n+n)).1 s).getD (D.compile (n+n)).2 false = _
  rw [he]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,show D=disj F from rfl,disj_eval F hF]
  have hB (a : A) : (B a).ev s=true ↔ l x=a ∧ r y=a := by
    change (((disj (L a)).ev s) && ((disj (R a)).ev s))=true ↔ _
    rw [Bool.and_eq_true,tree_bucket l a s 0 x (fun j => by simpa using one_left x y j) (member hl a),
      tree_bucket r a s n y (one_right x y) (member hr a)]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h₁,h₂⟩ := (hB a).mp he
    exact h₁.trans h₂.symm
  · intro h
    exact ⟨B (l x),List.mem_map.mpr ⟨l x,mem_toList.mpr (mem_univ _),rfl⟩,
      (hB (l x)).mpr ⟨rfl,h.symm⟩⟩

def bits {k : ℕ} (x : Fin (2^k)) : T k := fun i => x.val.testBit i.val

theorem bits_surj (k : ℕ) : Function.Surjective (@bits k) := by
  have hi : Function.Injective (@bits k) := fun x y e => Fin.ext (bits_inj x.isLt y.isLt (congrFun e))
  have hb := (Fintype.bijective_iff_injective_and_card (@bits k)).mpr ⟨hi,by simp [Fintype.card_fun]⟩
  exact hb.2

theorem rep_adj {k m : ℕ} (hm : m+4≤k) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    RepSizeAtMost (fun x y : Fin (2^k) => decide ((bits x,bits y) ∈ adjSet hm)) (2*2^k-1) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hs : Function.Surjective (core hm) := fun v => ⟨fill hm (fun _ => false) v,fill_core _ _ _⟩
  let l (x : Fin (2^k)) := twist (core hm (bits x))
  let r (x : Fin (2^k)) := core hm (bits x)
  have hR : Function.Surjective r := hs.comp (bits_surj k)
  have hL : Function.Surjective l := twist_surj.comp hR
  have he : (fun x y : Fin (2^k) => decide ((bits x,bits y)∈adjSet hm)) =
      (fun x y => decide (l x=r y)) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact adj_mem hm (bits x,bits y)
  rw [he]
  exact partition_circuit l r hL hR

end

end PEqualNP.Outside.L_lib_1685_aux

theorem PEqualNP.Outside.L_lib_1685 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 1 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let M := (2*d-1)*k/(4*d)
  let r := 2^(M + k % 2)
  let bits := fun (x : Fin (2^k)) (i : Fin k) => x.val.testBit i.val
  ∃ S : Finset ((Fin k → Bool) × (Fin k → Bool)),
    (∀ z ∈ S, joined z.1 z.2) ∧
    (∀ f : Fin k → Bool,
      (S.filter (fun z => z.1 = f)).card = r ∧
      (S.filter (fun z => z.2 = f)).card = r ∧
      (S.filter (fun z => (fun i => Bool.xor (z.1 i) (z.2 i)) = f)).card = r) ∧
    PEqualNP.Represents.RepSizeAtMost
      (fun x y : Fin (2^k) => decide ((bits x, bits y) ∈ S)) (2 * 2^k - 1) := by
  dsimp only
  intro d hd
  obtain ⟨K,hK⟩ := PEqualNP.Outside.L_lib_1685_aux.large_params d hd
  refine ⟨K,?_⟩
  intro k t hL hU hk
  obtain ⟨ht,hB⟩ := hK k t hL hk
  obtain ⟨hm,hSize⟩ := PEqualNP.Outside.L_lib_1685_aux.three_budget hd ht hU hB
  refine ⟨PEqualNP.Outside.L_lib_1685_aux.adjSet hm,?_,
    PEqualNP.Outside.L_lib_1685_aux.stats hm,PEqualNP.Outside.L_lib_1685_aux.rep_adj hm⟩
  intro z hz
  have h := (PEqualNP.Outside.L_lib_1685_aux.adj_mem hm z).mp hz
  obtain ⟨_,hu,_,hw,_,_⟩ := PEqualNP.Outside.L_lib_1685_aux.params_basic hd ht
  obtain ⟨C,hC,hL,i,j,hi,hj⟩ := PEqualNP.Outside.L_lib_1685_aux.synth hm (by nlinarith) hk
    (hu.trans (Nat.sub_le _ _)) hw z.1 z.2 h
  exact ⟨C,hC,hL.trans hSize,i,j,hi,hj⟩
