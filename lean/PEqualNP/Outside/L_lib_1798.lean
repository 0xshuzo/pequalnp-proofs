import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1798_aux

open scoped BigOperators

abbrev Digit := ZMod 3
abbrev Point (m : ℕ) := Fin m → Digit

theorem step_or_reverse : ∀ a b : Digit, a≠b → b=a+1 ∨ a=b+1 := by decide

theorem line_difference :
    ∀ f : Digit → Digit, (∀ a, f a ≠ f (a+1)) →
      ∀ a b, f (a+1)-f a=f (b+1)-f b := by decide +kernel

set_option maxRecDepth 4000 in
theorem parallel_difference :
    ∀ f g : Digit → Digit, (∀ a, f a ≠ f (a+1)) → (∀ a, g a ≠ g (a+1)) →
      (∀ a, f a ≠ g a) → ∀ a, f (a+1)-f a=g (a+1)-g a := by decide +kernel

def Proper {m : ℕ} (c : Point m → Digit) :=
  ∀ p j, c p ≠ c (Function.update p j (p j+1))

theorem jump {m : ℕ} {c : Point m → Digit} (hc : Proper c) (p : Point m) (j : Fin m)
    (a : Digit) (ha : a≠p j) :
    c p ≠ c (Function.update p j a) := by
  rcases step_or_reverse (p j) a ha.symm with he | he
  · rw [he]
    exact hc p j
  · have h := hc (Function.update p j a) j
    have hU : Function.update (Function.update p j a) j ((Function.update p j a) j+1)=p := by
      rw [Function.update_self,Function.update_idem,← he,Function.update_eq_self]
    rw [hU] at h
    exact h.symm

def derivative {m : ℕ} (c : Point m → Digit) (p : Point m) (j : Fin m) :=
  c (Function.update p j (p j+1))-c p

theorem derivative_const {m : ℕ} {c : Point m → Digit} (hc : Proper c)
    (p : Point m) (j k : Fin m) (a : Digit) :
    derivative c (Function.update p k a) j=derivative c p j := by
  let f (x : Digit) := c (Function.update p j x)
  have hf (x : Digit) : f x≠f (x+1) := by
    simpa only [Function.update_self,Function.update_idem] using hc (Function.update p j x) j
  have hp : derivative c p j=f (p j+1)-f (p j) := by simp [derivative,f,Function.update_eq_self]
  by_cases hk : k=j
  · subst k
    rw [hp,show derivative c (Function.update p j a) j=f (a+1)-f a by
      simp [derivative,f,Function.update_idem]]
    exact line_difference f hf a (p j)
  · let q := Function.update p k a
    let g (x : Digit) := c (Function.update q j x)
    have hg (x : Digit) : g x≠g (x+1) := by
      simpa only [Function.update_self,Function.update_idem] using hc (Function.update q j x) j
    by_cases ha : a=p k
    · simp [ha,Function.update_eq_self]
    · have hs (x : Digit) : f x≠g x := by
        have he : (Function.update p j x) k=p k := Function.update_of_ne hk _ _
        have H := jump hc (Function.update p j x) k a (he.symm ▸ ha)
        simpa only [f,g,q,Function.update_comm hk a x p] using H
      have hq : q j=p j := Function.update_of_ne (Ne.symm hk) _ _
      have hD : derivative c q j=g (p j+1)-g (p j) := by
        unfold derivative
        rw [← show g (q j)=c q by simp [g,Function.update_eq_self],hq]
      rw [show Function.update p k a=q from rfl,hD,hp]
      exact (parallel_difference f g hf hg hs (p j)).symm

theorem update_independent {α β γ : Type} [Fintype α] [DecidableEq α]
    (f : (α → β) → γ) (h : ∀ p j a, f (Function.update p j a)=f p) (p q : α → β) :
    f q=f p := by
  let w (S : Finset α) (i : α) := if i∈S then q i else p i
  have H (S : Finset α) : f (w S)=f p := by
    induction S using Finset.induction_on with
    | empty => rw [show w ∅=p by funext i; simp [w]]
    | insert i S hi ih =>
      have he : w (insert i S)=Function.update (w S) i (q i) := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [w]
        · simp [w,hj,Function.update_of_ne]
      rw [he,h,ih]
  rw [← show w Finset.univ=q by funext i; simp [w]]
  exact H _

noncomputable def sg (b : Bool) : Fin 3 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if b then 1 else 2

noncomputable def sgD (b : Bool) : Digit := sg b

theorem sg_eq (b : Bool) : sgD b=(if b then (1 : Digit) else 2) := by
  cases b <;> simp [sgD,sg] <;> rfl

theorem sg_inj : Function.Injective sg := by
  intro a b h
  have hn : (1 : Fin 3) ≠ 2 := by decide
  cases a <;> cases b <;> simp_all [sg,hn,Ne.symm hn]

theorem sg_nonzero (b : Bool) : sgD b≠0 := by
  intro h
  have hval : (sg b).val=0 := congrArg (fun x : Fin 3 => x.val) h
  cases b <;> simp [sg] at hval

theorem sg_repr (a : Digit) (ha : a≠0) : ∃ b : Bool, sgD b=a := by
  have H : ∀ d : Digit, d≠0 → ∃ b : Bool, (if b then (1 : Digit) else 2)=d := by decide
  obtain ⟨b,hb⟩ := H a ha
  exact ⟨b,(sg_eq b).trans hb⟩

def affine {m : ℕ} (s : Fin m → Digit) (p : Point m) : Digit :=
  ∑ j : Fin m, p j*s j

theorem affine_zero {m : ℕ} (s : Fin m → Digit) : affine s (fun _ => 0)=0 := by simp [affine]

theorem derivative_affine {m : ℕ} (s : Fin m → Digit) (p : Point m) (j : Fin m) :
    derivative (affine s) p j=s j := by
  unfold derivative affine
  let S := (Finset.univ : Finset (Fin m)).erase j
  have h₁ := Finset.sum_erase_add (s:=Finset.univ)
    (f:=fun k => Function.update p j (p j+1) k*s k) (Finset.mem_univ j)
  have h₂ := Finset.sum_erase_add (s:=Finset.univ) (f:=fun k => p k*s k) (Finset.mem_univ j)
  have hS : (∑ k ∈ S, Function.update p j (p j+1) k*s k)=∑ k ∈ S, p k*s k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [← h₁,← h₂]
  change (∑ k ∈ S, _) + Function.update p j (p j+1) j*s j - _ = _
  rw [hS,Function.update_self]
  ring

theorem affine_classify {m : ℕ} (c : Point m → Digit) (hc : Proper c)
    (h0 : c (fun _ => 0)=0) : ∃ b : Fin m → Bool, c=affine (fun j => sgD (b j)) := by
  classical
  let o : Point m := fun _ => 0
  let d (j : Fin m) := derivative c o j
  have hd (j : Fin m) : d j≠0 := sub_ne_zero.mpr (hc o j).symm
  choose b hb using fun j => sg_repr (d j) (hd j)
  let f := affine (fun j => sgD (b j))
  let δ (p : Point m) := c p-f p
  have hDiff (p : Point m) (j : Fin m) : derivative c p j=derivative f p j := by
    have H := update_independent (fun p : Point m => derivative c p j)
      (fun p k a => derivative_const hc p j k a) o p
    have hF : derivative f p j=sgD (b j) := derivative_affine (fun j => sgD (b j)) p j
    exact H.trans ((hb j).symm.trans hF.symm)
  have hNext (p : Point m) (j : Fin m) :
      δ (Function.update p j (p j+1))=δ p := by
    have h := hDiff p j
    dsimp only [derivative] at h
    unfold δ
    linear_combination h
  have hAll (p : Point m) (j : Fin m) (a : Digit) : δ (Function.update p j a)=δ p := by
    by_cases h : a=p j
    · rw [h,Function.update_eq_self]
    · rcases step_or_reverse (p j) a (Ne.symm h) with h | h
      · exact h ▸ hNext p j
      · have H := hNext (Function.update p j a) j
        rw [Function.update_self,Function.update_idem,← h,Function.update_eq_self] at H
        exact H.symm
  have hZ : δ o=0 := by
    change c (fun _ => 0) - affine (fun j => sgD (b j)) (fun _ => 0)=0
    rw [h0,affine_zero,sub_self]
  refine ⟨b,funext fun p => ?_⟩
  exact sub_eq_zero.mp ((update_independent δ hAll o p).trans hZ)

theorem affine_proper {m : ℕ} (b : Fin m → Bool) : Proper (affine (fun e => sgD (b e))) := by
  intro p j h
  have H := derivative_affine (fun e => sgD (b e)) p j
  unfold derivative at H
  rw [← h,sub_self] at H
  exact sg_nonzero _ H.symm

theorem next_digit : ∀ x : Fin 3,
    @HAdd.hAdd Digit Digit Digit inferInstance x (1 : Digit) =
      @HAdd.hAdd (Fin 3) (Fin 3) (Fin 3) inferInstance x (1 : Fin 3) := by
  intro x
  fin_cases x <;> rfl

theorem proper_as_fin {m : ℕ} (c : Point m → Digit) (d : DecidableEq (Fin m)) :
    Proper c ↔
      ∀ (p : Fin m → Fin 3) j, c p≠c (@Function.update (Fin m) (fun _ => Fin 3) d p j (p j+1)) := by
  have he : d=instDecidableEqFin m := Subsingleton.elim _ _
  subst d
  have h (p : Fin m → Fin 3) (j : Fin m) :
      @Function.update (Fin m) (fun _ => Digit) (instDecidableEqFin m) p j
        (@HAdd.hAdd Digit Digit Digit inferInstance (p j) (1 : Digit)) =
      @Function.update (Fin m) (fun _ => Fin 3) (instDecidableEqFin m) p j (p j+1) :=
    congrArg (fun a : Digit => @Function.update (Fin m) (fun _ => Digit)
      (instDecidableEqFin m) p j a) (next_digit (p j))
  constructor
  · intro hc p j
    exact (h p j) ▸ hc p j
  · intro hc p j
    exact (h p j).symm ▸ hc p j

theorem add_digit : ∀ x y : Fin 3, (x+y : Fin 3)=((x : Digit)+(y : Digit)) := by decide
theorem mul_digit : ∀ x y : Fin 3, (x*y : Fin 3)=((x : Digit)*(y : Digit)) := by decide

theorem sum_digit {α : Type*} (S : Finset α) (f : α → Fin 3) :
    (∑ i ∈ S, f i : Fin 3)=∑ i ∈ S, (f i : Digit) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S h ih =>
    simp only [Finset.sum_insert h]

noncomputable def site {n m : ℕ} (l r : Fin m → Fin n) (v : Fin n) (e : Fin m) : Fin 3 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if l e=v then 1 else if r e=v then 2 else 0

noncomputable def unit {m : ℕ} (e f : Fin m) : Fin 3 :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if f=e then 1 else 0

noncomputable def localBit {n m : ℕ} (l : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) (e : Fin m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if l e=v then x e else !x e

noncomputable def pinSum {n m : ℕ} (l r : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) : Fin 3 :=
  ∑ e : Fin m, site l r v e*sg (x e)

theorem unit_affine {m : ℕ} (x : Fin m → Digit) (e : Fin m) :
    affine x (unit e)=x e := by
  classical
  unfold affine
  rw [Finset.sum_eq_single e]
  · rw [show unit e e=1 by simp [unit]]
    exact one_mul _
  · intro j _ h
    rw [show unit e j=0 by simp [unit,h]]
    exact zero_mul _
  · simp

theorem site_affine {n m : ℕ} (l r : Fin m → Fin n) (x : Fin m → Bool) (v : Fin n) :
    affine (fun j => sgD (x j)) (site l r v)=pinSum l r x v := by
  unfold affine pinSum
  rw [sum_digit]
  exact Finset.sum_congr rfl (fun e _ => (mul_digit _ _).symm)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private abbrev Menu (k n : ℕ) := Fin k → Fin n → Bool
private abbrev Tuple (k n : ℕ) := Fin k → Fin n

private def raw {k n : ℕ} (x : Menu k n) : List Bool :=
  (List.ofFn (fun i => List.ofFn (x i))).flatten ++ [false,true]

private theorem flat_len {I : Type} {k n : ℕ} (f : Fin k → Fin n → I) :
    ((List.ofFn (fun j => List.ofFn (f j))).flatten).length = k*n := by
  rw [List.length_flatten]
  simp [List.map_ofFn,List.sum_ofFn]

private theorem flat_get {I : Type} {k n : ℕ} (f : Fin k → Fin n → I)
    (i : Fin k) (j : Fin n) (z : I) :
    ((List.ofFn (fun x => List.ofFn (f x))).flatten).getD (i.val*n+j.val) z = f i j := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,zero_mul,zero_add]
      rw [List.getD_append _ _ _ _ (by simpa using j.isLt)]
      rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
      simp
    | succ i =>
      have hl : (List.ofFn (f 0)).length = n := List.length_ofFn
      have hle : (List.ofFn (f 0)).length ≤ (i.val+1)*n+j.val := by rw [hl,Nat.add_mul]; omega
      simp only [List.getD_eq_getElem?_getD,Fin.val_succ]
      rw [List.getElem?_append_right hle,hl,
        show (i.val+1)*n+j.val-n = i.val*n+j.val by rw [Nat.add_mul]; omega]
      simpa only [List.getD_eq_getElem?_getD] using ih (fun i => f i.succ) i

private theorem raw_len {k n : ℕ} (x : Menu k n) : (raw x).length = k*n+2 := by
  unfold raw
  rw [List.length_append,flat_len]
  rfl

private def wire {k n : ℕ} (g : List Gate) (i : ℕ) (x : Menu k n) : Bool :=
  (Circuit.wires ⟨g,0⟩ (raw x)).getD i false

private theorem wire_len (g : List Gate) (x : List Bool) :
    (Circuit.wires ⟨g,0⟩ x).length = x.length+g.length := by
  induction g generalizing x with
  | nil => simp [Circuit.wires]
  | cons a g ih =>
    change (Circuit.wires ⟨g,0⟩ (x ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem wire_get (g : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (Circuit.wires ⟨g,0⟩ x).getD i false = x.getD i false := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    change (Circuit.wires ⟨g,0⟩ (x++[_])).getD i false = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem wire_old {k n : ℕ} (p q : List Gate) (i : ℕ)
    (hi : i < k*n+2+p.length) (x : Menu k n) : wire (p++q) i x = wire p i x := by
  unfold wire Circuit.wires
  rw [List.foldl_append]
  apply wire_get
  change i < (Circuit.wires ⟨p,0⟩ (raw x)).length
  simpa only [wire_len,raw_len] using hi

private theorem wire_last {k n : ℕ} (p : List Gate) (g : Gate) (x : Menu k n) :
    wire (p++[g]) (k*n+2+p.length) x = g.op.eval (g.inputs.map (fun i => wire p i x)) := by
  have h : (Circuit.wires ⟨p,0⟩ (raw x)).length = k*n+2+p.length := by rw [wire_len,raw_len]
  simp only [wire,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil] at h ⊢
  rw [← h]
  simp

private def legal (N : ℕ) (g : List Gate) : Prop :=
  PEqualNP.MetaComplexity.FanInTwo ⟨g,0⟩ ∧ ReadsBack N ⟨g,0⟩

private theorem legal_push {N : ℕ} {p : List Gate} (hp : legal N p) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hb : ∀ i ∈ g.inputs, i < N+p.length) : legal N (p++[g]) := by
  refine ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hp.1 z hz
    · rw [List.mem_singleton] at hz
      subst z
      exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg.1,hg.2⟩
  · intro j hj i hi
    change i ∈ ((p++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < p.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hp.2 j h i hi
    · have he : j = p.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hb i hi

private noncomputable def negs (g : List Gate) : ℕ :=
  (g.filter (fun a => @decide (a.op = .not) (Classical.propDecidable _))).length

private theorem negs_append (p q : List Gate) : negs (p++q) = negs p+negs q := by
  simp [negs,List.filter_append]

private theorem negs_compat (C : Circuit) : negs C.gates = PEqualNP.NotBracket.notCount C := by
  unfold negs PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro a _
  by_cases h : a.op = .not <;> simp [h]

private def Has {k n : ℕ} (p : List Gate) (i : ℕ) (f : Menu k n → Bool) :=
  i < k*n+2+p.length ∧ ∀ x, wire p i x = f x

private theorem keep {k n : ℕ} {p : List Gate} {i : ℕ} {f : Menu k n → Bool}
    (h : Has p i f) (q : List Gate) : Has (p++q) i f := by
  refine ⟨?_,fun x => (wire_old p q i h.1 x).trans (h.2 x)⟩
  have hb := h.1
  simp only [List.length_append]
  omega

private theorem lit_wire {k n : ℕ} (p : List Gate) (i : Fin k) (j : Fin n) :
    Has p (i.val*n+j.val) (fun x : Menu k n => x i j) := by
  have hi : (i.val+1)*n ≤ k*n := Nat.mul_le_mul_right n (by have := i.isLt; omega)
  rw [Nat.add_mul,one_mul] at hi
  have h : i.val*n+j.val < k*n := by have := j.isLt; omega
  refine ⟨by omega,?_⟩
  intro x
  unfold wire
  rw [wire_get p _ _ (by simp only [raw,List.length_append,List.length_cons,List.length_nil,flat_len]; omega)]
  rw [raw,List.getD_append _ _ _ _ (by rwa [flat_len])]
  exact flat_get _ i j false

private theorem const_wire {k n : ℕ} (p : List Gate) (b : Bool) :
    Has p (k*n+if b then 1 else 0) (fun _ : Menu k n => b) := by
  let a : ℕ := if b then 1 else 0
  have ha : a < 2 := by cases b <;> decide
  refine ⟨by change k*n+a < k*n+2+p.length; omega,?_⟩
  intro x
  unfold wire
  rw [wire_get p _ _ (by rw [raw_len]; change k*n+a < k*n+2; omega)]
  unfold raw
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [flat_len]; change k*n ≤ k*n+a; omega),flat_len]
  change [false,true][k*n+a-k*n]?.getD false = b
  rw [show k*n+a-k*n = a by omega]
  cases b <;> rfl

private structure Bundle {k n : ℕ} (p : List Gate) (I : Type) (f : I → Menu k n → Bool) where
  idx : I → ℕ
  spec : ∀ i, Has p (idx i) (f i)

private def bundle_keep {k n : ℕ} {p : List Gate} {I : Type} {f : I → Menu k n → Bool}
    (h : Bundle p I f) (q : List Gate) : Bundle (p++q) I f := ⟨h.idx,fun i => keep (h.spec i) q⟩

private def bundle_eq {k n : ℕ} {p : List Gate} {I : Type} {f g : I → Menu k n → Bool}
    (h : Bundle p I f) (e : ∀ i x, f i x = g i x) : Bundle p I g :=
  ⟨h.idx,fun i => ⟨(h.spec i).1,fun x => ((h.spec i).2 x).trans (e i x)⟩⟩

private def reindex {k n : ℕ} {p : List Gate} {I J : Type} {f : I → Menu k n → Bool}
    (h : Bundle p I f) (j : J → I) : Bundle p J (f ∘ j) :=
  ⟨h.idx ∘ j,fun i => h.spec (j i)⟩

private def merge {k n : ℕ} {p : List Gate} {I J : Type} {f : I → Menu k n → Bool} {g : J → Menu k n → Bool}
    (h : Bundle p I f) (h' : Bundle p J g) : Bundle p (I ⊕ J) (Sum.elim f g) :=
  ⟨Sum.elim h.idx h'.idx,fun i => Sum.rec h.spec h'.spec i⟩

private def Build {k n : ℕ} (p : List Gate) (b r : ℕ) {I : Type} (f : I → Menu k n → Bool) :=
  ∀ q, legal (k*n+2) (p++q) →
    ∃ w, legal (k*n+2) ((p++q)++w) ∧ w.length ≤ b ∧ negs w ≤ r ∧ Nonempty (Bundle ((p++q)++w) I f)

private theorem build_wires {k n : ℕ} {p : List Gate} {I : Type} {f : I → Menu k n → Bool}
    (h : Bundle p I f) : Build p 0 0 f := by
  intro q hq
  exact ⟨[],by simpa using hq,by simp,by simp [negs],⟨by simpa using bundle_keep h q⟩⟩

private theorem build_congr {k n : ℕ} {p : List Gate} {I : Type} {f g : I → Menu k n → Bool}
    {b r : ℕ} (h : Build p b r f) (e : ∀ i x, f i x = g i x) : Build p b r g := by
  intro q hq
  obtain ⟨w,hw,hb,hr,⟨H⟩⟩ := h q hq
  exact ⟨w,hw,hb,hr,⟨bundle_eq H e⟩⟩

private theorem build_seq {k n : ℕ} {p : List Gate} {I J : Type} {f : I → Menu k n → Bool}
    {g : J → Menu k n → Bool} {b₁ b₂ r₁ r₂ : ℕ} (h : Build p b₁ r₁ f)
    (hh : ∀ q, Bundle (p++q) I f → Build (p++q) b₂ r₂ g) :
    Build p (b₁+b₂) (r₁+r₂) (Sum.elim f g) := by
  intro q hq
  obtain ⟨w,hw,hb,hr,⟨H⟩⟩ := h q hq
  have H' : Bundle (p++(q++w)) I f := by simpa only [List.append_assoc] using H
  obtain ⟨v,hv,hbv,hrv,⟨G⟩⟩ := hh (q++w) H' [] (by simpa only [List.append_nil,List.append_assoc] using hw)
  refine ⟨w++v,by simpa only [List.append_nil,List.append_assoc] using hv,
    by simp only [List.length_append]; omega,by rw [negs_append]; omega,?_⟩
  have H'' : Bundle ((p++q)++(w++v)) I f := by simpa only [List.append_assoc] using bundle_keep H v
  have G' : Bundle ((p++q)++(w++v)) J g := by simpa only [List.append_nil,List.append_assoc] using G
  exact ⟨merge H'' G'⟩

private def writeGate (o : GateOp) (i j : ℕ) : Gate :=
  ⟨o,if @decide (o = .not) (gateOpDecEq o .not) then [i] else [i,j]⟩

private def isnot (o : GateOp) : Bool := @decide (o = .not) (gateOpDecEq o .not)

private theorem write_ok (o : GateOp) (i j : ℕ) (h : o = .and ∨ o = .or ∨ o = .not) :
    ((writeGate o i j).op = .and ∨ (writeGate o i j).op = .or ∨ (writeGate o i j).op = .not) ∧
      (writeGate o i j).inputs.length ≤ 2 := by
  rcases h with rfl | rfl | rfl <;> simp [writeGate]

private theorem write_reads {o : GateOp} {i j a : ℕ} (hi : i<a) (hj : j<a) :
    ∀ k ∈ (writeGate o i j).inputs, k < a := by
  intro k hk
  unfold writeGate at hk
  split at hk
  · simpa using (show k = i from List.mem_singleton.mp hk) ▸ hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact hk.elim (fun h => h ▸ hi) (fun h => h ▸ hj)

private def doOp (o : GateOp) (a b : Bool) : Bool :=
  o.eval (if isnot o then [a] else [a,b])

private theorem do_and (a b : Bool) : doOp .and a b = (a && b) := by simp [doOp,GateOp.eval,isnot]
private theorem do_or (a b : Bool) : doOp .or a b = (a || b) := by simp [doOp,GateOp.eval,isnot]
private theorem do_not (a b : Bool) : doOp .not a b = !a := by simp [doOp,GateOp.eval,isnot]

private theorem push_gate {k n : ℕ} {p : List Gate} {i j : ℕ} {a b : Menu k n → Bool}
    (hp : legal (k*n+2) p) (o : GateOp) (h : o = .and ∨ o = .or ∨ o = .not)
    (hi : Has p i a) (hj : Has p j b) :
    legal (k*n+2) (p++[writeGate o i j]) ∧
      Has (p++[writeGate o i j]) (k*n+2+p.length) (fun x => doOp o (a x) (b x)) := by
  refine ⟨legal_push hp _ (write_ok _ _ _ h) (write_reads hi.1 hj.1),by simp,?_⟩
  intro x
  rw [wire_last]
  by_cases hn : o = .not <;> simp [writeGate,doOp,isnot,hn,hi.2,hj.2]

private theorem append_nots (o : GateOp) (i j : ℕ) :
    negs [writeGate o i j] = if isnot o then 1 else 0 := by
  by_cases h : o = .not <;> simp [negs,writeGate,isnot,h]

private theorem build_gate {k n : ℕ} {p : List Gate} {i j : ℕ} {a b : Menu k n → Bool}
    (o : GateOp) (h : o = .and ∨ o = .or ∨ o = .not) (hi : Has p i a) (hj : Has p j b) :
    Build p 1 (if isnot o then 1 else 0) (fun _ : Unit => fun x => doOp o (a x) (b x)) := by
  intro q hq
  obtain ⟨hp,hw⟩ := push_gate hq o h (keep hi q) (keep hj q)
  exact ⟨[writeGate o i j],hp,by simp,(append_nots _ _ _).le,⟨⟨fun _ => _,fun _ => hw⟩⟩⟩

private theorem build_select {k n : ℕ} {p : List Gate} {I J : Type} {f : I → Menu k n → Bool}
    {b r : ℕ} (h : Build p b r f) (j : J → I) : Build p b r (f ∘ j) := by
  intro q hq
  obtain ⟨w,hw,hb,hr,⟨H⟩⟩ := h q hq
  exact ⟨w,hw,hb,hr,⟨reindex H j⟩⟩

private theorem build_many {k n : ℕ} {p : List Gate} {I J : Type} [Fintype I]
    (f : I → J → Menu k n → Bool) (b r : ℕ)
    (h : ∀ i, Build p b r (f i)) :
    Build p (Fintype.card I*b) (Fintype.card I*r) (fun ij : I × J => f ij.1 ij.2) := by
  classical
  let buildFin := fun (m : ℕ) =>
    ∀ (f : Fin m → J → Menu k n → Bool), (∀ i, Build p b r (f i)) →
      Build p (m*b) (m*r) (fun ij : Fin m × J => f ij.1 ij.2)
  have hf : ∀ m, buildFin m := by
    intro m
    induction m with
    | zero =>
      intro f _
      rw [zero_mul,zero_mul]
      exact build_wires ⟨fun z => z.1.elim0,fun z => z.1.elim0⟩
    | succ m ih =>
      intro f h
      have hprev := ih (fun i => f i.succ) (fun i => h i.succ)
      have hc : Build p (b+m*b) (r+m*r) (Sum.elim (f 0) (fun ij : Fin m × J => f ij.1.succ ij.2)) :=
        build_seq (h 0) (fun q H q' hq' => by
          have hh := hprev (q++q') (by simpa only [← List.append_assoc] using hq')
          simpa only [← List.append_assoc] using hh)
      let e (x : Fin (m+1) × J) : J ⊕ (Fin m × J) :=
        Fin.cases (.inl x.2) (fun i => .inr (i,x.2)) x.1
      have he := build_select hc e
      rw [Nat.add_mul,Nat.add_mul,one_mul,one_mul,
        Nat.add_comm (m*b) b,Nat.add_comm (m*r) r]
      apply build_congr he
      rintro ⟨i,j⟩ x
      cases i using Fin.cases <;> rfl
  let e := Fintype.equivFin I
  have ht := hf (Fintype.card I) (fun i => f (e.symm i)) (fun i => h _)
  exact build_congr (build_select ht (fun ij : I × J => (e ij.1,ij.2))) (by simp [Function.comp_def])

private theorem build_many_one {k n : ℕ} {p : List Gate} {I : Type} [Fintype I]
    (f : I → Menu k n → Bool) (b r : ℕ)
    (h : ∀ i, Build p b r (fun _ : Unit => f i)) :
    Build p (Fintype.card I*b) (Fintype.card I*r) f :=
  build_select (build_many (fun i (_ : Unit) => f i) b r h) (fun i => (i,()))

private theorem gate_bin {k n : ℕ} {p : List Gate} {i j : ℕ} {a b : Menu k n → Bool}
    (and : Bool) (hi : Has p i a) (hj : Has p j b) :
    Build p 1 0 (fun _ : Unit => fun x => if and then a x && b x else a x || b x) := by
  cases and
  · simpa [isnot,do_or] using build_gate .or (Or.inr (Or.inl rfl)) hi hj
  · simpa [isnot,do_and] using build_gate .and (Or.inl rfl) hi hj

private theorem gate_not {k n : ℕ} {p : List Gate} {i : ℕ} {a : Menu k n → Bool}
    (hi : Has p i a) : Build p 1 1 (fun _ : Unit => fun x => !a x) := by
  simpa [isnot,do_not] using build_gate .not (Or.inr (Or.inr rfl)) hi hi

private theorem fold_bits {k n : ℕ} {p : List Gate} {I : Type}
    (and : Bool) (xs : List I) (f : I → Menu k n → Bool) (F : Bundle p I f) :
    Build p xs.length 0 (fun _ : Unit => fun x =>
      if and then xs.all (fun i => f i x) else xs.any (fun i => f i x)) := by
  induction xs with
  | nil =>
    apply build_congr (build_wires ⟨fun _ => k*n+if and then 1 else 0,fun _ => const_wire p and⟩)
    intro _ x
    cases and <;> rfl
  | cons i xs ih =>
    have H := build_seq ih (fun q H => gate_bin and (keep (F.spec i) q) (H.spec ()))
    have H' := build_select H (fun _ : Unit => Sum.inr ())
    apply build_congr (by
      simpa only [List.length_cons,Nat.zero_add] using H')
    intro _ x
    cases and <;> rfl

private theorem exist_bits {k n : ℕ} {p : List Gate} {I : Type}
    (S : Finset I) (f : I → Menu k n → Bool) (F : Bundle p I f) :
    Build p S.card 0 (fun _ : Unit => fun x => @decide (∃ i ∈ S, f i x = true) (Classical.propDecidable _)) := by
  apply build_congr (by simpa using fold_bits false S.toList f F)
  intro _ x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq,List.any_eq_true,Finset.mem_toList]

private theorem all_bits {k n : ℕ} {p : List Gate} {I : Type} [Fintype I]
    (f : I → Menu k n → Bool) (F : Bundle p I f) :
    Build p (Fintype.card I) 0 (fun _ : Unit => fun x => @decide (∀ i, f i x = true) (Classical.propDecidable _)) := by
  apply build_congr (by simpa using fold_bits true (Finset.univ : Finset I).toList f F)
  intro _ x
  apply Bool.eq_iff_iff.mpr
  simp only [ite_true,decide_eq_true_eq,List.all_eq_true,Finset.mem_toList,Finset.mem_univ,true_implies]

private theorem build_le {k n : ℕ} {p : List Gate} {I : Type} {f : I → Menu k n → Bool}
    {b r b' r' : ℕ} (h : Build p b r f) (hb : b≤b') (hr : r≤r') : Build p b' r' f := by
  intro q hq
  obtain ⟨w,hw,hbw,hrw,H⟩ := h q hq
  exact ⟨w,hw,hbw.trans hb,hrw.trans hr,H⟩

private theorem build_weighted {k n : ℕ} {p : List Gate} {I : Type} [Fintype I]
    (f : I → Menu k n → Bool) (w : I → ℕ) (h : ∀ i, Build p (w i) (w i) (fun _ : Unit => f i)) :
    Build p (∑ i, w i) (∑ i, w i) f := by
  classical
  have gen (m : ℕ) (f : Fin m → Menu k n → Bool) (w : Fin m → ℕ)
      (h : ∀ i, Build p (w i) (w i) (fun _ : Unit => f i)) :
      Build p (∑ i, w i) (∑ i, w i) f := by
    induction m with
    | zero =>
      simp only [Fin.sum_univ_zero]
      exact build_wires ⟨fun i => i.elim0,fun i => i.elim0⟩
    | succ m ih =>
      have hN := ih (fun i => f i.succ) (fun i => w i.succ) (fun i => h i.succ)
      have H := build_seq (h 0) (fun q _ q' hq' => by
        have he := hN (q++q') (by simpa only [← List.append_assoc] using hq')
        simpa only [← List.append_assoc] using he)
      let e : Fin (m+1) → Unit ⊕ Fin m := Fin.cases (Sum.inl ()) Sum.inr
      rw [Fin.sum_univ_succ]
      apply build_congr (by simpa only [Nat.zero_add] using build_select H e)
      intro i x
      cases i using Fin.cases <;> rfl
  let e := Fintype.equivFin I
  have hh := gen (Fintype.card I) (fun i => f (e.symm i)) (fun i => w (e.symm i)) (fun i => h _)
  rw [← Equiv.sum_comp e.symm w]
  exact build_congr (build_select hh e) (by intro i x; simp)


open Finset

private def ker (a : Digit) : ℤ := if a=0 then 1 else if a=1 then 0 else -1
private def tr (a : Digit) : ℤ := if a=0 then 2 else -1

private theorem char_sign : ∀ a b : Digit, ker (a+b) + ker (a-b) = tr b * ker a :=
  by decide +kernel

private theorem char_all : ∀ a b : Digit,
    ker (a+0*b) + ker (a+1*b) + ker (a+2*b) = (if b=0 then 3 else 0) * ker a :=
  by decide +kernel

private theorem tr_neg : ∀ a : Digit, tr (-a)=tr a := by decide +kernel

private theorem sg_sign (b : Bool) : sgD b = if b then 1 else -1 := by
  cases b <;> rw [sg_eq] <;> decide

private theorem sgD_inj : Function.Injective sgD := sg_inj

private theorem sg_xor (a b : Bool) : sgD (a ^^ b) = sgD a * (-sgD b) := by
  cases a <;> cases b <;> simp only [sg_eq] <;> decide

private theorem shift_fin_trace {B : Type} [Fintype B] (k : ℕ)
    (w : Fin k → B → ℤ) (u : Fin k → B → Digit) (d : Fin k → ℤ)
    (c : Fin k → Digit) (h : ∀ i a, ∑ b : B, w i b * ker (a+u i b) = d i * ker (a+c i))
    (a : Digit) :
    (∑ z : Fin k → B, (∏ i, w i (z i)) * ker (a+∑ i, u i (z i))) =
      (∏ i, d i) * ker (a+∑ i, c i) := by
  classical
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => B)
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type]
    have step (b : B) :
        (∑ z : Fin k → B,
          (∏ i : Fin (k+1), w i (e (b,z) i)) * ker (a+∑ i : Fin (k+1), u i (e (b,z) i))) =
          w 0 b * ((∏ i : Fin k,d i.succ) * ker (a+u 0 b+∑ i : Fin k, c i.succ)) := by
      dsimp [e,Fin.consEquiv]
      simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      simp_rw [mul_assoc,← add_assoc a]
      rw [← mul_sum,ih (fun i => w i.succ) (fun i => u i.succ) (fun i => d i.succ)
        (fun i => c i.succ) (fun i => h i.succ)]
    simp_rw [step]
    have kernel (b : B) :
        w 0 b * ((∏ i : Fin k, d i.succ) * ker (a+u 0 b+∑ i : Fin k,c i.succ)) =
        (∏ i : Fin k,d i.succ) * (w 0 b * ker (a+(∑ i : Fin k,c i.succ)+u 0 b)) := by
      rw [show a+u 0 b+(∑ i : Fin k,c i.succ) = a+(∑ i : Fin k,c i.succ)+u 0 b by abel]
      ring
    simp_rw [kernel,← mul_sum,h 0,Fin.prod_univ_succ,Fin.sum_univ_succ]
    rw [show a+(∑ i : Fin k, c i.succ)+c 0 = a+(c 0+∑ i : Fin k,c i.succ) by abel]
    ring

private theorem shift_trace {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (w : A → B → ℤ) (u : A → B → Digit) (d : A → ℤ)
    (c : A → Digit) (h : ∀ i a, ∑ b : B, w i b * ker (a+u i b) = d i * ker (a+c i))
    (a : Digit) :
    (∑ z : A → B, (∏ i, w i (z i)) * ker (a+∑ i, u i (z i))) =
      (∏ i, d i) * ker (a+∑ i, c i) := by
  classical
  let E := Fintype.equivFin A
  let U : (Fin (Fintype.card A) → B) ≃ (A → B) := Equiv.arrowCongr E.symm (Equiv.refl B)
  rw [← U.sum_comp]
  have go (z : Fin (Fintype.card A) → B) (i : Fin (Fintype.card A)) : U z (E.symm i) = z i := by
    simp [U,Equiv.arrowCongr]
  simp_rw [← E.symm.prod_comp,← E.symm.sum_comp,go]
  exact shift_fin_trace _ (fun i => w (E.symm i)) (fun i => u (E.symm i))
    (d ∘ E.symm) (c ∘ E.symm) (fun i => h (E.symm i)) a

private theorem trace_signs {A : Type} [Fintype A] [DecidableEq A] (f : A → Digit) (a : Digit) :
    (∑ z : A → Bool, ker (a+∑ i, sgD (z i) * f i)) =
      (∏ i, tr (f i)) * ker a := by
  have step (i : A) (a : Digit) : ∑ b : Bool, (1:ℤ)*ker (a+sgD b*f i) = tr (f i)*ker (a+0) := by
    rw [Fintype.sum_bool,sg_sign,sg_sign]
    simpa [add_comm (ker (a-f i)),sub_eq_add_neg] using char_sign a (f i)
  simpa only [prod_const_one,one_mul,sum_const_zero,add_zero,Function.comp_apply] using
    shift_trace (fun (_ : A) (_ : Bool) => 1) (fun i b => sgD b*f i) (tr ∘ f)
      (fun _ => 0) step a

private theorem trace_all {A : Type} [Fintype A] [DecidableEq A] (f : A → Digit) :
    (∑ z : A → Digit, ker (∑ i, z i*f i)) =
      if (∀ i, f i=0) then (3:ℤ)^Fintype.card A else 0 := by
  classical
  let w (i : A) : ℤ := if f i=0 then 3 else 0
  have step (i : A) (a : Digit) : ∑ b : Digit, (1:ℤ)*ker (a+b*f i) = w i*ker (a+0) := by
    have cases3 : (univ : Finset Digit) = {0,1,2} := by decide +kernel
    rw [cases3,sum_insert (by decide : (0:Digit)∉({1,2} : Finset Digit)),
      sum_insert (by decide : (1:Digit)∉({2} : Finset Digit)),sum_singleton]
    simpa only [one_mul,add_assoc,add_zero] using char_all a (f i)
  have h := shift_trace (fun (_ : A) (_ : Digit) => 1) (fun i b => b*f i)
      w (fun _ => 0) step 0
  have k0 : ker 0=1 := by decide
  simp only [prod_const_one,one_mul,zero_add,sum_const_zero,k0,mul_one] at h
  rw [h]
  by_cases H : ∀ i, f i=0
  · simp [H,w]
  · push_neg at H
    obtain ⟨i,hi⟩ := H
    have h0 : w i=0 := if_neg hi
    rw [prod_eq_zero (mem_univ i) h0,if_neg (fun hh => hi (hh i))]

private def allowedCount (L : Digit → Bool) : ℕ := ∑ z : Digit, (L z).toNat

private def exceptional (L : Digit → Bool) : Digit :=
  if L 1 != L 2 then (if L 0 == L 1 then 2 else 1) else 0

private def listWeight (t : Digit) (L : Digit → Bool) : ℤ :=
  if t=0 then allowedCount L else
    if allowedCount L=1 then 1 else if allowedCount L=2 then -1 else 0

private theorem trace_column : ∀ (t a : Digit) (L : Digit → Bool),
    (∑ b : Digit, ((L b).toNat : ℤ) * ker (a+t*b)) =
      listWeight t L * ker (a+t*exceptional L) := by decide +kernel

private theorem count_columns {A : Type} [Fintype A] [DecidableEq A] (t : A → Digit) (L : A → Digit → Bool) :
    (∑ c : A → Digit, (∏ i, ((L i (c i)).toNat : ℤ)) * ker (∑ i, t i*c i)) =
      (∏ i, listWeight (t i) (L i)) * ker (∑ i, t i*exceptional (L i)) := by
  simpa only [zero_add] using shift_trace (fun i b => ((L i b).toNat : ℤ)) (fun i b => t i*b)
    (fun i => listWeight (t i) (L i)) (fun i => t i*exceptional (L i))
    (fun i a => trace_column (t i) a (L i)) 0

private def pot {A : Type} (t : A → Digit) (u : Option A) : Digit := u.elim 0 t

private def column {A : Type} [DecidableEq A] (x y : Option A) (i : A) : Digit :=
  (if x=some i then 1 else 0) - (if y=some i then 1 else 0)

private noncomputable def pins {A E : Type} [Fintype E] [DecidableEq A]
    (l r : E → Option A) (z : E → Bool) (i : A) : Digit :=
  ∑ e, column (l e) (r e) i * sgD (z e)

private theorem sum_column {A : Type} [Fintype A] [DecidableEq A] (t : A → Digit) (u v : Option A) :
    (∑ i, t i * column u v i) = pot t u - pot t v := by
  classical
  have s (q : Option A) : (∑ i, t i*(if q=some i then 1 else 0)) = pot t q := by
    cases q with
    | none => simp [pot]
    | some j =>
      rw [sum_eq_single j]
      · simp [pot]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
  simp_rw [column,mul_sub,sum_sub_distrib,s]

private noncomputable def goodCount {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (L : A → Digit → Bool) : ℤ :=
  ∑ z : E → Bool, ∏ i, ((L i (pins l r z i)).toNat : ℤ)

private theorem Fourier {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (L : A → Digit → Bool) :
    (3:ℤ)^Fintype.card A * goodCount l r L =
      ∑ t : A → Digit, (∏ e, tr (pot t (l e)-pot t (r e))) *
        ((∏ i, listWeight (t i) (L i)) * ker (∑ i, t i*exceptional (L i))) := by
  classical
  let P (b : A → Digit) := ∏ i, ((L i (b i)).toNat : ℤ)
  have sum_equ (z : E → Bool) :
      (∑ c : A → Digit, P c * (∑ t : A → Digit, ker (∑ i,t i*(c i-pins l r z i)))) =
        (3:ℤ)^Fintype.card A * P (pins l r z) := by
    simp_rw [trace_all]
    have eq (c : A → Digit) : (∀ i, c i-pins l r z i=0) ↔ c=pins l r z := by
      simp only [sub_eq_zero]
      constructor
      · intro h; exact funext h
      · rintro rfl; simp
    simp_rw [eq,mul_ite,mul_zero]
    simp [mul_comm]
  have H₁ : (3:ℤ)^Fintype.card A * goodCount l r L =
      ∑ t : A → Digit, ∑ c : A → Digit, ∑ z : E → Bool, P c * ker (∑ i,t i*(c i-pins l r z i)) := by
    rw [goodCount,mul_sum]
    let f (z : E → Bool) (c t : A → Digit) := P c * ker (∑ i,t i*(c i-pins l r z i))
    calc
      _ = ∑ z : E → Bool, ∑ c : A → Digit, ∑ t : A → Digit, f z c t := by
        apply sum_congr rfl
        intro z _
        simp_rw [f,← mul_sum]
        exact (sum_equ z).symm
      _ = ∑ c : A → Digit, ∑ z : E → Bool, ∑ t : A → Digit, f z c t := sum_comm
      _ = ∑ c : A → Digit, ∑ t : A → Digit, ∑ z : E → Bool, f z c t :=
        sum_congr rfl (fun c _ => sum_comm)
      _ = ∑ t : A → Digit, ∑ c : A → Digit, ∑ z : E → Bool, f z c t := sum_comm
  rw [H₁]
  apply sum_congr rfl
  intro t _
  let dif (e : E) := pot t (l e)-pot t (r e)
  have load (z : E → Bool) (c : A → Digit) :
      (∑ i, t i*(c i-pins l r z i)) = (∑ i,t i*c i)+(∑ e, sgD (z e)*(-dif e)) := by
    simp_rw [mul_sub,sum_sub_distrib,pins,mul_sum]
    rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset E))]
    have hs (e : E) :
        (∑ i, t i*(column (l e) (r e) i*sgD (z e))) = sgD (z e)*dif e := by
      simp_rw [← mul_assoc,← sum_mul,sum_column]
      exact mul_comm _ _
    simp_rw [hs,mul_neg,sum_neg_distrib,sub_eq_add_neg]
  have tsum (c : A → Digit) :
      (∑ z : E → Bool, P c*ker (∑ i,t i*(c i-pins l r z i))) =
        (∏ e, tr (dif e)) * (P c * ker (∑ i,t i*c i)) := by
    rw [← mul_sum]
    simp_rw [load,trace_signs,tr_neg]
    ring
  simp_rw [tsum,← mul_sum]
  rw [count_columns t L]

private def act {A E : Type} [DecidableEq A] (S : Finset E) (l r : E → A) :=
  S.image l ∪ S.image r

private def cut {A E : Type} (S : Finset E) (l r : E → A) (f : A → Bool) :=
  S.filter (fun e => f (l e)≠f (r e))

private noncomputable def cuts {A E : Type} [Fintype A] [DecidableEq A] [DecidableEq E]
    (S : Finset E) (l r : E → A) (q : ℕ) :=
  (univ.image (cut S l r)).filter (fun D => D.card=q)

private theorem mem_cuts {A E : Type} [Fintype A] [DecidableEq A] [DecidableEq E]
    {S : Finset E} {l r : E → A} {q : ℕ} {D : Finset E} :
    D∈cuts S l r q ↔ D.card=q ∧ ∃ f, cut S l r f=D := by
  simp [cuts,and_comm]

private theorem cut_sub {A E : Type} (S : Finset E) (l r : E → A) (f : A → Bool) :
    cut S l r f ⊆ S := filter_subset _ _

private theorem active_deg {A E : Type} [DecidableEq A] [DecidableEq E]
    (S : Finset E) (l r : E → A) (hne : ∀ e∈S,l e≠r e)
    (q : ℕ) (hmin : ∀ f, 0 < (cut S l r f).card → q ≤ (cut S l r f).card) :
    q*(act S l r).card ≤ 2*S.card := by
  classical
  let v := act S l r
  let L (a : A) := (S.filter (fun e => l e=a)).card
  let R (a : A) := (S.filter (fun e => r e=a)).card
  have hl : (∑ a ∈ v, L a)=S.card :=
    (card_eq_sum_card_fiberwise (fun e he => mem_union_left _ (mem_image_of_mem _ he))).symm
  have hr : (∑ a ∈ v, R a)=S.card :=
    (card_eq_sum_card_fiberwise (fun e he => mem_union_right _ (mem_image_of_mem _ he))).symm
  have ha (a : A) (ha : a∈v) : q≤L a+R a := by
    let b (x : A) := decide (x=a)
    have he : cut S l r b = (S.filter (fun e => l e=a)) ∪ (S.filter (fun e => r e=a)) := by
      ext e
      by_cases H : e∈S
      · have n := hne e H
        by_cases hL : l e=a <;> by_cases hR : r e=a <;> simp [cut,b,H,hL,hR]
        exact (n (hL.trans hR.symm)).elim
      · simp [cut,H]
    have hd : Disjoint (S.filter (fun e => l e=a)) (S.filter (fun e => r e=a)) :=
      disjoint_left.mpr (fun e he hf =>
        (hne e (mem_filter.mp he).1) ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
    have hn : (cut S l r b).Nonempty := by
      rw [he]
      rcases mem_union.mp ha with H | H
      · obtain ⟨e,he,h⟩ := mem_image.mp H
        exact ⟨e,mem_union_left _ (mem_filter.mpr ⟨he,h⟩)⟩
      · obtain ⟨e,he,h⟩ := mem_image.mp H
        exact ⟨e,mem_union_right _ (mem_filter.mpr ⟨he,h⟩)⟩
    have H := hmin b (card_pos.mpr hn)
    rwa [he,card_union_of_disjoint hd] at H
  have H := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,hl,hr] at H
  change v.card*q ≤ _ at H
  change q*v.card ≤ 2*S.card
  rw [Nat.mul_comm q]
  omega

private theorem count_cuts {A E : Type} [Fintype A] [DecidableEq A] [DecidableEq E]
    (q : ℕ) (hq : 0<q) (S : Finset E) (l r : E → A)
    (hne : ∀ e∈S,l e≠r e) (hmin : ∀ f, 0 < (cut S l r f).card → q ≤ (cut S l r f).card) :
    (cuts S l r q).card ≤ (act S l r).card * ((act S l r).card-1) := by
  classical
  have go (k : ℕ) : ∀ (S : Finset E) (l r : E → A), (∀ e∈S,l e≠r e) →
      (∀ f, 0 < (cut S l r f).card → q ≤ (cut S l r f).card) →
      (act S l r).card=k → (cuts S l r q).card ≤ (act S l r).card*((act S l r).card-1) := by
    refine Nat.strong_induction_on k ?_
    intro k ih S l r hne hmin hK
    let F := cuts S l r q
    by_cases hk : k ≤ 2
    · by_cases hf : F.Nonempty
      · obtain ⟨D,hD⟩ := hf
        obtain ⟨hd,f,hfd⟩ := mem_cuts.mp hD
        obtain ⟨e,he⟩ := card_pos.mp (hd.symm ▸ hq)
        have hes : e∈S := cut_sub S l r f (hfd.symm ▸ he)
        have ha : act S l r = {l e,r e} := by
          symm
          apply eq_of_subset_of_card_le
          · intro x hx
            rcases mem_insert.mp hx with h|h
            · exact mem_union_left _ (h.symm ▸ mem_image_of_mem l hes)
            · exact mem_union_right _ ((mem_singleton.mp h).symm ▸ mem_image_of_mem r hes)
          · rw [card_pair (hne e hes)]
            exact hK.symm ▸ hk
        have hC : ∀ D∈F, D=S := by
          intro X hx
          obtain ⟨hc,g,hg⟩ := mem_cuts.mp hx
          obtain ⟨v,hv⟩ := card_pos.mp (hc.symm ▸ hq)
          have hv' := mem_filter.mp (hg.symm ▸ hv : v∈cut S l r g)
          have lr (x : E) (hx : x∈S) : (l x=l e ∧ r x=r e) ∨ (l x=r e ∧ r x=l e) := by
            have h1 : l x∈act S l r := mem_union_left _ (mem_image_of_mem _ hx)
            have h2 : r x∈act S l r := mem_union_right _ (mem_image_of_mem _ hx)
            rw [ha] at h1 h2
            simp only [mem_insert,mem_singleton] at h1 h2
            obtain h₁|h₁ := h1 <;> obtain h₂|h₂ := h2
            · exact (hne x hx (h₁.trans h₂.symm)).elim
            · exact Or.inl ⟨h₁,h₂⟩
            · exact Or.inr ⟨h₁,h₂⟩
            · exact (hne x hx (h₁.trans h₂.symm)).elim
          have hne' : g (l e) ≠ g (r e) := by
            rcases lr v hv'.1 with ⟨ha,hb⟩|⟨ha,hb⟩
            · simpa [ha,hb] using hv'.2
            · exact Ne.symm (by simpa [ha,hb] using hv'.2)
          rw [← hg]
          refine subset_antisymm (cut_sub _ _ _ _) (fun e' hE => ?_)
          apply mem_filter.mpr
          refine ⟨hE,?_⟩
          rcases lr e' hE with ⟨ha,hb⟩|⟨ha,hb⟩
          · simpa [ha,hb] using hne'
          · simpa [ha,hb] using Ne.symm hne'
        have hle : F.card≤1 := by
          simpa using card_le_card (show F ⊆ {S} from fun D hD => mem_singleton.mpr (hC D hD))
        have h2 : (act S l r).card=2 := by rw [ha,card_pair (hne e hes)]
        rw [h2]
        exact hle.trans (by decide)
      · have h0 : F = ∅ := not_nonempty_iff_eq_empty.mp hf
        change F.card ≤ _
        simp [h0]
    · have hk' : 2<k := by omega
      let N := S.card
      have hD (D : Finset E) (hD : D∈F) : D.card=q ∧ D⊆S := by
        obtain ⟨h, f, rfl⟩ := mem_cuts.mp hD
        exact ⟨h,cut_sub _ _ _ _⟩
      have hdeg := active_deg S l r hne q hmin
      rw [hK] at hdeg
      have hN : q ≤ N := by
        have h := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
        omega
      have contract (e : E) (he : e∈S) :
          (F.filter (fun D => e∉D)).card ≤ (k-1)*(k-2) := by
        let g (v : A) := if v=r e then l e else v
        let L := g ∘ l
        let R := g ∘ r
        let T := S.filter (fun e => L e≠R e)
        have ref (f : A → Bool) : cut T L R f = cut S l r (f ∘ g) := by
          ext v
          simp only [cut,T,L,R,mem_filter,Function.comp_apply]
          constructor
          · exact fun H => ⟨H.1.1,H.2⟩
          · rintro ⟨hS,hne⟩
            exact ⟨⟨hS,fun E => hne (congrArg f E)⟩,hne⟩
        have hAct : act T L R ⊆ (act S l r).erase (r e) := by
          intro v hv
          have him (a : A) (ha : a∈act S l r) : g a∈(act S l r).erase (r e) := by
            by_cases H : a=r e
            · have hle : l e∈act S l r := mem_union_left _ (mem_image_of_mem l he)
              simpa only [g,H,if_pos] using mem_erase.mpr ⟨hne e he,hle⟩
            · simp [g,H,ha]
          rcases mem_union.mp hv with h | h
          · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
            exact him (l f) (mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hf).1))
          · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
            exact him (r f) (mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hf).1))
        have hSmall : (act T L R).card ≤ k-1 := by
          have H := card_le_card hAct
          have hre : r e∈act S l r := mem_union_right _ (mem_image_of_mem r he)
          rwa [card_erase_of_mem hre,hK] at H
        have same : F.filter (fun D => e∉D) = cuts T L R q := by
          ext D
          rw [mem_filter,mem_cuts,mem_cuts]
          constructor
          · rintro ⟨⟨hC,f,rfl⟩,hn⟩
            have hfr : f (l e)=f (r e) := by
              by_contra hh
              exact hn (mem_filter.mpr ⟨he,hh⟩)
            have EQ : f ∘ g = f := by
              funext a
              by_cases H : a=r e <;> simp [g,H,hfr]
            exact ⟨hC,f,(ref f).trans (congrArg (cut S l r) EQ)⟩
          · rintro ⟨hC,f,heq⟩
            refine ⟨⟨hC,f ∘ g,(ref f).symm.trans heq⟩,?_⟩
            rw [← heq,cut,mem_filter]
            simp [L,R,g,hne e he]
        rw [same]
        have H := ih (act T L R).card (by omega) T L R
          (fun e he => (mem_filter.mp he).2) (fun f hf => by rw [ref] at hf ⊢; exact hmin _ hf) rfl
        exact H.trans (Nat.mul_le_mul hSmall (by omega))
      have dbl : (∑ e ∈ S, (F.filter (fun D => e∉D)).card) = F.card*(N-q) := by
        have H : (∑ e ∈ S, (F.filter (fun D => e∉D)).card) =
            ∑ D ∈ F, (S \ D).card := by
          have hb (e : E) : (F.filter (fun D => e∉D)).card = ∑ D ∈ F, (if e∉D then 1 else 0 : ℕ) :=
            (Finset.sum_boole (fun D => e∉D) F).symm
          have hs (D : Finset E) : (S\D).card = ∑ e ∈ S, (if e∉D then 1 else 0 : ℕ) := by
            rw [sdiff_eq_filter,Finset.sum_boole]
            simp
          simp_rw [hb,hs]
          exact sum_comm
        rw [H]
        have hconst : ∀ D∈F, (S\D).card=N-q := fun D hd => by
          rw [card_sdiff_of_subset (hD D hd).2,(hD D hd).1]
        simp_rw [sum_congr rfl hconst,sum_const,nsmul_eq_mul,Nat.cast_id]
      have hU : F.card*(N-q) ≤ N*((k-1)*(k-2)) := by
        rw [← dbl]
        exact (sum_le_sum contract).trans_eq (by simp [N,nsmul_eq_mul,Nat.cast_id])
      have hV : N*(k-2) ≤ (N-q)*k := by
        have hN' : N-q+q=N := Nat.sub_add_cancel hN
        have hk'' : k-2+2=k := Nat.sub_add_cancel (by omega)
        nlinarith only [hdeg,congrArg (fun x => x*k) hN',congrArg (fun x => x*N) hk'']
      have hW : F.card*(N*(k-2)) ≤ k*(k-1)*(N*(k-2)) := calc
        _ ≤ F.card*((N-q)*k) := Nat.mul_le_mul_left _ hV
        _ = (F.card*(N-q))*k := by ring
        _ ≤ (N*((k-1)*(k-2)))*k := Nat.mul_le_mul_right _ hU
        _ = _ := by ring
      rw [hK]
      exact Nat.le_of_mul_le_mul_right hW (Nat.mul_pos (hq.trans_le hN) (by omega))
  exact go _ S l r hne hmin rfl

private abbrev Signature (A E : Type) := Finset A × Finset E

private noncomputable def sig {A E : Type} [Fintype A] [Fintype E]
    (l r : E → Option A) (t : A → Digit) : Signature A E :=
  (univ.filter (fun v => t v=0),univ.filter (fun e => pot t (l e)=pot t (r e)))

private theorem zero_iff {A E : Type} [Fintype A] [Fintype E]
    (l r : E → Option A) (t : A → Digit) (v : A) : v∈(sig l r t).1 ↔ t v=0 := by
  simp [sig]

private theorem edge_iff {A E : Type} [Fintype A] [Fintype E]
    (l r : E → Option A) (t : A → Digit) (e : E) :
    e∈(sig l r t).2 ↔ pot t (l e)=pot t (r e) := by simp [sig]

private noncomputable def sigs {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) : Finset (Signature A E) :=
  univ.image (sig l r)

private theorem sig_proof {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) {S : Signature A E} (hS : S∈sigs l r) :
    ∃ t, sig l r t=S := by simpa [sigs] using hS

private abbrev Live {A : Type} [Fintype A] [DecidableEq A] (Z : Finset A) :=
  ↥((univ : Finset A) \ Z)

private theorem live {A : Type} [Fintype A] [DecidableEq A] {Z : Finset A} (x : Live Z) :
    x.val∉Z := (mem_sdiff.mp x.property).2

private def near {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) (x y : Live Z) :=
  ∃ e, l e = some x.val ∧ r e = some y.val

private abbrev Conn {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) := Relation.EqvGen (near l r Z)

private noncomputable def comp {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) (x : Live Z) : Finset (Live Z) := by
  classical exact univ.filter (Conn l r Z x)

private theorem comp_spec {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) (x y : Live Z) :
    y∈comp l r Z x ↔ Conn l r Z x y := by simp [comp]

private theorem comp_eq {A E : Type} [Fintype A] [DecidableEq A]
    {l r : E → Option A} {Z : Finset A} (x y : Live Z) :
    comp l r Z x = comp l r Z y ↔ Conn l r Z x y := by
  constructor
  · intro h
    have hy := (comp_spec l r Z y y).mpr (.refl _)
    exact (comp_spec l r Z x y).mp (h.symm ▸ hy)
  · intro h
    ext u
    rw [comp_spec,comp_spec]
    exact ⟨fun z => .trans _ _ _ (.symm _ _ h) z,fun z => .trans _ _ _ h z⟩

private noncomputable def groups {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) : Finset (Finset (Live Z)) :=
  univ.image (comp l r Z)

private noncomputable def groupOf {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) (x : Live Z) : ↥(groups l r Z) :=
  ⟨comp l r Z x,mem_image_of_mem _ (mem_univ _)⟩

private theorem group_mem {A E : Type} [Fintype A] [DecidableEq A]
    {l r : E → Option A} {Z : Finset A} (g : ↥(groups l r Z)) (x : Live Z) :
    x∈g.val ↔ groupOf l r Z x=g := by
  obtain ⟨y,_,hy⟩ := mem_image.mp g.property
  simp only [Subtype.ext_iff,groupOf,← hy,comp_spec,comp_eq]
  exact ⟨fun h => .symm _ _ h,fun h => .symm _ _ h⟩

private theorem group_surj {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) : Function.Surjective (groupOf l r Z) := by
  intro g
  obtain ⟨x,_,h⟩ := mem_image.mp g.property
  exact ⟨x,Subtype.ext h⟩

private theorem phase_link : ∀ a b c d : Digit, a≠0 → b≠0 → c≠0 → d≠0 →
    (a=b ↔ c=d) → (a=c ↔ b=d) := by decide +kernel

private theorem phase_same : ∀ a b : Digit, a≠0 → b≠0 →
    sgD (decide (a=b)) * b=a := by
  have h : ∀ a b : Digit, a≠0 → b≠0 →
      (if decide (a=b) then (1:Digit) else -1)*b=a := by decide +kernel
  simpa only [sg_sign] using h

private noncomputable def twist {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) (t : A → Digit) (b : ↥(groups l r Z) → Bool) (x : A) : Digit :=
  if h : x∈Z then 0 else sgD (b (groupOf l r Z ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩))*t x

private theorem twist_sig {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]
    (l r : E → Option A) (t : A → Digit) (Z : Finset A) (hZ : Z=(sig l r t).1)
    (b : ↥(groups l r Z) → Bool) :
    sig l r (twist l r Z t b) = sig l r t := by
  have val (x : A) : x∈Z ↔ t x=0 := hZ ▸ zero_iff l r t x
  have hzero (x : A) : twist l r Z t b x=0 ↔ t x=0 := by
    by_cases H : x∈Z
    · simp [twist,H,(val x).mp H]
    · simp [twist,H,sg_nonzero]
  have hZero (x : A) : 0=twist l r Z t b x ↔ 0=t x :=
    ⟨fun h => ((hzero x).mp h.symm).symm,fun h => ((hzero x).mpr h.symm).symm⟩
  apply Prod.ext
  · ext x
    simp only [zero_iff,hzero]
  · ext e
    simp only [edge_iff]
    cases hl : l e with
    | none =>
      cases hr : r e with
      | none => rfl
      | some y => exact hZero y
    | some x =>
      cases hr : r e with
      | none => simp [pot,hzero]
      | some y =>
        change (twist l r Z t b x = twist l r Z t b y) ↔ t x=t y
        by_cases hx : x∈Z
        · rw [show twist l r Z t b x=0 by simp [twist,hx],(val x).mp hx]
          exact hZero y
        by_cases hy : y∈Z
        · rw [show twist l r Z t b y=0 by simp [twist,hy],(val y).mp hy]
          exact hzero x
        let X : Live Z := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
        let Y : Live Z := ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩
        have he : groupOf l r Z X = groupOf l r Z Y :=
          Subtype.ext ((comp_eq X Y).mpr (.rel _ _ ⟨e,hl,hr⟩))
        simp only [twist,dif_neg hx,dif_neg hy]
        change (sgD (b (groupOf l r Z X))*t x=sgD (b (groupOf l r Z Y))*t y) ↔ t x=t y
        rw [he]
        exact mul_right_inj' (sg_nonzero _)

private theorem twist_bij {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]
    [DecidableEq E] (l r : E → Option A) (t : A → Digit)
    (Z : Finset A) (hZ : Z=(sig l r t).1) :
    Function.Bijective (fun b : ↥(groups l r Z) → Bool => ⟨twist l r Z t b,twist_sig l r t Z hZ b⟩ :
      (↥(groups l r Z) → Bool) → {x // sig l r x = sig l r t}) := by
  classical
  have val (x : A) : x∈Z ↔ t x=0 := hZ ▸ zero_iff l r t x
  constructor
  · intro b c he
    funext g
    obtain ⟨x,hx⟩ := group_surj l r Z g
    have eq := congrFun (congrArg Subtype.val he) x.val
    change twist l r Z t b x.val=twist l r Z t c x.val at eq
    simp only [twist,dif_neg (live x)] at eq
    change sgD (b (groupOf l r Z x))*t x.val=sgD (c (groupOf l r Z x))*t x.val at eq
    rw [hx] at eq
    exact sgD_inj ((mul_left_inj' (fun h => live x ((val _).mpr h))).mp eq)
  · rintro ⟨w,hw⟩
    have hW (x : A) : x∈Z ↔ w x=0 := by
      rw [← zero_iff l r w x,hw,hZ]
    have edge (x y : Live Z) (h : near l r Z x y) :
        (w x.val=t x.val ↔ w y.val=t y.val) := by
      obtain ⟨e,hl,hr⟩ := h
      have hE := congrArg (fun S : Signature A E => e∈S.2) hw
      simp only [edge_iff,hl,hr,pot,Option.elim_some] at hE
      exact phase_link _ _ _ _
        (fun h => live x ((hW _).mpr h)) (fun h => live y ((hW _).mpr h))
        (fun h => live x ((val _).mpr h)) (fun h => live y ((val _).mpr h)) (Iff.of_eq hE)
    have eqv (x y : Live Z) (h : Conn l r Z x y) :
        (w x.val=t x.val ↔ w y.val=t y.val) := by
      induction h with
      | rel x y h => exact edge x y h
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    choose rep hr using group_surj l r Z
    let b (g : ↥(groups l r Z)) := @decide (w (rep g).val=t (rep g).val) (Classical.propDecidable _)
    refine ⟨b,Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : x∈Z
    · simp [twist,hx,(hW _).mp hx]
    · let a : Live Z := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
      let g := groupOf l r Z a
      have hh : Conn l r Z (rep g) a :=
        (comp_eq _ _).mp (congrArg Subtype.val (hr g))
      have he : b g = decide (w x=t x) := by
        apply Bool.eq_iff_iff.mpr
        simpa [b,a] using eqv _ _ hh
      simp only [twist,dif_neg hx]
      change sgD (b g)*t x=w x
      rw [he]
      exact phase_same _ _ (fun h => hx ((hW x).mpr h)) (fun h => hx ((val x).mpr h))

private noncomputable def groupPhase {A E : Type} [Fintype A] [DecidableEq A]
    {l r : E → Option A} {Z : Finset A} (t : A → Digit) (L : A → Digit → Bool)
    (g : ↥(groups l r Z)) : Digit :=
  ∑ x ∈ g.val, t x.val*exceptional (L x.val)

private theorem twist_phase {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]
    {l r : E → Option A} {Z : Finset A} (t : A → Digit) (b : ↥(groups l r Z) → Bool)
    (L : A → Digit → Bool) :
    (∑ x, twist l r Z t b x*exceptional (L x)) =
      ∑ g, sgD (b g)*groupPhase t L g := by
  classical
  have step (x : Live Z) :
      twist l r Z t b x.val*exceptional (L x.val) =
        sgD (b (groupOf l r Z x))*(t x.val*exceptional (L x.val)) := by
    rw [twist,dif_neg (live x),mul_assoc]
  rw [← sum_filter_add_sum_filter_not (univ : Finset A) (fun v => v∉Z)]
  have hZero : (∑ x ∈ (univ : Finset A).filter (fun x => ¬ x∉Z),
      twist l r Z t b x*exceptional (L x))=0 := by
    apply sum_eq_zero
    intro x hx
    have hz : x∈Z := not_not.mp (mem_filter.mp hx).2
    simp [twist,hz]
  rw [hZero,add_zero,← sdiff_eq_filter]
  rw [← sum_coe_sort ((univ : Finset A)\Z) (fun x => twist l r Z t b x*exceptional (L x))]
  simp_rw [step]
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (groupOf l r Z x))]
  apply sum_congr rfl
  intro g _
  simp only [groupPhase,mul_sum]
  have hFilt : (univ.filter (fun x => groupOf l r Z x=g) : Finset (Live Z)) = g.val := by
    ext x
    simp [group_mem]
  rw [← hFilt]
  exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])

private noncomputable def rep {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) : A → Digit :=
  (sig_proof l r s.property).choose

private theorem rep_spec {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) : sig l r (rep l r s) = s.val :=
  (sig_proof l r s.property).choose_spec

private noncomputable def phase {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) (L : A → Digit → Bool)
    (g : ↥(groups l r s.val.1)) : Digit :=
  groupPhase (rep l r s) L g

private noncomputable def siteWeight {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) (L : A → Digit → Bool) (v : A) : ℤ :=
  listWeight (rep l r s v) (L v)

private noncomputable def contrib {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) (L : A → Digit → Bool) : ℤ :=
  (∏ v, siteWeight l r s L v) * (∏ g, tr (phase l r s L g))

private theorem weight_sig {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {t : A → Digit} {s : ↥(sigs l r)} (hs : sig l r t=s.val)
    (L : A → Digit → Bool) (v : A) :
    listWeight (t v) (L v) = siteWeight l r s L v := by
  have z : (t v=0) ↔ (rep l r s v=0) := by
    rw [← zero_iff l r t, ← zero_iff l r (rep l r s),hs,rep_spec]
  unfold siteWeight listWeight
  by_cases H : t v=0
  · rw [if_pos H,if_pos (z.mp H)]
  · rw [if_neg H,if_neg (fun h => H (z.mpr h))]

private theorem fibre_sum {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) (L : A → Digit → Bool) :
    (∑ t ∈ (univ : Finset (A → Digit)).filter (fun t => sig l r t=s.val),
      (∏ i, listWeight (t i) (L i)) * ker (∑ i, t i*exceptional (L i))) = contrib l r s L := by
  classical
  let T := (univ : Finset (A → Digit)).filter (fun t => sig l r t=s.val)
  let z := s.val.1
  let a := rep l r s
  have hi : z=(sig l r a).1 := (congrArg Prod.fst (rep_spec l r s)).symm
  let f (b : ↥(groups l r z) → Bool) : {w // sig l r w = sig l r a} :=
    ⟨twist l r z a b,twist_sig l r a z hi b⟩
  have hb : Function.Bijective f := twist_bij l r a z hi
  let e : (↥(groups l r z) → Bool) ≃ ↥T := (Equiv.ofBijective f hb).trans
    (Equiv.subtypeEquivRight (fun t => by simp [T,rep_spec,a]))
  have h (b : ↥(groups l r z) → Bool) : (e b).val=twist l r z a b := rfl
  change (∑ t ∈ T, _) = _
  rw [← sum_coe_sort T (fun t => (∏ i, listWeight (t i) (L i))*ker (∑ i,t i*exceptional (L i)))]
  rw [← e.sum_comp]
  simp_rw [h,twist_phase,weight_sig ((twist_sig l r a z hi _).trans (rep_spec l r s)),← mul_sum]
  have hS : (∑ b : ↥(groups l r z) → Bool, ker (∑ g, sgD (b g)*groupPhase a L g)) =
      ∏ g : ↥(groups l r z), tr (groupPhase a L g) := by
    simpa only [zero_add,mul_one,show ker 0=1 by decide] using trace_signs (fun g => groupPhase a L g) 0
  rw [hS]
  rfl

private def edgeFactor (n j : ℕ) : ℤ := (2:ℤ)^j*(-1)^(n-j)

private theorem edge_prod {A E : Type} [Fintype A] [Fintype E]
    (l r : E → Option A) (t : A → Digit) :
    (∏ e, tr (pot t (l e)-pot t (r e))) = edgeFactor (Fintype.card E) (sig l r t).2.card := by
  classical
  let D := (sig l r t).2
  let u (e : E) := tr (pot t (l e)-pot t (r e))
  change (∏ e, u e)=edgeFactor _ D.card
  have a : (∏ e ∈ D,u e)=(2:ℤ)^D.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro e he
    simp [u,tr,(edge_iff l r t e).mp he]
  have b : (∏ e ∈ (univ : Finset E) \ D,u e)=(-1:ℤ)^(Fintype.card E-D.card) := by
    rw [← card_univ,← card_sdiff_of_subset (subset_univ D),← prod_const]
    apply prod_congr rfl
    intro e he
    have he' := (mem_sdiff.mp he).2
    simp [u,tr,sub_eq_zero,show pot t (l e)≠pot t (r e) from fun h => he' ((edge_iff l r t e).mpr h)]
  have split : (∏ e ∈ D,u e) * (∏ e ∈ (univ : Finset E) \ D,u e) = ∏ e, u e := by
    have hd : Disjoint D ((univ : Finset E) \ D) :=
      disjoint_left.mpr fun e he he' => (mem_sdiff.mp he').2 he
    rw [← prod_union hd,union_sdiff_of_subset (subset_univ _)]
  rw [← split,a,b]
  rfl

private theorem group_fourier {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (L : A → Digit → Bool) :
    (3:ℤ)^Fintype.card A * goodCount l r L =
      ∑ s : ↥(sigs l r), edgeFactor (Fintype.card E) s.val.2.card * contrib l r s L := by
  classical
  rw [Fourier]
  let f (t : A → Digit) := (∏ i, listWeight (t i) (L i)) * ker (∑ i, t i*exceptional (L i))
  change (∑ t, (∏ e, tr (pot t (l e)-pot t (r e))) * f t) = _
  simp only [edge_prod]
  let sel (t : A → Digit) : ↥(sigs l r) := ⟨sig l r t,mem_image_of_mem _ (mem_univ _)⟩
  rw [← sum_fiberwise_of_maps_to (fun t _ => mem_univ (sel t))]
  apply sum_congr rfl
  intro s _
  have HE : (univ.filter (fun t => sel t=s) : Finset (A → Digit)) =
      univ.filter (fun t => sig l r t=s.val) := by
    ext t
    simp [sel,Subtype.ext_iff]
  rw [HE]
  have step (t) (ht : t∈(univ : Finset (A → Digit)).filter (fun t => sig l r t=s.val)) :
      edgeFactor (Fintype.card E) (sig l r t).2.card * f t =
        edgeFactor (Fintype.card E) s.val.2.card * f t := by rw [(mem_filter.mp ht).2]
  rw [sum_congr rfl step,← mul_sum]
  exact congrArg (edgeFactor (Fintype.card E) s.val.2.card * ·) (fibre_sum l r s L)

private def inner {A E : Type} [Fintype E] (l r : E → Option A) : Finset E :=
  univ.filter (fun e => (l e).isSome ∧ (r e).isSome)

private def src {A E : Type} [Fintype E] {l r : E → Option A} (e : ↥(inner l r)) : A :=
  (l e.val).get (mem_filter.mp e.property).2.1

private def dst {A E : Type} [Fintype E] {l r : E → Option A} (e : ↥(inner l r)) : A :=
  (r e.val).get (mem_filter.mp e.property).2.2

private theorem src_eq {A E : Type} [Fintype E] {l r : E → Option A} (e : ↥(inner l r)) :
    l e.val=some (src e) := (Option.some_get _).symm

private theorem dst_eq {A E : Type} [Fintype E] {l r : E → Option A} (e : ↥(inner l r)) :
    r e.val=some (dst e) := (Option.some_get _).symm

private def outsideAt {A E : Type} [Fintype E] [DecidableEq A] (l r : E → Option A) (v : A) : Finset E :=
  univ.filter (fun e => (l e=some v ∧ r e=none) ∨ (r e=some v ∧ l e=none))

private theorem ext_sub {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]
    (l r : E → Option A) {t : A → Digit} {v : A} (hv : v∈(sig l r t).1) :
    outsideAt l r v ⊆ (sig l r t).2 := by
  have hv' := (zero_iff l r t v).mp hv
  intro e he
  apply (edge_iff l r t e).mpr
  rcases (mem_filter.mp he).2 with ⟨hL,hR⟩|⟨hR,hL⟩ <;> simp [hL,hR,pot,hv']

private theorem ext_disjoint {A E : Type} [Fintype E] [DecidableEq A]
    (l r : E → Option A) {v w : A} (h : v≠w) :
    Disjoint (outsideAt l r v) (outsideAt l r w) := by
  apply disjoint_left.mpr
  intro e hv hw
  simp only [outsideAt,mem_filter,mem_univ,true_and] at hv hw
  rcases hv with ⟨hL,hR⟩|⟨hL,hR⟩ <;> rcases hw with ⟨hL',hR'⟩|⟨hL',hR'⟩
  · exact h (Option.some.inj (hL.symm.trans hL'))
  · have H := hR.symm.trans hL'
    cases H
  · have H := hR.symm.trans hL'
    cases H
  · exact h (Option.some.inj (hL.symm.trans hL'))

private theorem switch_cut : ∀ s t a b : Bool, s≠t →
    (a=b ↔ (s ^^ a)≠(t ^^ b)) := by decide +kernel

private theorem lift_cut {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e, l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e))
    (t : A → Digit) (hz : (sig l r t).1 = ∅) :
    ∃ f : A → Bool, (cut univ (src (l:=l) (r:=r)) dst f).map (Function.Embedding.subtype _) = (sig l r t).2 := by
  classical
  have hNZ (x : A) : t x≠0 := by
    intro H
    have he := (zero_iff l r t x).mpr H
    rw [hz] at he
    exact notMem_empty _ he
  choose b h using fun a => sg_repr (t a) (hNZ a)
  refine ⟨fun a => side a ^^ b a,?_⟩
  ext e
  constructor
  · intro hE
    obtain ⟨a,ha,he⟩ := mem_map.mp hE
    change a.val=e at he
    subst e
    rw [edge_iff,src_eq a,dst_eq a]
    simp only [pot,Option.elim_some]
    rw [← h (src a),← h (dst a),sgD_inj.eq_iff]
    exact (switch_cut _ _ _ _ (hb a)).mpr (mem_filter.mp ha).2
  · intro he
    have H := (edge_iff l r t e).mp he
    have hi : e∈inner l r := by
      cases hL : l e <;> cases hR : r e
      · exact (hlr e (hL.trans hR.symm)).elim
      · exact (hNZ _ (by simpa [hL,hR,pot] using H.symm)).elim
      · simp [hL,hR,pot,hNZ] at H
      · simp [inner,hL,hR]
    let a : ↥(inner l r) := ⟨e,hi⟩
    refine mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(switch_cut _ _ _ _ (hb a)).mp ?_⟩,rfl⟩
    change pot t (l a.val)=pot t (r a.val) at H
    rw [src_eq a,dst_eq a] at H
    simp only [pot,Option.elim_some,← h,sgD_inj.eq_iff] at H
    exact H

private theorem small_sig {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {q : ℕ} (hq : 0<q)
    (ext : ∀ v, q ≤ (outsideAt l r v).card)
    (t : A → Digit) (hW : (sig l r t).2.card≤q) :
    (sig l r t).1 = ∅ ∨ ∃ v, sig l r t=({v},outsideAt l r v) := by
  classical
  by_cases H : (sig l r t).1.Nonempty
  · obtain ⟨v,hv⟩ := H
    have Hset : outsideAt l r v = (sig l r t).2 :=
      eq_of_subset_of_card_le (ext_sub l r hv) (hW.trans (ext v))
    refine Or.inr ⟨v,Prod.ext ?_ Hset.symm⟩
    ext w
    simp only [mem_singleton]
    constructor
    · intro hw
      by_contra hne
      obtain ⟨e,he⟩ := card_pos.mp (hq.trans_le (ext w))
      have hg : e∈outsideAt l r v := Hset.symm ▸ ext_sub l r hw he
      exact disjoint_left.mp (ext_disjoint l r hne) he hg
    · rintro rfl; exact hv
  · exact Or.inl (not_nonempty_iff_eq_empty.mp H)

private theorem base_sig {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e,l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e)) :
    sig l r (fun v => sgD (side v)) = (∅,∅) := by
  apply Prod.ext
  · ext v
    simp [zero_iff,sg_nonzero]
  · ext e
    simp only [edge_iff,notMem_empty,iff_false]
    cases hL : l e with
    | none =>
      cases hR : r e with
      | none => exact (hlr e (hL.trans hR.symm)).elim
      | some y => exact fun H => sg_nonzero (side y) (by simpa [pot,hL,hR] using H.symm)
    | some x =>
      cases hR : r e with
      | none => simpa [pot,hL,hR] using sg_nonzero (side x)
      | some y =>
        let a : ↥(inner l r) := ⟨e,by simp [inner,hL,hR]⟩
        have hx : src a=x := Option.some.inj ((src_eq a).symm.trans hL)
        have hy : dst a=y := Option.some.inj ((dst_eq a).symm.trans hR)
        simpa [pot,hL,hR,hx,hy,sgD_inj.eq_iff] using hb a

private noncomputable def shapes {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (q : ℕ) : Finset (↥(sigs l r)) :=
  univ.filter (fun s => s.val.2.card=q)

private theorem shape_bound {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e, l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e)) {q : ℕ} (hq : 0<q)
    (ext : ∀ v, q ≤ (outsideAt l r v).card)
    (hm : ∀ f : A → Bool, 0 < (cut univ (src (l:=l) (r:=r)) dst f).card →
       q ≤ (cut univ (src (l:=l) (r:=r)) dst f).card) :
    (shapes l r q).card ≤ (Fintype.card A)^2 := by
  classical
  let s := shapes l r q
  let B : Finset (Finset (↥(inner l r))) := cuts univ src dst q
  let S : Finset (Signature A E) :=
    (B.image (fun D => (∅,D.map (Function.Embedding.subtype _)))) ∪
      (univ.image (fun v : A => ({v},outsideAt l r v)))
  have he : (s.image Subtype.val) ⊆ S := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    have Wq := (mem_filter.mp hw).2
    obtain ⟨t,ht⟩ := sig_proof l r w.property
    have hsmall := small_sig hq ext t (ht.symm ▸ Wq.le)
    rcases hsmall with hz|⟨v,hv⟩
    · obtain ⟨f,hf⟩ := lift_cut hlr side hb t hz
      have he : (cut univ (src (l:=l) (r:=r)) dst f).card=q := by
        have h := congrArg Finset.card hf
        rw [card_map,ht,Wq] at h
        exact h
      have hb' : cut univ (src (l:=l) (r:=r)) dst f ∈ B := mem_cuts.mpr ⟨he,f,rfl⟩
      exact mem_union_left _ (mem_image.mpr ⟨_,hb',Prod.ext (hz.symm.trans (congrArg Prod.fst ht))
        (hf.trans (congrArg Prod.snd ht))⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,hv.symm.trans ht⟩)
  have hB := count_cuts q hq univ (src (l:=l) (r:=r)) dst
    (fun e _ H => hlr _ ((src_eq e).trans ((congrArg some H).trans (dst_eq e).symm))) hm
  have a := card_le_univ (act univ (src (l:=l) (r:=r)) dst)
  have hB' : B.card ≤ Fintype.card A * (Fintype.card A-1) :=
    hB.trans (Nat.mul_le_mul a (Nat.sub_le_sub_right a _))
  have hS : S.card ≤ B.card+Fintype.card A := (card_union_le _ _).trans
    (Nat.add_le_add card_image_le (by simpa using (card_image_le (s:=(univ:Finset A)))))
  have H := card_le_card he
  rw [card_image_of_injective _ Subtype.val_injective] at H
  have h' := H.trans (hS.trans (Nat.add_le_add_right hB' _))
  have hNat (n : ℕ) : n*(n-1)+n=n^2 := by cases n <;> simp <;> ring
  rwa [hNat] at h'

private theorem low_sig {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e,l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e)) {q : ℕ} (hq : 0<q)
    (hext : ∀ v, q ≤ (outsideAt l r v).card)
    (hm : ∀ f : A → Bool, 0 < (cut univ (src (l:=l) (r:=r)) dst f).card →
       q ≤ (cut univ (src (l:=l) (r:=r)) dst f).card)
    (t : A → Digit) (ht : (sig l r t).2.card < q) : sig l r t = (∅,∅) := by
  rcases small_sig hq hext t ht.le with h | ⟨v,hv⟩
  · obtain ⟨f,hf⟩ := lift_cut hlr side hb t h
    have he := congrArg Finset.card hf
    rw [card_map] at he
    have hz : (sig l r t).2.card=0 := by
      by_contra H
      have hh : q ≤ (cut univ (src (l:=l) (r:=r)) dst f).card := hm f (by omega)
      omega
    exact Prod.ext h (card_eq_zero.mp hz)
  · have hh := congrArg (fun x : Signature A E => x.2.card) hv
    exact ((not_le_of_gt ht) (hh.symm ▸ hext v)).elim

private theorem sum_modEq {I : Type} (d : ℤ) (S : Finset I) (f g : I → ℤ)
    (h : ∀ i∈S, f i ≡ g i [ZMOD d]) :
    (∑ i∈S,f i) ≡ (∑ i∈S,g i) [ZMOD d] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

private def oddI (x : ℤ) : Bool := decide (x%2=1)

private theorem mod2_val (x : ℤ) : x%2 = (oddI x).toNat := by
  have ha := Int.emod_nonneg x (by decide : (2:ℤ)≠0)
  have hb := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
  by_cases h : x%2=1
  · simp [oddI,h]
  · have h0 : x%2=0 := by omega
    simp [oddI,h0]

private theorem odd_add (a b : ℤ) : oddI (a+b) = (oddI a ^^ oddI b) := by
  change decide ((a+b)%2=1) = (oddI a ^^ oddI b)
  have he := (Int.add_emod a b 2).trans (congrArg₂ (fun x y : ℤ => (x+y)%2) (mod2_val a) (mod2_val b))
  rw [he]
  cases oddI a <;> cases oddI b <;> rfl

private theorem odd_mul (a b : ℤ) : oddI (a*b) = (oddI a && oddI b) := by
  change decide ((a*b)%2=1) = (oddI a && oddI b)
  have he := (Int.mul_emod a b 2).trans (congrArg₂ (fun x y : ℤ => (x*y)%2) (mod2_val a) (mod2_val b))
  rw [he]
  cases oddI a <;> cases oddI b <;> rfl

private theorem odd_pow (a : ℤ) (h : oddI a=true) (n : ℕ) : oddI (a^n)=true := by
  induction n with
  | zero => rw [pow_zero]; decide
  | succ n ih => simp [pow_succ,odd_mul,ih,h]

private theorem odd_mod (x y : ℤ) : (x ≡ y [ZMOD 2]) ↔ oddI x=oddI y := by
  constructor
  · intro h
    unfold oddI
    rw [h]
  · intro h
    change x%2=y%2
    rw [mod2_val,mod2_val,h]

private theorem trunc {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e,l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e)) {q : ℕ} (hq : 0<q)
    (hext : ∀ v, q ≤ (outsideAt l r v).card)
    (hm : ∀ f : A → Bool, 0 < (cut univ (src (l:=l) (r:=r)) dst f).card →
       q ≤ (cut univ (src (l:=l) (r:=r)) dst f).card)
    (base : ↥(sigs l r)) (hbase : base.val=(∅,∅)) (L : A → Digit → Bool) :
    (3:ℤ)^Fintype.card A * goodCount l r L ≡
      (-1:ℤ)^Fintype.card E*contrib l r base L +
      (2:ℤ)^q*(∑ s∈shapes l r q, contrib l r s L) [ZMOD (2:ℤ)^(q+1)] := by
  classical
  rw [group_fourier]
  let U (s : ↥(sigs l r)) := if s=base then (-1:ℤ)^Fintype.card E*contrib l r base L else 0
  let V (s : ↥(sigs l r)) := if s.val.2.card=q then (2:ℤ)^q*contrib l r s L else 0
  have hb0 : base.val.2.card=0 := by rw [hbase]; rfl
  have he : (∑ s, (U s+V s)) =
      (-1:ℤ)^Fintype.card E*contrib l r base L+(2:ℤ)^q*(∑ s∈shapes l r q, contrib l r s L) := by
    rw [sum_add_distrib]
    have hU : (∑ s, U s)=(-1:ℤ)^Fintype.card E*contrib l r base L := by simp [U]
    have hV : (∑ s, V s)=(2:ℤ)^q*(∑ s∈shapes l r q, contrib l r s L) := by
      rw [mul_sum,shapes,sum_filter]
    rw [hU,hV]
  rw [← he]
  apply sum_modEq
  intro s _
  by_cases H : s=base
  · subst s
    simp [edgeFactor,hb0,U,V,show (0:ℕ)≠q by omega]
  · have Hq : q ≤ s.val.2.card := by
      by_contra h
      exact H (Subtype.ext (((rep_spec l r s).symm.trans
        (low_sig hlr side hb hq hext hm _ (by rw [rep_spec]; omega))).trans hbase.symm))
    by_cases hs : s.val.2.card=q
    · simp only [U,V,H,if_false,hs,if_true,zero_add,edgeFactor]
      have HH : (-1:ℤ)^(Fintype.card E-q) ≡ 1 [ZMOD 2] :=
        (odd_mod _ _).mpr (by rw [odd_pow _ (by decide)]; decide)
      have hh := (HH.mul_left' (c:=(2:ℤ)^q)).mul_right (contrib l r s L)
      simpa only [pow_succ,mul_one] using hh
    · simp only [U,V,H,hs,if_false,zero_add,edgeFactor]
      have hn : q+1 ≤ s.val.2.card := by omega
      apply Int.modEq_zero_iff_dvd.mpr
      refine ⟨(2:ℤ)^(s.val.2.card-(q+1))*(-1)^(Fintype.card E-s.val.2.card)*contrib l r s L,?_⟩
      rw [← mul_assoc ((2:ℤ)^(q+1)), ← mul_assoc ((2:ℤ)^(q+1)), ← pow_add,Nat.add_sub_of_le hn]

private def recip (p q : ℕ) : ℤ := Nat.gcdA (3^p) (2^(q+1))

private theorem recip_mod (p q : ℕ) :
    recip p q*(3:ℤ)^p ≡ 1 [ZMOD (2:ℤ)^(q+1)] := by
  have H : Nat.Coprime (3^p) (2^(q+1)) := Nat.Coprime.pow p (q+1) (by decide)
  have h := Nat.gcd_eq_gcd_ab (3^p) (2^(q+1))
  have hp : Nat.gcd (3^p) (2^(q+1))=1 := H
  rw [hp] at h
  push_cast at h
  refine Int.modEq_iff_add_fac.mpr ⟨Nat.gcdB (3^p) (2^(q+1)),?_⟩
  unfold recip
  linear_combination h

private theorem recip_odd (p q : ℕ) : oddI (recip p q)=true := by
  have h : (2:ℤ) ∣ (2:ℤ)^(q+1) := ⟨2^q,by rw [pow_succ,mul_comm]⟩
  have hm := (odd_mod _ _).mp ((recip_mod p q).of_dvd h)
  rw [odd_mul,odd_pow _ (by decide),Bool.and_true] at hm
  exact hm

private def ibit (q : ℕ) (x : ℤ) : Bool := oddI (x/(2:ℤ)^q)

private theorem ibit_add (q : ℕ) (x a : ℤ) :
    ibit q (x+(2:ℤ)^q*a) = (ibit q x ^^ oddI a) := by
  unfold ibit
  rw [Int.add_mul_ediv_left _ _ (by positivity : (2:ℤ)^q ≠ 0),odd_add]

private theorem ibit_mod (q : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD (2:ℤ)^(q+1)]) :
    ibit q x = ibit q y := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_add_fac.mp h
  rw [ha,pow_succ,mul_assoc,ibit_add,odd_mul]
  simp [oddI]

private theorem ibit_nat (q x : ℕ) : ibit q (x:ℤ) = x.testBit q := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold ibit oddI
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact_mod_cast Iff.rfl

private theorem count_bit {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e,l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e)) {q : ℕ} (hq : 0<q)
    (hext : ∀ v, q ≤ (outsideAt l r v).card)
    (hm : ∀ f : A → Bool, 0 < (cut univ (src (l:=l) (r:=r)) dst f).card →
       q ≤ (cut univ (src (l:=l) (r:=r)) dst f).card)
    (base : ↥(sigs l r)) (hbase : base.val=(∅,∅)) (L : A → Digit → Bool) :
    ibit q (goodCount l r L) =
      (ibit q (recip (Fintype.card A) q * ((-1:ℤ)^Fintype.card E*contrib l r base L)) ^^
        oddI (∑ s∈shapes l r q, contrib l r s L)) := by
  let b := recip (Fintype.card A) q
  have h := (trunc hlr side hb hq hext hm base hbase L).mul_left b
  rw [← mul_assoc] at h
  have h' := (recip_mod (Fintype.card A) q).mul_right (goodCount l r L)
  rw [one_mul] at h'
  have hh := ibit_mod q _ _ (h'.symm.trans h)
  let D := ∑ s ∈ shapes l r q, contrib l r s L
  change ibit q _ = ibit q (b*((-1:ℤ)^Fintype.card E*contrib l r base L+(2:ℤ)^q*D)) at hh
  have he : b*((2:ℤ)^q*D)=(2:ℤ)^q*(b*D) := by ring
  rw [mul_add,he,ibit_add,odd_mul,show oddI b=true from recip_odd _ _,Bool.true_and] at hh
  exact hh

private abbrev Bld {n : ℕ} (g : List Gate) (s : ℕ) {X : Type} (f : X → Menu n 3 → Bool) :=
  Build g s s f

private theorem bwiden {n : ℕ} {p : List Gate} {a b : ℕ} {I : Type} {f : I → Menu n 3 → Bool}
    (h : Bld p a f) (hb : a≤b) : Bld p b f := build_le h hb hb

private theorem bconst {n : ℕ} (p : List Gate) {I : Type} (b : I → Bool) :
    Bld p 0 (fun (i : I) (_ : Menu n 3) => b i) :=
  build_wires ⟨fun i => n*3+if b i then 1 else 0,fun i => const_wire p (b i)⟩

private theorem bbin {n : ℕ} {p : List Gate} {a b : Menu n 3 → Bool} {i j : ℕ}
    (op : Bool) (h₁ : Has p i a) (h₂ : Has p j b) :
    Bld p 1 (fun _ : Unit => fun x => if op then a x && b x else a x || b x) :=
  build_le (gate_bin op h₁ h₂) (by decide) (by decide)

private theorem bxor {n : ℕ} {p : List Gate} {a b : Menu n 3 → Bool} {i j : ℕ}
    (h₁ : Has p i a) (h₂ : Has p j b) : Bld p 4 (fun _ : Unit => fun x => a x ^^ b x) := by
  have h := build_seq (bbin true h₁ h₂) (fun q H => gate_not (H.spec ()))
  have h' := build_seq h (fun q _ => bbin false (keep h₁ q) (keep h₂ q))
  have h'' := build_seq h' (fun q H => bbin true (H.spec (.inr ())) (H.spec (.inl (.inr ()))))
  apply build_congr (build_select h'' (fun _ : Unit => Sum.inr ()))
  intro _ x
  change ((a x || b x) && !(a x && b x)) = (a x ^^ b x)
  cases a x <;> cases b x <;> rfl

private theorem bfold {n : ℕ} {p : List Gate} {I : Type}
    (b : Bool) (xs : List I) (f : I → Menu n 3 → Bool) (F : Bundle p I f) :
    Bld p xs.length (fun _ : Unit => fun x => if b then xs.all (fun i => f i x) else xs.any (fun i => f i x)) :=
  build_le (fold_bits b xs f F) le_rfl (Nat.zero_le _)

private theorem bparity {n : ℕ} {p : List Gate} {I : Type}
    (xs : List I) (f : I → Menu n 3 → Bool) (F : Bundle p I f) :
    Bld p (4*xs.length) (fun _ : Unit => fun x => oddI ((xs.map fun i => ((f i x).toNat : ℤ)).sum)) := by
  induction xs with
  | nil =>
    apply build_congr (bconst p (fun _ : Unit => false))
    intro _ x
    rfl
  | cons i xs ih =>
    have h := build_seq ih (fun q H => bxor (keep (F.spec i) q) (H.spec ()))
    apply build_congr (by simpa only [List.length_cons,Nat.mul_succ] using build_select h (fun _ : Unit => Sum.inr ()))
    intro _ x
    simp only [Function.comp_apply,Sum.elim_inr,List.map_cons,List.sum_cons,odd_add]
    cases f i x <;> rfl

private theorem truth3 {n : ℕ} {p : List Gate} (a : Fin n)
    (f : (Fin 3 → Bool) → Bool) :
    Bld p 56 (fun _ : Unit => fun x => f (x a)) := by
  classical
  let sig (b : Fin 3 → Bool) (x : Menu n 3) := f b && decide (x a=b)
  have hs (b : Fin 3 → Bool) : Bld p 6 (fun _ : Unit => sig b) := by
    cases h : f b with
    | false =>
      apply bwiden (build_congr (bconst p (fun _ : Unit => false)) ?_) (by decide)
      intro _ x
      simp [sig,h]
    | true =>
      let test (j : Fin 3) (x : Menu n 3) := x a j == b j
      have step (j : Fin 3) : Bld p 1 (fun _ : Unit => test j) := by
        cases hj : b j
        · apply build_congr (gate_not (lit_wire p a j))
          intro _ x
          simp [test,hj]
        · apply bwiden (build_wires (I:=Unit) ⟨fun _ => a.val*3+j.val,fun _ => ?_⟩) (by decide)
          simpa [test,hj] using lit_wire p a j
      have H : Bld p 3 test := by simpa using build_many_one test 1 1 step
      have F := build_seq H (fun q B => bfold true ((univ : Finset (Fin 3)).toList) test B)
      apply build_congr (by simpa using build_select F (fun _ : Unit => Sum.inr ()))
      intro _ x
      apply Bool.eq_iff_iff.mpr
      simp [sig,h,test]
      exact ⟨funext,fun h => congrFun h⟩
  have G : Bld p 48 sig := by
    simpa [Fintype.card_fun] using build_many_one sig 6 6 hs
  have H := build_seq G (fun q B => bfold false ((univ : Finset (Fin 3 → Bool)).toList) sig B)
  apply build_congr (by simpa [Fintype.card_fun] using build_select H (fun _ : Unit => Sum.inr ()))
  intro _ x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Sum.elim_inr,if_false,List.any_eq_true,mem_toList,mem_univ,true_and,
    sig,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨b,hf,he⟩ => he.symm ▸ hf,fun h => ⟨x a,h,rfl⟩⟩

private abbrev Feature := Digit ⊕ Fin 3

private def feat (x : Digit → Bool) : Feature → Bool :=
  Sum.elim (fun i => decide (exceptional x=i))
    (fun i => if i=0 then decide (allowedCount x=1 ∨ allowedCount x=2)
      else if i=1 then decide (allowedCount x=2) else oddI (allowedCount x))

private theorem features {A : Type} [Fintype A] {n : ℕ} {p : List Gate} (get : A → Fin n) :
    Bld p (336*Fintype.card A) (fun z : A × Feature => fun x => feat (x (get z.1)) z.2) := by
  let f (a : A) (j : Feature) (x : Menu n 3) := feat (x (get a)) j
  have h (a : A) : Bld p 336 (f a) := by
    have step (j : Feature) := truth3 (p:=p) (get a) (fun l => feat l j)
    simpa [Feature,Fintype.card_fin,ZMod.card] using build_many_one (f a) 56 56 step
  simpa [f,Nat.mul_comm] using build_many f 336 336 h

private def hot {n : ℕ} (f : Menu n 3 → Digit) (d : Digit) (x : Menu n 3) : Bool := decide (f x=d)

private theorem add_hot {n : ℕ} {p : List Gate} (f g : Menu n 3 → Digit)
    (F : Bundle p Digit (hot f)) (G : Bundle p Digit (hot g)) :
    Bld p 18 (hot (fun x => f x+g x)) := by
  let test (d a : Digit) (x : Menu n 3) := hot f a x && hot g (d-a) x
  have step (d a : Digit) : Bld p 1 (fun _ : Unit => test d a) := bbin true (F.spec a) (G.spec (d-a))
  have row (d : Digit) : Bld p 6 (fun _ : Unit => hot (fun x => f x+g x) d) := by
    have R : Bld p 3 (test d) := by simpa [ZMod.card] using build_many_one (test d) 1 1 (step d)
    have G := build_seq R (fun q B => bfold false ((univ : Finset Digit).toList) (test d) B)
    apply build_congr (by simpa [ZMod.card] using build_select G (fun _ : Unit => Sum.inr ()))
    intro _ x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Sum.elim_inr,if_false,List.any_eq_true,mem_toList,mem_univ,
      true_and,test,Bool.and_eq_true,hot,decide_eq_true_eq]
    exact ⟨fun ⟨a,ha,hb⟩ => by rw [← ha] at hb; rw [hb]; abel,
      fun h => ⟨f x,rfl,by rw [← h]; abel⟩⟩
  simpa [ZMod.card] using build_many_one (hot (fun x => f x+g x)) 6 6 row

private theorem fold_hot {n : ℕ} {p : List Gate} {I : Type} (xs : List I)
    (f : I → Menu n 3 → Digit) (F : Bundle p (I × Digit) (fun a => hot (f a.1) a.2)) :
    Bld p (18*xs.length) (hot (fun x => (xs.map fun a => f a x).sum)) := by
  induction xs with
  | nil =>
    apply build_congr (bconst p (fun d : Digit => decide (0=d)))
    intro d _; rfl
  | cons a xs ih =>
    have Q := build_seq ih (fun q M => add_hot (f a) _ (reindex (bundle_keep F q) (fun i => (a,i))) M)
    apply build_congr (by simpa only [List.length_cons,Nat.mul_succ] using build_select Q (fun d : Digit => Sum.inr d))
    intro d _; rfl

private theorem cards_groups {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) :
    (∑ g : ↥(groups l r Z), g.val.card) = Fintype.card (Live Z) := by
  classical
  have H (g : ↥(groups l r Z)) :
      (univ.filter (fun x => groupOf l r Z x=g) : Finset (Live Z)) = g.val := by
    ext x
    simp [group_mem]
  exact ((card_eq_sum_card_fiberwise (fun x _ => mem_univ (groupOf l r Z x))).trans
    (sum_congr rfl (fun g _ => congrArg Finset.card (H g)))).symm.trans card_univ

private theorem group_size {A E : Type} [Fintype A] [DecidableEq A]
    (l r : E → Option A) (Z : Finset A) :
    (groups l r Z).card ≤ Fintype.card A :=
  (card_image_le (s:=(univ : Finset (Live Z)))).trans
    (by rw [card_univ,Fintype.card_coe]; exact card_le_univ _)

private theorem phase_circ {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {n : ℕ} {p : List Gate} (get : A → Fin n) (s : ↥(sigs l r))
    (F : Bundle p (A × Feature) (fun z x => feat (x (get z.1)) z.2)) :
    Bld p (18*Fintype.card A) (fun g : ↥(groups l r s.val.1) => fun x =>
      decide (phase l r s (fun v => x (get v)) g=0)) := by
  classical
  let z := s.val.1
  let a := rep l r s
  let funs (v : Live z) (x : Menu n 3) := a v.val*exceptional (x (get v.val))
  have N (v : Live z) : a v.val≠0 := by
    intro H
    have h := (zero_iff l r a v.val).mpr H
    rw [rep_spec] at h
    exact live v h
  let wires : Bundle p (Live z × Digit) (fun g => hot (funs g.1) g.2) :=
    bundle_eq (reindex F (fun g => (g.1.val,.inl ((a g.1.val)⁻¹*g.2)))) (by
      intro g x
      apply Bool.eq_iff_iff.mpr
      simpa [feat,hot,funs,mul_comm] using
        ((eq_inv_mul_iff_mul_eq₀ (N g.1)) : exceptional (x (get g.1.val)) = (a g.1.val)⁻¹*g.2 ↔
          a g.1.val*exceptional (x (get g.1.val))=g.2))
  let h (g : ↥(groups l r z)) (x : Menu n 3) := decide (phase l r s (fun v => x (get v)) g=0)
  have per (g : ↥(groups l r z)) : Bld p (18*g.val.card) (fun _ : Unit => h g) := by
    have Q := build_select (fold_hot g.val.toList funs wires) (fun _ : Unit => (0 : Digit))
    apply build_congr (by simpa using Q)
    intro _ x
    simp [hot,h,phase,groupPhase,funs,a,Finset.sum_map_toList] <;> rfl
  apply bwiden (build_weighted h (fun g => 18*g.val.card) per)
  rw [← mul_sum,cards_groups,Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

private theorem ball {n : ℕ} {p : List Gate} {I : Type} [Fintype I]
    (f : I → Menu n 3 → Bool) (F : Bundle p I f) :
    Bld p (Fintype.card I) (fun _ : Unit => fun x =>
      @decide (∀ i, f i x=true) (Classical.propDecidable _)) :=
  build_le (all_bits f F) le_rfl (Nat.zero_le _)

private theorem odd_prod {I : Type} (S : Finset I) (f : I → ℤ) :
    oddI (∏ i∈S,f i)=true ↔ ∀ i∈S, oddI (f i)=true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [oddI]
  | @insert i S hi ih => simp [prod_insert hi,odd_mul,ih]

private theorem odd_sig {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {n : ℕ} {p : List Gate} (get : A → Fin n) (s : ↥(sigs l r))
    (F : Bundle p (A × Feature) (fun z x => feat (x (get z.1)) z.2)) :
    Bld p (21*Fintype.card A) (fun _ : Unit => fun x => oddI (contrib l r s (fun v => x (get v)))) := by
  classical
  let G := ↥(groups l r s.val.1)
  let part (g : G) (x : Menu n 3) := decide (phase l r s (fun v => x (get v)) g=0)
  let neg (g : G) (x : Menu n 3) := !part g x
  let addr (i : A) : Fin 3 := if rep l r s i=0 then 2 else 0
  let a (i : A) (x : Menu n 3) := feat (x (get i)) (.inr (addr i))
  have val (i : A) (x : Menu n 3) : a i x = oddI (siteWeight l r s (fun v => x (get v)) i) := by
    by_cases h : rep l r s i=0
    · simp [a,addr,h,feat,siteWeight,listWeight]
    · by_cases h1 : allowedCount (x (get i))=1 <;>
        by_cases h2 : allowedCount (x (get i))=2 <;> simp [a,addr,h,feat,siteWeight,listWeight,h1,h2,oddI]
  have valG (g : G) (x : Menu n 3) :
      neg g x = oddI (tr (phase l r s (fun v => x (get v)) g)) := by
    by_cases h : phase l r s (fun v => x (get v)) g=0 <;> simp [neg,part,tr,h,oddI]
  have N (q : List Gate) (H : Bundle (p++q) G part) : Bld (p++q) (Fintype.card G) neg :=
    by simpa [neg] using build_many_one neg 1 1 (fun g => gate_not (H.spec g))
  have stage := build_seq (phase_circ get s F) N
  have prodG (q : List Gate) (H : Bundle (p++q) (G ⊕ G) (Sum.elim part neg)) :
      Bld (p++q) (Fintype.card A + Fintype.card G) (fun _ : Unit => fun x =>
        @decide (∀ i : A ⊕ G, Sum.elim a neg i x=true) (Classical.propDecidable _)) :=
    by simpa only [Fintype.card_sum] using (ball (Sum.elim a neg)
      (merge (reindex (bundle_keep F q) (fun i => (i,.inr (addr i)))) (reindex H Sum.inr)))
  have prod := build_seq stage prodG
  have hSize : Fintype.card G ≤ Fintype.card A := by simpa [G,Fintype.card_coe] using group_size l r s.val.1
  refine bwiden (build_congr (build_select prod (fun _ : Unit => Sum.inr ())) ?_) (by omega)
  intro _ x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Sum.elim_inr,decide_eq_true_eq,Sum.forall,
    Sum.elim_inl, val,valG,contrib,odd_mul,Bool.and_eq_true,odd_prod,mem_univ,true_implies]
  rfl

private theorem bparity_set {n : ℕ} {p : List Gate} {I : Type} [Fintype I]
    (f : I → Menu n 3 → Bool) (F : Bundle p I f) :
    Bld p (4*Fintype.card I) (fun _ : Unit => fun x => oddI (∑ i, ((f i x).toNat : ℤ))) := by
  apply build_congr (by simpa using bparity ((univ : Finset I).toList) f F)
  intro _ x
  simp [Finset.sum_toList]

private theorem odd_sum_contrib {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {n : ℕ} {p : List Gate} (get : A → Fin n) (q : ℕ)
    (F : Bundle p (A × Feature) (fun z x => feat (x (get z.1)) z.2)) :
    Bld p ((shapes l r q).card*(21*Fintype.card A+4))
      (fun _ : Unit => fun x => oddI (∑ s ∈ shapes l r q, contrib l r s (fun v => x (get v)))) := by
  classical
  let H := ↥(shapes l r q)
  let P (s : H) (x : Menu n 3) := oddI (contrib l r s.val (fun v => x (get v)))
  have B : Bld p (Fintype.card H*(21*Fintype.card A)) P :=
    build_many_one P _ _ (fun s => odd_sig get s.val F)
  have Q := build_seq B (fun g V => bparity_set P V)
  have Q' := build_select Q (fun _ : Unit => Sum.inr ())
  refine build_congr (by simpa [H,Fintype.card_coe,Nat.mul_add,Nat.mul_comm 4]
    using Q') ?_
  intro _ x
  change oddI (∑ s : H, ((P s x).toNat : ℤ)) = _
  rw [← sum_coe_sort (shapes l r q) (fun s => contrib l r s (fun v => x (get v)))]
  apply (odd_mod _ _).mp
  apply sum_modEq
  intro s _
  apply (odd_mod _ _).mpr
  unfold P
  cases oddI (contrib l r s.val (fun v => x (get v))) <;> rfl

private theorem bmux {n : ℕ} {p : List Gate} {c a b : Menu n 3 → Bool} {i j k : ℕ}
    (hc : Has p i c) (ha : Has p j a) (hb : Has p k b) :
    Bld p 4 (fun _ : Unit => fun x => if c x then a x else b x) := by
  have A := build_seq (gate_not hc) (fun q H => bbin true (H.spec ()) (keep hb q))
  have B := build_seq A (fun q _ => bbin true (keep hc q) (keep ha q))
  have C := build_seq B (fun q H => bbin false (H.spec (.inr ())) (H.spec (.inl (.inr ()))))
  apply build_congr (build_select C (fun _ : Unit => Sum.inr ()))
  intro _ x
  change ((c x && a x) || (!c x && b x)) = if c x then a x else b x
  cases c x <;> simp

private theorem bunary {n : ℕ} {p : List Gate} {f : Menu n 3 → Bool} {j : ℕ}
    (H : Has p j f) (u : Bool → Bool) :
    Bld p 1 (fun _ : Unit => fun x => u (f x)) := by
  cases h0 : u false <;> cases h1 : u true
  · refine bwiden (build_congr (bconst p (fun _ : Unit => false)) ?_) (by decide)
    intro _ x
    cases f x <;> simp [h0,h1]
  · refine bwiden (build_congr (build_wires ⟨fun _ : Unit => j,fun _ => H⟩) ?_) (by decide)
    intro _ x
    cases f x <;> simp [h0,h1]
  · apply build_congr (gate_not H)
    intro _ x
    cases f x <;> simp [h0,h1]
  · refine bwiden (build_congr (bconst p (fun _ : Unit => true)) ?_) (by decide)
    intro _ x
    cases f x <;> simp [h0,h1]

private def cnt {n : ℕ} {I : Type} (ls : List I) (f : I → Menu n 3 → Bool) (x : Menu n 3) :=
  (ls.map (fun a => (f a x).toNat)).sum

private theorem bcount {n w : ℕ} {p : List Gate} {I : Type}
    (ls : List I) (f : I → Menu n 3 → Bool) (F : Bundle p I f) :
    Bld p ((4*(w+1))*ls.length) (fun k : Fin (w+1) => fun x => decide (cnt ls f x=k.val)) := by
  induction ls with
  | nil =>
    refine build_congr (bconst p (fun k : Fin (w+1) => decide ((0:ℕ)=k.val))) ?_
    intro i x
    rfl
  | cons i ls ih =>
    let eqs (k : Fin (w+1)) (x : Menu n 3) := decide (cnt (i::ls) f x=k.val)
    have one (g : List Gate) (M : Bundle (p++g) (Fin (w+1))
        (fun k x => decide (cnt ls f x=k.val))) :
        Bld (p++g) (4*(w+1)) eqs := by
      have step (k : Fin (w+1)) : Bld (p++g) 4 (fun _ : Unit => eqs k) := by
        by_cases hk : k.val=0
        · apply build_congr (bmux (keep (F.spec i) g) (const_wire _ false) (M.spec k))
          intro _ x
          change (if f i x then false else decide (cnt ls f x=k.val)) = _
          cases E : f i x <;> simp [eqs,cnt,E,hk]
        · let j : Fin (w+1) := ⟨k.val-1,(Nat.sub_le _ _).trans_lt k.isLt⟩
          apply build_congr (bmux (keep (F.spec i) g) (M.spec j) (M.spec k))
          intro _ x
          change (if f i x then decide (cnt ls f x=j.val) else decide (cnt ls f x=k.val)) = _
          cases E : f i x with
          | false => simp [eqs,cnt,E] <;> rfl
          | true =>
            change decide (cnt ls f x=j.val) = decide (cnt (i::ls) f x=k.val)
            apply Bool.eq_iff_iff.mpr
            have hC : cnt (i::ls) f x=1+cnt ls f x := by simp [cnt,E]
            simp only [decide_eq_true_eq,hC,j]
            omega
      simpa only [Fintype.card_fin,Nat.mul_comm 4] using build_many_one eqs 4 4 step
    have G := build_seq ih one
    have G' := build_select G (fun k : Fin (w+1) => Sum.inr k)
    have G'' := build_congr G' (g := fun k x => decide (cnt (i::ls) f x=k.val))
      (fun _ _ => rfl)
    simpa only [List.length_cons,Nat.mul_succ] using G''

private theorem cnt_le {n : ℕ} {I : Type} (ls : List I) (f : I → Menu n 3 → Bool) (x : Menu n 3) :
    cnt ls f x ≤ ls.length := by
  induction ls with
  | nil => simp [cnt]
  | cons i ls ih =>
    unfold cnt at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    cases f i x <;> simp at * <;> omega

private theorem table_lookup {n w : ℕ} {p : List Gate} {b : Menu n 3 → Bool} {i : ℕ}
    (B : Has p i b) (cnt : Menu n 3 → ℕ) (hcnt : ∀ x, cnt x≤w)
    (F : Bundle p (Fin (w+1)) (fun j x => decide (cnt x=j.val))) (tab : ℕ → Bool → Bool) :
    Bld p (3*(w+1)) (fun _ : Unit => fun x => tab (cnt x) (b x)) := by
  let test (j : Fin (w+1)) (x : Menu n 3) := decide (cnt x=j.val) && tab j.val (b x)
  have each (j : Fin (w+1)) : Bld p 2 (fun _ : Unit => test j) := by
    have A := build_seq (bunary B (tab j.val)) (fun q H => bbin true (keep (F.spec j) q) (H.spec ()))
    exact build_select A (fun _ : Unit => Sum.inr ())
  have A : Bld p ((w+1)*2) test := by
    simpa only [Fintype.card_fin] using build_many_one test 2 2 each
  have G := build_seq A (fun g H => bfold false ((univ : Finset (Fin (w+1))).toList) test H)
  have G' := build_select G (fun _ : Unit => Sum.inr ())
  refine build_congr (by simpa [show (w+1)*2+(w+1)=3*(w+1) by ring] using G') ?_
  intro _ x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Sum.elim_inr,if_false,List.any_eq_true,mem_toList,mem_univ,
    true_and,test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨j,hj,h⟩ => hj.symm ▸ h,fun h => ⟨⟨cnt x,Nat.lt_succ_of_le (hcnt x)⟩,rfl,h⟩⟩

private def intSign (b : Bool) : ℤ := if b then -1 else 1

private theorem sign_xor : ∀ a b : Bool, intSign (a ^^ b)=intSign a*intSign b := by decide

private theorem prod_sign {I : Type} (S : Finset I) (f : I → Bool) :
    (∏ i∈S,intSign (f i))=intSign (oddI (∑ i∈S,((f i).toNat : ℤ))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [intSign,oddI]
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,ih,odd_add,sign_xor]
    cases f i <;> rfl

private theorem trace_prod {I : Type} [Fintype I] (f : I → Digit) :
    (∏ i,tr (f i)) = (2:ℤ)^(∑ i,(decide (f i=0)).toNat) *
      (-1)^(Fintype.card I-(∑ i,(decide (f i=0)).toNat)) := by
  classical
  let D := univ.filter (fun i => f i=0)
  have he : (∑ i,(decide (f i=0)).toNat)=D.card := by
    change (∑ i,(decide (f i=0)).toNat)=(univ.filter _).card
    have h (i : I) : (decide (f i=0)).toNat=(if f i=0 then 1 else 0 : ℕ) := by
      by_cases H : f i=0 <;> simp [H]
    simp_rw [h,Finset.sum_boole,Nat.cast_id]
  rw [he]
  have hd : Disjoint D ((univ : Finset I) \ D) :=
    disjoint_left.mpr fun e h h' => (mem_sdiff.mp h').2 h
  rw [← union_sdiff_of_subset (subset_univ D),prod_union hd]
  have hA : (∏ i∈D,tr (f i))=(2:ℤ)^D.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => by simp [tr,(mem_filter.mp hi).2])
  have hB : (∏ i∈(univ : Finset I)\D,tr (f i))=(-1:ℤ)^(Fintype.card I-D.card) := by
    rw [← card_univ,← card_sdiff_of_subset (subset_univ D),← prod_const]
    apply prod_congr rfl
    intro i hi
    have h : f i≠0 := fun he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [tr,h]
  rw [hA,hB]

private def tab {A E : Type} [Fintype A] [Fintype E] (q g k : ℕ) (b : Bool) : Bool :=
  ibit q (recip (Fintype.card A) q*((-1:ℤ)^Fintype.card E*(intSign b*((2:ℤ)^k*(-1)^(g-k)))))

private theorem base_value {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (s : ↥(sigs l r)) (h : s.val.1=∅) (q : ℕ) (L : A → Digit → Bool) :
    ibit q (recip (Fintype.card A) q*((-1:ℤ)^Fintype.card E*contrib l r s L)) =
      (@decide (∀ a, feat (L a) (.inr 0)=true) (Classical.propDecidable _) &&
        tab (A:=A) (E:=E) q (groups l r s.val.1).card (∑ g,(decide (phase l r s L g=0)).toNat)
          (oddI (∑ a,((feat (L a) (.inr 1)).toNat : ℤ)))) := by
  classical
  have H (i : A) : rep l r s i≠0 := by
    intro hi
    have h' := (zero_iff l r (rep l r s) i).mpr hi
    rw [rep_spec,h] at h'
    exact notMem_empty _ h'
  have okay (i : A) : feat (L i) (.inr 0)=true ↔ (allowedCount (L i)=1 ∨ allowedCount (L i)=2) := by
    simp [feat]
  by_cases ok : ∀ a, feat (L a) (.inr 0)=true
  · have hf (i : A) : siteWeight l r s L i=intSign (feat (L i) (.inr 1)) := by
      rcases (okay i).mp (ok i) with h₁|h₂
      · simp [siteWeight,listWeight,H i,feat,h₁,intSign]
      · simp [siteWeight,listWeight,H i,feat,h₂,intSign]
    have hOk : @decide (∀ a, feat (L a) (.inr 0)=true) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) ok
    simp only [contrib,hf,prod_sign,trace_prod,Fintype.card_coe,tab,hOk,Bool.true_and]
  · have hf : (∏ i, siteWeight l r s L i)=0 := by
      obtain ⟨a,ha⟩ := not_forall.mp ok
      apply prod_eq_zero (mem_univ a)
      have h1 : allowedCount (L a)≠1 := fun H => ha ((okay a).mpr (Or.inl H))
      have h2 : allowedCount (L a)≠2 := fun H => ha ((okay a).mpr (Or.inr H))
      simp [siteWeight,listWeight,H a,h1,h2]
    simp [contrib,hf,ok,ibit,oddI]

private def baseCost (a : ℕ) := 18*a + (4*(a+1))*a + 4*a + 3*(a+1) + a + 1

set_option maxHeartbeats 600000 in
private theorem base_circ {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {n : ℕ} {p : List Gate} (get : A → Fin n) (s : ↥(sigs l r))
    (hs : s.val.1=∅) (q : ℕ) (F : Bundle p (A × Feature) (fun z x => feat (x (get z.1)) z.2)) :
    Bld p (baseCost (Fintype.card A)) (fun _ : Unit => fun x => ibit q
      (recip (Fintype.card A) q*((-1:ℤ)^Fintype.card E*contrib l r s (fun v => x (get v))))) := by
  classical
  let a := Fintype.card A
  let G := ↥(groups l r s.val.1)
  let ph (i : G) (x : Menu n 3) := decide (phase l r s (fun v => x (get v)) i=0)
  let ls := (univ : Finset G).toList
  let w := fun x => cnt ls ph x
  let v (i : A) (x : Menu n 3) := feat (x (get i)) (.inr 1)
  let ok (i : A) (x : Menu n 3) := feat (x (get i)) (.inr 0)
  let ng (x : Menu n 3) := oddI (∑ i, ((v i x).toNat : ℤ))
  let tx := tab (A:=A) (E:=E) q (groups l r s.val.1).card
  have gSize : ls.length≤a := by
    simpa [ls,G,Fintype.card_coe,a] using group_size l r s.val.1
  have bounded : ∀ x, w x≤a := fun x => (cnt_le ls ph x).trans gSize
  have PL : Bld p (18*a+(4*(a+1))*a) (fun i : Fin (a+1) => fun x => decide (w x=i.val)) := by
    have Q := build_seq (phase_circ get s F) (fun g B =>
      bwiden (bcount (w:=a) ls ph B) (Nat.mul_le_mul_left _ gSize))
    exact build_select Q (fun k : Fin (a+1) => Sum.inr k)
  have N := build_seq PL (fun g _ => bparity_set v (reindex (bundle_keep F g) (fun i => (i,.inr 1))))
  have Y := build_seq N (fun g X => table_lookup (X.spec (.inr ())) w bounded (reindex X Sum.inl) tx)
  let test (x : Menu n 3) := tx (w x) (ng x)
  have Y' : Bld p (18*a+(4*(a+1))*a+4*a+3*(a+1)) (fun _ : Unit => test) :=
    build_select Y (fun _ : Unit => Sum.inr ())
  have good (g : List Gate) (B : Bundle (p++g) Unit (fun _ => test)) :
      Bld (p++g) (a+1) (fun _ : Unit => fun x => test x &&
        @decide (∀ i,ok i x=true) (Classical.propDecidable _)) := by
    have K := build_seq (ball ok (reindex (bundle_keep F g) (fun i => (i,.inr 0))))
      (fun k H => bbin true (keep (B.spec ()) k) (H.spec ()))
    exact build_select K (fun _ : Unit => Sum.inr ())
  have O := build_seq Y' good
  refine build_congr (by simpa only [baseCost,Nat.add_assoc] using build_select O (fun _ : Unit => Sum.inr ())) ?_
  intro _ x
  change (test x && @decide (∀ i,ok i x=true) (Classical.propDecidable _)) = _
  rw [base_value l r s hs q (fun v : A => x (get v))]
  have hW : w x = ∑ g : G, (ph g x).toNat := by simp only [w,cnt,ls,Finset.sum_map_toList]
  change (tx (w x) (ng x) && @decide (∀ i,ok i x=true) (Classical.propDecidable _)) =
    (@decide (∀ i,ok i x=true) (Classical.propDecidable _) && tx (∑ g : G, (ph g x).toNat) (ng x))
  rw [hW,Bool.and_comm]

private theorem run_circuit {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} (hlr : ∀ e,l e≠r e) (side : A → Bool)
    (hb : ∀ e : ↥(inner l r), side (src e)≠side (dst e)) {q : ℕ} (hq : 0<q)
    (hext : ∀ v, q ≤ (outsideAt l r v).card)
    (hm : ∀ f : A → Bool, 0 < (cut univ (src (l:=l) (r:=r)) dst f).card →
       q ≤ (cut univ (src (l:=l) (r:=r)) dst f).card)
    {n : ℕ} (get : A → Fin n) :
    ∃ C : Circuit, legal (n*3+2) C.gates ∧ C.output < n*3+2+C.size ∧
      C.size ≤ 128*(Fintype.card A+1)^3 ∧
      ∀ x : Menu n 3, C.eval (raw x) = ibit q (goodCount l r (fun v => x (get v))) := by
  classical
  let a := Fintype.card A
  let b : ↥(sigs l r) := ⟨(∅,∅),mem_image.mpr ⟨_,mem_univ _,base_sig hlr side hb⟩⟩
  let F (z : A × Feature) (x : Menu n 3) := feat (x (get z.1)) z.2
  let base (x : Menu n 3) := ibit q (recip a q*((-1:ℤ)^Fintype.card E*contrib l r b (fun v => x (get v))))
  let corr (x : Menu n 3) := oddI (∑ s∈shapes l r q, contrib l r s (fun v => x (get v)))
  have Q (p : List Gate) (P : Bundle p (A × Feature) F) :
      Bld p (baseCost a+(shapes l r q).card*(21*a+4)+4) (fun _ : Unit => fun x => base x ^^ corr x) := by
    have N := build_seq (base_circ get b rfl q P)
      (fun g _ => odd_sum_contrib (l:=l) (r:=r) get q (bundle_keep P g))
    have R := build_seq N (fun g H => bxor (H.spec (.inl ())) (H.spec (.inr ())))
    exact build_select R (fun _ : Unit => Sum.inr ())
  have G := build_seq (p:=[]) (features get) (fun g B => Q ([]++g) B)
  have H := build_select G (fun _ : Unit => Sum.inr ())
  obtain ⟨w,hw,hlen,_,⟨W⟩⟩ := H [] (by
    refine ⟨?_,?_⟩
    · intro g hg; exact (List.not_mem_nil hg).elim
    · intro i hi; exact (Nat.not_lt_zero i hi).elim)
  have hc := shape_bound hlr side hb hq hext hm
  have hs := Nat.mul_le_mul_right (21*a+4) hc
  have hgate : 336*a+(baseCost a+(shapes l r q).card*(21*a+4)+4) ≤ 128*(a+1)^3 := by
    unfold baseCost
    change (shapes l r q).card*(21*a+4) ≤ a^2*(21*a+4) at hs
    nlinarith only [hs,Nat.zero_le a,Nat.zero_le (a^2),Nat.zero_le (a^3)]
  exact ⟨⟨w,W.idx ()⟩,hw,(W.spec ()).1,hlen.trans hgate,fun x => (W.spec ()).2 x |>.trans
    ((count_bit hlr side hb hq hext hm b rfl (fun v => x (get v))).symm)⟩

private def localize {n : ℕ} (P : Finset (Fin n)) (v : Fin n) : Option ↥P :=
  if h : v∈P then some ⟨v,h⟩ else none

private theorem local_some {n : ℕ} (P : Finset (Fin n)) (v : Fin n) (a : ↥P) :
    localize P v=some a ↔ v=a.val := by
  by_cases h : v∈P
  · simp [localize,h,Subtype.ext_iff]
  · simp [localize,h,show v≠a.val from fun e => h (e.symm ▸ a.property)]

private theorem local_none {n : ℕ} (P : Finset (Fin n)) (v : Fin n) :
    localize P v=none ↔ v∉P := by by_cases h : v∈P <;> simp [localize,h]

private theorem local_isSome {n : ℕ} (P : Finset (Fin n)) (v : Fin n) :
    (localize P v).isSome=true ↔ v∈P := by by_cases h : v∈P <;> simp [localize,h]

private noncomputable def invisible {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter (fun e => l e∉P ∧ r e∉P)

private noncomputable def useful {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) :=
  univ \ invisible l r P

private theorem useful_iff {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (e : Fin m) :
    e∈useful l r P ↔ l e∈P ∨ r e∈P := by
  classical
  simp only [useful,invisible,mem_sdiff,mem_filter,mem_univ,true_and]
  tauto

private noncomputable def endpoint {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (f : Fin m→Fin n) (e : ↥(useful l r P)) : Option ↥P := localize P (f e.val)

private theorem endpoint_ne {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (loop : ∀ e, l e≠r e) (e : ↥(useful l r P)) :
    endpoint l r P l e≠endpoint l r P r e := by
  intro he
  rcases (useful_iff l r P _).mp e.property with h | h
  · have hL : endpoint l r P l e=some ⟨l e.val,h⟩ := (local_some _ _ _).mpr rfl
    have hR := (local_some P (r e.val) ⟨l e.val,h⟩).mp (he.symm.trans hL)
    exact loop _ hR.symm
  · have hR : endpoint l r P r e=some ⟨r e.val,h⟩ := (local_some _ _ _).mpr rfl
    exact loop _ ((local_some P (l e.val) ⟨r e.val,h⟩).mp (he.trans hR))

private noncomputable def rawExt {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (a : Fin n) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter (fun e => (l e=a ∧ r e∉P) ∨ (r e=a ∧ l e∉P))

private theorem cfilter_mem {A : Type} (S : Finset A) (P : A → Prop) (x : A) :
    x ∈ @Finset.filter A P (fun a => Classical.propDecidable (P a)) S ↔ x∈S ∧ P x :=
  @Finset.mem_filter A P (fun a => Classical.propDecidable (P a)) S x

private noncomputable def decC (p : Prop) := @decide p (Classical.propDecidable p)

private theorem decC_true (p : Prop) : decC p=true ↔ p :=
  Iff.of_eq (@decide_eq_true_eq p (Classical.propDecidable p))

private theorem mem_rawExt {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (a : Fin n) (e : Fin m) :
    e∈rawExt l r P a ↔ (l e=a ∧ r e∉P) ∨ (r e=a ∧ l e∉P) :=
  (cfilter_mem _ _ _).trans (and_iff_right (mem_univ _))

private theorem ext_read {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (a : ↥P) :
    (outsideAt (endpoint l r P l) (endpoint l r P r) a).card = (rawExt l r P a.val).card := by
  classical
  let Q := (outsideAt (endpoint l r P l) (endpoint l r P r) a)
  let f : ↥(useful l r P) ↪ Fin m := Function.Embedding.subtype _
  have memQ (e : ↥(useful l r P)) : e∈Q ↔ e.val∈rawExt l r P a.val := by
    simp [Q,outsideAt,endpoint,local_some,local_none,rawExt]
  have he : Q.map f=rawExt l r P a.val := by
    ext x
    constructor
    · intro h
      obtain ⟨e,he,H⟩ := mem_map.mp h
      exact H ▸ (memQ e).mp he
    · intro h
      have hh := (mem_rawExt l r P a.val x).mp h
      have hm : x∈useful l r P := by
        apply (useful_iff l r P x).mpr
        rcases hh with ⟨he,_⟩|⟨he,_⟩
        · exact Or.inl (he.symm ▸ a.property)
        · exact Or.inr (he.symm ▸ a.property)
      exact mem_map.mpr ⟨⟨x,hm⟩,(memQ ⟨x,hm⟩).mpr h,rfl⟩
  rw [← he,card_map]

private noncomputable def rawCut {n m : ℕ} (l r : Fin m→Fin n) (P S : Finset (Fin n)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter (fun e =>
    l e∈P ∧ r e∈P ∧ (decide (l e∈S) ≠ decide (r e∈S)))

private theorem mem_rawCut {n m : ℕ} (l r : Fin m→Fin n) (P S : Finset (Fin n)) (e : Fin m) :
    e∈rawCut l r P S ↔ l e∈P ∧ r e∈P ∧ (decC (l e∈S) ≠ decC (r e∈S)) :=
  (cfilter_mem _ _ _).trans (and_iff_right (mem_univ _))

private theorem cut_read {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (b : ↥P → Bool) : ∃ S⊆P,
      (cut univ (src (l:=endpoint l r P l) (r:=endpoint l r P r)) dst b).card = (rawCut l r P S).card := by
  classical
  let L := endpoint l r P l
  let R := endpoint l r P r
  let J := ↥(inner L R)
  let W := univ.filter (fun a : ↥P => b a=true)
  let f : ↥P ↪ Fin n := Function.Embedding.subtype _
  let S := W.map f
  have sub : S⊆P := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact i.property
  have sign (a : ↥P) : decC (a.val∈S)=b a := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := mem_map.mp ((decC_true _).mp h)
      have hi' : i=a := f.injective he
      exact hi' ▸ (mem_filter.mp hi).2
    · intro h
      apply (decC_true _).mpr
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  let g : J ↪ Fin m := ⟨fun j => j.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let T := cut univ (src (l:=L) (r:=R)) dst b
  have left (j : J) : l j.val.val = (src j).val := (local_some _ _ _).mp (src_eq j)
  have right (j : J) : r j.val.val = (dst j).val := (local_some _ _ _).mp (dst_eq j)
  have map : T.map g = rawCut l r P S := by
    ext e
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := mem_map.mp h
      change j.val.val=e at he
      subst e
      have ht := (mem_filter.mp hj).2
      rw [mem_rawCut,left j,right j,sign,sign]
      exact ⟨(src j).property,(dst j).property,ht⟩
    · intro h
      obtain ⟨hP₁,hP₂,ht⟩ := (mem_rawCut l r P S e).mp h
      let v : ↥(useful l r P) := ⟨e,(useful_iff l r P e).mpr (Or.inl hP₁)⟩
      let j : J := ⟨v,mem_filter.mpr ⟨mem_univ _,
        (local_isSome P _).mpr hP₁,(local_isSome P _).mpr hP₂⟩⟩
      refine mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      change decC (l j.val.val∈S) ≠ decC (r j.val.val∈S) at ht
      rwa [left j,right j,sign,sign] at ht
  exact ⟨S,sub,by rw [← map,card_map]⟩

private theorem affine_restrict {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (hr : ∀ e,l e≠r e) (z : Fin m→Bool) (a : ↥P) :
    affine (fun e => sgD (z e)) (site l r a.val) =
      pins (endpoint l r P l) (endpoint l r P r) (fun e => z e.val) a := by
  classical
  have h (e : Fin m) : (site l r a.val e : Digit) =
      column (localize P (l e)) (localize P (r e)) a := by
    unfold column site
    by_cases e1 : l e=a.val <;> by_cases e2 : r e=a.val
    · exact (hr e (e1.trans e2.symm)).elim
    all_goals simp only [local_some,e1,e2,if_pos,if_neg]
    all_goals rfl
  let f (e : Fin m) : Digit := (fun d : Digit => d*sgD (z e)) (site l r a.val e)
  let g (e : Fin m) : Digit := column (localize P (l e)) (localize P (r e)) a * sgD (z e)
  let S := useful l r P
  have eq (e : Fin m) : f e = g e := congrArg (fun d : Digit => d*sgD (z e)) (h e)
  have small : (∑ e∈S,f e) = ∑ e,f e := by
    apply sum_subset (subset_univ _)
    intro e _ he
    have h1 : l e≠a.val := fun h => he ((useful_iff l r P e).mpr (Or.inl (h.symm ▸ a.property)))
    have h2 : r e≠a.val := fun h => he ((useful_iff l r P e).mpr (Or.inr (h.symm ▸ a.property)))
    rw [eq e]
    simp [g,column,local_some,h1,h2]
  have lhs : affine (fun e => sgD (z e)) (site l r a.val) = ∑ e,f e := rfl
  have rhs : pins (endpoint l r P l) (endpoint l r P r) (fun e => z e.val) a = ∑ e∈S,g e :=
    sum_coe_sort S g
  exact lhs.trans (small.symm.trans ((sum_congr rfl (fun e _ => eq e)).trans rhs.symm))

private theorem split_words {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) (P : (↥S→Bool)→Prop) :
    Nat.card {z : A→Bool // P (fun i => z i.val)} =
      Nat.card {z : ↥S→Bool // P z} * 2^((univ : Finset A) \ S).card := by
  classical
  let C := (univ : Finset A)\S
  let push (a : {z : ↥S→Bool // P z} × (↥C→Bool)) (x : A) : Bool :=
    if h : x∈S then a.1.val ⟨x,h⟩ else a.2 ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have inP (a : {z : ↥S→Bool // P z} × (↥C→Bool)) : P (fun x => push a x.val) := by
    have he : (fun x : ↥S => push a x.val)=a.1.val := by funext i; simp [push,i.property]
    exact he.symm ▸ a.1.property
  let iso : {z : A→Bool // P (fun i => z i.val)} ≃ {z : ↥S→Bool // P z} × (↥C→Bool) :=
    ⟨fun z => ⟨⟨fun i => z.val i.val,z.property⟩,fun i => z.val i.val⟩,
      fun a => ⟨push a,inP a⟩,
      by intro z; apply Subtype.ext; funext x; by_cases h : x∈S <;> simp [push,h],
      by
        intro a
        apply Prod.ext
        · apply Subtype.ext
          funext i
          exact dif_pos i.property
        · funext i
          exact dif_neg (mem_sdiff.mp i.property).2⟩
  rw [Nat.card_congr iso,Nat.card_prod,Nat.card_eq_fintype_card (α:=↥C→Bool),
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

private theorem signs_count {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (l r : E → Option A) (L : A → Digit → Bool) :
    goodCount l r L = (Nat.card {z : E→Bool // ∀ a, L a (pins l r z a)=true} : ℤ) := by
  classical
  let Aok (z : E → Bool) := ∀ a, L a (pins l r z a)=true
  have prod (z : E → Bool) : (∏ a, ((L a (pins l r z a)).toNat : ℤ)) = if Aok z then 1 else 0 := by
    by_cases H : Aok z
    · rw [if_pos H]
      change ∀ a, L a (pins l r z a)=true at H
      simp only [H,Bool.toNat_true,Nat.cast_one,prod_const_one]
    · rw [if_neg H]
      unfold Aok at H
      push_neg at H
      obtain ⟨a,ha⟩ := H
      refine prod_eq_zero (mem_univ a) ?_
      simp [Bool.eq_false_iff.mpr ha]
  rw [goodCount]
  simp_rw [prod,Finset.sum_boole]
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast (Fintype.card_of_subtype (univ.filter Aok) (fun x => by simp [Aok])).symm

private theorem color_count {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (h : ∀ e,l e≠r e) (L : Menu n 3) (q : ℕ) :
    ibit q (goodCount (endpoint l r P l) (endpoint l r P r) (fun a => L a.val)) =
      ((Nat.card {c : Point m → Digit // c 0=0 ∧ Proper c ∧
        ∀ v ∈ P, L v (c (site l r v))=true}) / 2^(invisible l r P).card).testBit q := by
  classical
  let S := useful l r P
  let Good (z : ↥S→Bool) := ∀ i : ↥P, L i.val (pins (endpoint l r P l) (endpoint l r P r) z i)=true
  let T := {z : Fin m→Bool // Good (fun i => z i.val)}
  let C := {c : Point m → Digit // c 0=0 ∧ Proper c ∧ ∀ v ∈ P, L v (c (site l r v))=true}
  let f (z : T) : C := ⟨affine (fun e => sgD (z.val e)),affine_zero _,affine_proper _,fun v hv => by
    rw [affine_restrict l r P h z.val ⟨v,hv⟩]
    exact z.property ⟨v,hv⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro z y he
      apply Subtype.ext
      funext e
      have H := congrFun (congrArg Subtype.val he) (unit e)
      change affine (fun f => sgD (z.val f)) (unit e) = affine (fun f => sgD (y.val f)) (unit e) at H
      rw [unit_affine,unit_affine] at H
      exact sgD_inj H
    · intro c
      obtain ⟨z,hz⟩ := affine_classify c.val c.property.2.1 c.property.1
      have hg : Good (fun i => z i.val) := by
        intro a
        rw [← affine_restrict l r P h z a,← hz]
        exact c.property.2.2 _ a.property
      exact ⟨⟨z,hg⟩,Subtype.ext hz.symm⟩
  have N : Nat.card C = Nat.card {z : ↥S→Bool // Good z}*2^(invisible l r P).card := by
    rw [← Nat.card_congr (Equiv.ofBijective f bij),split_words S Good]
    have h : (univ : Finset (Fin m))\S=invisible l r P := by ext i; simp [S,useful]
    rw [h]
  change _ = (Nat.card C / 2^(invisible l r P).card).testBit q
  rw [N,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  have hc : goodCount (endpoint l r P l) (endpoint l r P r) (fun a => L a.val) =
      (Nat.card {z : ↥S→Bool // Good z} : ℤ) := signs_count _ _ _
  rw [hc]
  exact ibit_nat _ _

end PEqualNP.Outside.L_lib_1798_aux

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_1798 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (l r : Fin m → Fin n) (P : Finset (Fin n)) (side : Fin n → Bool) (q : Nat),
  0 < q → (∀ e, l e ≠ r e) →
  (∀ e, l e ∈ P → r e ∈ P → side (l e) ≠ side (r e)) →
  (∀ v ∈ P, q ≤ (Finset.univ.filter (fun e =>
    (l e = v ∧ r e ∉ P) ∨ (r e = v ∧ l e ∉ P))).card) →
  (∀ S ⊆ P,
    let cut := (Finset.univ.filter (fun e =>
      l e ∈ P ∧ r e ∈ P ∧ (decide (l e ∈ S) ≠ decide (r e ∈ S)))).card
    0 < cut → q ≤ cut) →
  let u := (Finset.univ.filter (fun e => l e ∉ P ∧ r e ∉ P)).card
  let V := Fin m → Fin 3
  let site := fun (v : Fin n) e => if l e = v then (1 : Fin 3) else if r e = v then 2 else 0
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*n+2) C ∧
    C.output < 3*n+2+C.size ∧ C.size ≤ 128*(P.card+1)^3 ∧
    ∀ L : Fin n → Fin 3 → Bool,
      let num := Nat.card {c : V → Fin 3 // c 0 = 0 ∧
        (∀ x j, c x ≠ c (Function.update x j (x j+1))) ∧
        ∀ v ∈ P, L v (c (site v)) = true}
      let bits := (List.ofFn (fun v => List.ofFn (L v))).flatten ++ [false, true]
      C.eval bits = (num / 2^u).testBit q := by
  intro n m l r P side q hq hloop hB hOut hmin u V site
  classical
  let LL := L_lib_1798_aux.endpoint l r P l
  let RR := L_lib_1798_aux.endpoint l r P r
  let col (i : ↥P) := side i.val
  have hs (e : ↥(L_lib_1798_aux.inner LL RR)) :
      col (L_lib_1798_aux.src e) ≠ col (L_lib_1798_aux.dst e) := by
    have hl := (L_lib_1798_aux.local_some P _ _).mp (L_lib_1798_aux.src_eq e)
    have hr := (L_lib_1798_aux.local_some P _ _).mp (L_lib_1798_aux.dst_eq e)
    change side (L_lib_1798_aux.src e).val ≠ side (L_lib_1798_aux.dst e).val
    rw [← hl,← hr]
    exact hB _ (hl.symm ▸ (L_lib_1798_aux.src e).property)
      (hr.symm ▸ (L_lib_1798_aux.dst e).property)
  have hx (v : ↥P) : q ≤ (L_lib_1798_aux.outsideAt LL RR v).card := by
    rw [L_lib_1798_aux.ext_read l r P v]
    exact hOut _ v.property
  have hm (f : ↥P → Bool) :
      0 < (L_lib_1798_aux.cut Finset.univ (L_lib_1798_aux.src (l:=LL) (r:=RR)) L_lib_1798_aux.dst f).card →
      q ≤ (L_lib_1798_aux.cut Finset.univ (L_lib_1798_aux.src (l:=LL) (r:=RR)) L_lib_1798_aux.dst f).card := by
    obtain ⟨S,hS,hEq⟩ := L_lib_1798_aux.cut_read l r P f
    rw [hEq]
    exact hmin S hS
  obtain ⟨C,⟨hC,hR⟩,ho,hl,h⟩ := L_lib_1798_aux.run_circuit (L_lib_1798_aux.endpoint_ne l r P hloop)
    col hs hq hx hm (fun a : ↥P => a.val)
  refine ⟨C,hC,fun j hj i hi => by simpa only [Nat.mul_comm n 3] using hR j hj i hi,
    by simpa only [Nat.mul_comm n 3] using ho,by simpa only [Fintype.card_coe] using hl,?_⟩
  intro L
  have h0 := (h L).trans (L_lib_1798_aux.color_count l r P hloop L q)
  let de : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a=b)
  have same (c : L_lib_1798_aux.Point m → L_lib_1798_aux.Digit) :
      (c 0 = 0 ∧ L_lib_1798_aux.Proper c ∧ ∀ v∈P, L v (c (L_lib_1798_aux.site l r v))=true) ↔
      (c 0 = 0 ∧ (∀ x : V, ∀ j, c x ≠ c (@Function.update _ (fun _ => Fin 3) de x j (x j+1))) ∧
        ∀ v∈P, L v (c (site v))=true) := by
    rw [L_lib_1798_aux.proper_as_fin c de]
    rfl
  have hcard := Nat.card_congr (Equiv.subtypeEquivRight same)
  rw [hcard] at h0
  exact h0
