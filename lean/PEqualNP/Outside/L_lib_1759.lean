import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1759_aux

open Finset Function

section Cube

variable {m : Nat}
abbrev V (m : Nat) := Fin m → Fin 3
def u (e : Fin m) : V m := Pi.single e 1
def inc (x : V m) (j : Fin m) : V m := Function.update x j (x j+1)
def proper (c : V m → Fin 3) := ∀ x j, c x≠c (inc x j)

theorem three (a b c d : Fin 3) :
    a≠b → b≠c → c≠a → d≠b → d≠c → d=a := by revert a b c d; decide

theorem signed (a : Fin 3) (h : a≠0) : a=1 ∨ a=2 := by
  revert a
  decide

theorem twice_inc (x : V m) (j : Fin m) : inc (inc (inc x j) j) j=x := by
  funext i
  by_cases h : i=j
  · subst i
    have he (a : Fin 3) : a+1+1+1=a := by revert a; decide
    simpa only [inc,update_self] using he (x j)
  · simp [inc,update_of_ne h]

theorem inc_comm (x : V m) (i j : Fin m) (h : i≠j) :
    inc (inc x i) j = inc (inc x j) i := by
  simp only [inc,update_of_ne h,update_of_ne h.symm]
  exact update_comm h (x i+1) (x j+1) x

theorem complete_line {c : V m → Fin 3} (p : proper c) (x : V m) (j : Fin m) :
    c (inc (inc x j) j) ≠ c x := by
  have h := p (inc (inc x j) j) j
  rwa [twice_inc] at h

theorem sum_line {c : V m → Fin 3} (p : proper c) (x : V m) (j : Fin m) :
    c x+c (inc x j)+c (inc (inc x j) j)=0 := by
  have he : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → a+b+d=0 := by decide
  exact he _ _ _ (p x j) (p (inc x j) j) (complete_line p x j)

theorem six_colors (a b c d e f : Fin 3)
    (ab : a≠b) (ac : a≠c) (bd : b≠d) (cd : c≠d) (ae : a≠e) (be : b≠e)
    (cf : c≠f) (df : d≠f) (ef : e≠f) :
    d-c=b-a := by
  by_cases bc : b=c
  · subst c
    have da : d≠a := by
      intro h
      subst d
      exact ef (three e a b f (Ne.symm ae) ab be (Ne.symm df) (Ne.symm cf)).symm
    have h : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → d-b=b-a := by decide
    exact h _ _ _ ab bd da
  · have eq := three a b c d ab bc (Ne.symm ac) (Ne.symm bd) (Ne.symm cd)
    subst d
    have h : ∀ a b c : Fin 3, a≠b → b≠c → a≠c → a-c=b-a := by decide
    exact h _ _ _ ab bc ac

theorem grid_affine (f : Fin 3 → Fin 3 → Fin 3)
    (h : ∀ a b, f a b≠f (a+1) b)
    (v : ∀ a b, f a b≠f a (b+1)) :
    f 1 1 - f 0 1 = f 1 0 - f 0 0 :=
  six_colors _ _ _ _ _ _ (h 0 0) (v 0 0) (v 1 0) (h 0 1)
    (h 2 0).symm (h 1 0) (h 2 1).symm (h 1 1) (v 2 0)

theorem it (x : V m) (i : Fin m) (a : Fin 3) :
    inc (update x i a) i=update x i (a+1) := by
  simp [inc,update_idem]

theorem cross (x : V m) (i j : Fin m) (h : i≠j) (a : Fin 3) :
    inc (update x i a) j=update (inc x j) i a := by
  unfold inc
  rw [update_of_ne h.symm, update_comm h]

def slope (c : V m → Fin 3) (i : Fin m) (x : V m) := c (inc x i)-c x

theorem slope_const {c : V m → Fin 3} (p : proper c) (x : V m) (i j : Fin m) :
    slope c i (inc x j)=slope c i x := by
  by_cases ij : i=j
  · subst j
    have h₁ := p x i
    have h₂ := p (inc x i) i
    have h₃ := complete_line p x i
    have k : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → d-b=b-a := by decide
    exact k _ _ _ h₁ h₂ h₃
  · let f (a b : Fin 3) := c (update (update x i (x i+a)) j (x j+b))
    have e₁ (a b : Fin 3) :
        inc (update (update x i (x i+a)) j (x j+b)) i =
          update (update x i (x i+(a+1))) j (x j+b) := by
      rw [cross _ j i (Ne.symm ij),it,add_assoc]
    have e₂ (a b : Fin 3) :
        inc (update (update x i (x i+a)) j (x j+b)) j =
          update (update x i (x i+a)) j (x j+(b+1)) := by
      rw [it,add_assoc]
    have h₁ : ∀ a b, f a b≠f (a+1) b := fun a b => by
      simpa only [f,e₁] using p (update (update x i (x i+a)) j (x j+b)) i
    have h₂ : ∀ a b, f a b≠f a (b+1) := fun a b => by
      simpa only [f,e₂] using p (update (update x i (x i+a)) j (x j+b)) j
    have h := grid_affine f h₁ h₂
    have same : update (update x j (x j+1)) i (x i) = update x j (x j+1) := by
      have he := update_eq_self i (update x j (x j+1))
      rwa [update_of_ne ij] at he
    simpa [f,slope,inc,update_of_ne ij,update_self,update_idem,update_comm ij,same] using h

theorem coordinate_walk {x y : V m} (f : V m → Prop) (h : f x)
    (step : ∀ x j, f x → f (inc x j)) : f y := by
  classical
  have replace (q : V m) (hq : f q) (j : Fin m) (v : Fin 3) : f (update q j v) := by
    have e : ∀ a b : Fin 3, b=a ∨ b=a+1 ∨ b=a+1+1 := by decide
    rcases e (q j) v with rfl|rfl|rfl
    · simpa using hq
    · exact step _ _ hq
    · simpa [it,inc] using step _ j (step _ j hq)
  have k (S : Finset (Fin m)) : f (fun i => if i∈S then y i else x i) := by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert j S hn ih =>
      convert replace _ ih j (y j) using 1
      funext i
      by_cases he : i=j <;> simp [he,update_of_ne]
  simpa using k univ

def form (a : Fin m → Fin 3) (x : V m) := ∑ j : Fin m, a j*x j

theorem dot_inc (a : Fin m → Fin 3) (x : V m) (i : Fin m) :
    form a (inc x i)=form a x+a i := by
  classical
  unfold form
  have e (j : Fin m) : a j*inc x i j = a j*x j+(if j=i then a j else 0) := by
    by_cases he : j=i
    · subst j
      simp [inc,mul_add]
    · simp [inc,update_of_ne he,he]
  simp_rw [e,sum_add_distrib]
  simp

theorem affine {c : V m → Fin 3} (zero : c 0=0) (p : proper c) :
    ∀ x, c x = form (fun i => c (u i)) x := by
  have equal (i : Fin m) (x : V m) : slope c i x=c (u i) := by
    apply coordinate_walk (x := (0 : V m)) (y := x) (f := fun x => slope c i x=c (u i))
    · have eq : inc (0 : V m) i=u i := by
        funext j
        by_cases h : j=i <;> simp [inc,u,Pi.single_apply,h,update_of_ne]
      simp [slope,zero,eq]
    · intro x j h
      rw [slope_const p x i j,h]
  intro x
  apply coordinate_walk (x := (0 : V m)) (y := x) (f := fun x => c x = form (fun i => c (u i)) x)
  · simp [form,zero]
  · intro y i h
    rw [dot_inc,← h]
    exact sub_eq_iff_eq_add'.mp (equal i y)

def sg (b : Bool) : Fin 3 := if b then 1 else 2
def expression (a : Fin m → Bool) : V m → Fin 3 := form (fun i => sg (a i))

theorem sg_ne (b : Bool) : sg b≠0 := by cases b <;> decide
theorem sg_one (b : Bool) : sg b=1 ↔ b=true := by cases b <;> decide
theorem form_unit (a : Fin m → Fin 3) (i : Fin m) : form a (u i) = a i := by
  classical unfold form u; simp [Pi.single_apply,mul_ite]

theorem expr_proper (a : Fin m → Bool) : proper (expression a) := by
  intro x j h
  have he := dot_inc (fun i => sg (a i)) x j
  change form _ x = form _ (inc x j) at h
  rw [he] at h
  exact sg_ne _ (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem c_eq (c : V m → Fin 3) (zero : c 0=0) (p : proper c) :
    expression (fun e => decide (c (u e)=1)) = c := by
  funext x
  rw [affine zero p x]
  unfold expression
  congr 1
  funext e
  have e₀ : c (u e)≠0 := by
    have h := p 0 e
    have eq : inc (0 : V m) e=u e := by
      funext j
      by_cases h : j=e <;> simp [inc,u,Pi.single_apply,h,update_of_ne]
    exact (zero ▸ eq ▸ h).symm
  rcases signed _ e₀ with h|h <;> simp [sg,h]

end Cube

section Small

def portCount (b : Bool) := if b then 4 else 3
abbrev localNode (b : Bool) := Fin 4 ⊕ Fin (portCount b)
abbrev N (b : Bool) := localNode b

def patch (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (v w : N b) : Prop :=
  match v,w with
  | .inl i,.inl j => i=j ∧ a i=false
  | .inl i,.inr j | .inr j,.inl i =>
    a i=true ∧
    if b then
      j.val=i.val ∧ L 2=true
    else
      (j.val=i.val % 2) ∨ (2 ≤ i.val ∧ j.val=2 ∧ L 0=true)
  | .inr i,.inr j =>
    let s := min i.val j.val
    let t := max i.val j.val
    if b then
      (s=0 ∧ t=1 ∧ L 0=true) ∨ (s=0 ∧ t=3) ∨ (s=1 ∧ t=3) ∨ (s=2 ∧ t=3)
    else
      (s=0 ∧ t=2 ∧ L 1=true) ∨ (s=1 ∧ t=2 ∧ L 1=true)

instance (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (x y : N b) :
    Decidable (patch b a L x y) := by unfold patch; split <;> infer_instance

def supportSize (a : Fin 4 → Bool) := (univ.filter (fun i => a i=true)).card
def listed (t : Nat) (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) :=
  supportSize a ≤ t ∧ supportSize a % 2 = (if b then 0 else 1) ∧ L (Fin.ofNat 3 (supportSize a))=true

def admissible (t : Nat) (a : Fin 4 → Bool) : Prop := ∀ i, a i=true → i.val<t

def pmG (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (f : N b → N b) : Prop :=
  ∀ i, f (f i)=i ∧ patch b a L i (f i)

instance (t : Nat) (a : Fin 4 → Bool) : Decidable (admissible t a) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, a i=true → i.val<t))

instance (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (f : N b → N b) :
    Decidable (pmG b a L f) := inferInstanceAs (Decidable (∀ i, f (f i)=i ∧ patch b a L i (f i)))

instance (t : Nat) (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) :
    Decidable (listed t b a L) := by unfold listed; infer_instance

def edgeChoices (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (x : N b) : Finset (N b) :=
  univ.filter (fun y => patch b a L x y)

def pmSet (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) : Finset (N b → N b) :=
  (Fintype.piFinset (edgeChoices b a L)).filter (fun f => ∀ x, f (f x)=x)

theorem pm_mem (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (f : N b → N b) :
    f∈pmSet b a L ↔ pmG b a L f := by
  simp only [pmSet,mem_filter,Fintype.mem_piFinset,edgeChoices,mem_univ,true_and,pmG]
  exact ⟨fun ⟨h,n⟩ i => ⟨n i,h i⟩,fun h => ⟨fun i => (h i).2,fun i => (h i).1⟩⟩

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4000 in
theorem all_even : ∀ (a : Fin 4 → Bool) (L : Fin 3 → Bool), admissible 3 a →
    (pmSet true a L).card = if listed 3 true a L then 1 else 0 := by decide +kernel

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4000 in
theorem all_odd : ∀ (a : Fin 4 → Bool) (L : Fin 3 → Bool),
    (pmSet false a L).card = if listed 4 false a L then 1 else 0 := by decide +kernel

def choiceTag (b : Bool) (i : Fin 4) (j : Fin (portCount b)) : Fin 5 :=
  if b then if j.val=i.val then 2 else 4
  else if j.val=i.val % 2 then 3 else if 2 ≤ i.val ∧ j.val=2 then 0 else 4

def innerTag (b : Bool) (i j : Fin (portCount b)) : Fin 5 :=
  let s := min i.val j.val
  let t := max i.val j.val
  if b then if s=0 ∧ t=1 then 0 else if t=3 ∧ s<3 then 3 else 4
  else if s<2 ∧ t=2 then 1 else 4

def lookup (L : Fin 3 → Bool) (a : Fin 5) : Bool :=
  if h : a.val<3 then L ⟨a.val,h⟩ else decide (a.val=3)

theorem choice_reads (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (i : Fin 4) (j : Fin (portCount b)) :
    patch b a L (.inl i) (.inr j) ↔ a i=true ∧ lookup L (choiceTag b i j)=true := by
  revert i j
  cases b <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [patch,choiceTag,lookup]

theorem inner_reads (b : Bool) (a : Fin 4 → Bool) (L : Fin 3 → Bool) (i j : Fin (portCount b)) :
    patch b a L (.inr i) (.inr j) ↔ lookup L (innerTag b i j)=true := by
  revert i j
  cases b <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [patch,innerTag,lookup]

theorem inner_readSymm (b : Bool) (i j : Fin (portCount b)) :
    innerTag b i j = innerTag b j i := by simp [innerTag,min_comm,max_comm]

theorem inner_diag (b : Bool) (i : Fin (portCount b)) :
    innerTag b i i=4 := by revert i; cases b <;> decide

theorem port_fan (b : Bool) (i : Fin 4) :
    (univ.filter (fun j => choiceTag b i j≠4)).card ≤ 2 := by revert i; cases b <;> decide

theorem inner_count (b : Bool) :
    ((univ : Finset (Fin (portCount b) × Fin (portCount b))).filter
      (fun x => x.1<x.2 ∧ innerTag b x.1 x.2≠4)).card ≤ 4 := by cases b <;> decide

end Small

section Graph

variable {n m : Nat}
abbrev Vtx (n : Nat) := Fin n
abbrev Edge (m : Nat) := Fin m

abbrev Incident (l r : Edge m → Vtx n) (v : Vtx n) := {e : Edge m // l e=v ∨ r e=v}

structure Shape (n m : Nat) where
  l : Edge m → Vtx n
  r : Edge m → Vtx n
  p : Vtx n → Fin 2
  noLoop : ∀ e, l e≠r e
  rank : ∀ v, Incident l r v ↪ Fin 4
  rank_lt : ∀ v e, (rank v e).val < (p v).val+3
  deg_lt : ∀ v, Fintype.card (Incident l r v) ≤ (p v).val+3

noncomputable def shape (l r : Edge m → Vtx n) (p : Vtx n → Fin 2)
    (ne : ∀ e, l e≠r e) (d : ∀ v, Fintype.card (Incident l r v) ≤ (p v).val+3) :
    Shape n m where
  l := l
  r := r
  p := p
  noLoop := ne
  rank v := (Fintype.equivFin (Incident l r v)).toEmbedding.trans
    ⟨Fin.castLE (by have := (p v).isLt; have := d v; omega),Fin.castLE_injective _⟩
  rank_lt v e := ((Fintype.equivFin (Incident l r v)) e).isLt.trans_le (d v)
  deg_lt := d

variable (P : Shape n m)

def even (v : Vtx n) := decide ((P.p v).val=0)
abbrev Loc (v : Vtx n) := Fin (portCount (even P v))
abbrev G := Edge m ⊕ (Σ v, Loc P v)

def owner : G P → Option (Vtx n)
  | .inl _ => none
  | .inr ⟨v,_⟩ => some v

def pick (a : Edge m → Bool) (e : Edge m) := if a e then P.l e else P.r e

theorem incident_pick (a : Edge m → Bool) (e : Edge m) :
    P.l e=pick P a e ∨ P.r e=pick P a e := by
  unfold pick
  split <;> simp

def degree (v : Vtx n) := Fintype.card (Incident P.l P.r v)
def positives (a : Edge m → Bool) (v : Vtx n) := univ.filter (fun e => pick P a e=v)

theorem mem_pos {a : Edge m → Bool} {v : Vtx n} {e : Edge m} :
    e∈positives P a v ↔ pick P a e=v := by simp [positives]

def colorOf (v : Vtx n) (k : Nat) : Fin 3 :=
  2*(Fin.ofNat 3 k)-(Fin.ofNat 3 (degree P v))

theorem of_card (k : Nat) : k • (1 : Fin 3) = Fin.ofNat 3 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul,ih]
    apply Fin.ext
    change (k%3+1)%3=(k+1)%3
    omega

def site (v : Vtx n) (e : Edge m) : Fin 3 := if P.l e=v then 1 else if P.r e=v then 2 else 0

theorem csite (a : Edge m → Bool) (v : Vtx n) :
    expression a (site P v)=colorOf P v (positives P a v).card := by
  have h (e : Edge m) : sg (a e)*site P v e =
      2*(if pick P a e=v then 1 else 0)-(if P.l e=v ∨ P.r e=v then 1 else 0) := by
    have ne := P.noLoop e
    cases t : a e <;> by_cases hl : P.l e=v <;> by_cases hr : P.r e=v
    all_goals first | exact False.elim (ne (hl.trans hr.symm)) | simp [sg,site,pick,t,hl,hr] <;> decide
  have hs (q : Edge m → Prop) [DecidablePred q] :
      (∑ e : Edge m, if q e then (1 : Fin 3) else 0) =
        Fin.ofNat 3 (((univ : Finset (Edge m)).filter q).card) := by
    rw [← Finset.sum_filter]
    simp [of_card]
  unfold expression form colorOf
  simp_rw [h,sum_sub_distrib,← mul_sum,hs]
  rw [degree, Fintype.card_subtype]
  rfl

def permute (L : Vtx n → Fin 3 → Bool) (v : Vtx n) (k : Fin 3) := L v (colorOf P v k.val)

theorem permute_nat (L : Vtx n → Fin 3 → Bool) (v : Vtx n) (k : Nat) :
    permute P L v (Fin.ofNat 3 k)=L v (colorOf P v k) := by
  have h : Fin.ofNat 3 (k%3) = Fin.ofNat 3 k := by
    apply Fin.ext
    change (k%3)%3=k%3
    exact Nat.mod_mod _ _
  exact congrArg (fun x : Fin 3 => L v (2*x-Fin.ofNat 3 (degree P v))) h

def atSite (v : Vtx n) (j : Loc P v) : G P := .inr ⟨v,j⟩
abbrev Token (e : Edge m) : G P := .inl e

def absent (n : Nat) : Fin (3*n+2) := ⟨3*n+1,by omega⟩
def present (n : Nat) : Fin (3*n+2) := ⟨3*n,by omega⟩

def point (v : Vtx n) (a : Fin 3) : Fin (3*n+2) :=
  ⟨3*v.val+a.val, by have := v.isLt; have := a.isLt; omega⟩

def translate (v : Vtx n) (k : Fin 5) : Fin (3*n+2) :=
  if k.val<3 then point v (colorOf P v k.val)
  else if k.val=3 then present n else absent n

theorem translate_bad (v : Vtx n) (k : Fin 5) : translate P v k=absent n ↔ k=4 := by
  have hk := k.isLt
  have hv := v.isLt
  have hc := (colorOf P v k.val).isLt
  constructor
  · intro h
    apply Fin.ext
    change k.val=4
    have ha := congrArg Fin.val h
    unfold translate at ha
    split at ha
    · change 3*v.val+(colorOf P v k.val).val=3*n+1 at ha
      omega
    · split at ha
      · change 3*n=3*n+1 at ha
        omega
      · omega
  · rintro rfl
    rfl

def crossLabel (e : Edge m) (v : Vtx n) (i : Loc P v) : Fin (3*n+2) :=
  if h : P.l e=v ∨ P.r e=v then
    translate P v (choiceTag (even P v) (P.rank v ⟨e,h⟩) i)
  else absent n

def graphLab : G P → G P → Fin (3*n+2)
  | .inl _,.inl _ => absent n
  | .inl e,.inr ⟨v,i⟩ | .inr ⟨v,i⟩,.inl e => crossLabel P e v i
  | .inr ⟨v,i⟩,.inr ⟨w,j⟩ =>
    if h : v=w then translate P v (innerTag (even P v) i (h ▸ j)) else absent n

theorem graph_symm (x y : G P) : graphLab P x y=graphLab P y x := by
  cases x with
  | inl e => cases y <;> rfl
  | inr x =>
    cases y with
    | inl e => rfl
    | inr y =>
      obtain ⟨v,i⟩ := x
      obtain ⟨w,j⟩ := y
      by_cases h : v=w
      · subst w
        simp [graphLab,inner_readSymm]
      · simp [graphLab,h,Ne.symm h]

theorem graph_diag (x : G P) : graphLab P x x=absent n := by
  cases x with
  | inl e => rfl
  | inr x => obtain ⟨v,i⟩ := x; simp [graphLab,inner_diag,translate_bad]

theorem size_bound : Fintype.card (G P) ≤ m+5*n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h (v : Vtx n) : portCount (even P v)≤5 := by cases even P v <;> decide
  exact Nat.add_le_add_left ((sum_le_sum (fun v _ => h v)).trans (by simp [Nat.mul_comm])) m

def ordered {s : Nat} (x y : Fin s) := (min x y,max x y)

theorem ordered_symm {s : Nat} (x y : Fin s) : ordered x y=ordered y x := by
  simp [ordered,min_comm,max_comm]

theorem ordered_eq {s : Nat} {x y : Fin s} (h : x≤y) : ordered x y=(x,y) := by
  simp [ordered,h]

def portPairs {s : Nat} (E : G P ≃ Fin s) (v : Vtx n) (e : Incident P.l P.r v) :
    Finset (Fin s × Fin s) :=
  (univ.filter (fun j => choiceTag (even P v) (P.rank v e) j≠4)).image
    (fun j => ordered (E (Token P e.val)) (E (atSite P v j)))

theorem portPairs_card {s : Nat} (E : G P ≃ Fin s) (v : Vtx n) (e : Incident P.l P.r v) :
    (portPairs P E v e).card≤2 :=
  card_image_le.trans (port_fan _ _)

def insidePairs {s : Nat} (E : G P ≃ Fin s) (v : Vtx n) : Finset (Fin s × Fin s) :=
  (univ.filter (fun x : Loc P v × Loc P v => x.1<x.2 ∧ innerTag (even P v) x.1 x.2≠4)).image
    (fun x => ordered (E (atSite P v x.1)) (E (atSite P v x.2)))

theorem insidePairs_card {s : Nat} (E : G P ≃ Fin s) (v : Vtx n) :
    (insidePairs P E v).card≤4 :=
  card_image_le.trans (inner_count _)

def edgePairs {s : Nat} (E : G P ≃ Fin s) (e : Edge m) : Finset (Fin s × Fin s) :=
  portPairs P E (P.l e) ⟨e,Or.inl rfl⟩ ∪ portPairs P E (P.r e) ⟨e,Or.inr rfl⟩

theorem all_pairs {s : Nat} (E : G P ≃ Fin s) (x y : G P)
    (h : graphLab P x y≠absent n) :
    ordered (E x) (E y)∈ (univ.biUnion (edgePairs P E)) ∪ (univ.biUnion (insidePairs P E)) := by
  have crossmem (e : Edge m) (v : Vtx n) (j : Loc P v) (h : crossLabel P e v j≠absent n) :
      ordered (E (Token P e)) (E (atSite P v j))∈ univ.biUnion (edgePairs P E) := by
    have hi : P.l e=v ∨ P.r e=v := by
      by_contra hn
      exact h (by simp [crossLabel,hn])
    have tag : choiceTag (even P v) (P.rank v ⟨e,hi⟩) j≠4 := by
      simpa [crossLabel,hi,translate_bad] using h
    apply mem_biUnion.mpr
    refine ⟨e,mem_univ _,?_⟩
    rcases hi with he|he
    · subst v
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,tag⟩))
    · subst v
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,tag⟩))
  cases x with
  | inl e =>
    cases y with
    | inl j => exact (h rfl).elim
    | inr y =>
      obtain ⟨v,j⟩ := y
      exact mem_union_left _ (crossmem e v j h)
  | inr x =>
    obtain ⟨v,i⟩ := x
    cases y with
    | inl e =>
      rw [ordered_symm]
      exact mem_union_left _ (crossmem e v i h)
    | inr y =>
      obtain ⟨w,j⟩ := y
      have hv : v=w := by by_contra hn; exact h (by simp [graphLab,hn])
      subst w
      have he : innerTag (even P v) i j≠4 := by simpa [graphLab,translate_bad] using h
      have hij : i≠j := by rintro rfl; exact he (inner_diag ..)
      apply mem_union_right
      refine mem_biUnion.mpr ⟨v,mem_univ _,?_⟩
      rcases lt_or_gt_of_ne hij with hj|hj
      · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ (i,j),hj,he⟩)
      · rw [ordered_symm]
        have hei : innerTag (even P v) j i≠4 := by rwa [← inner_readSymm]
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ (j,i),hj,hei⟩)

theorem edge_bound {s : Nat} (E : G P ≃ Fin s) :
    (univ.filter (fun z : Fin s × Fin s => z.1.val<z.2.val ∧
      (graphLab P (E.symm z.1) (E.symm z.2)).val≠3*n+1)).card≤4*m+4*n := by
  have eq : (absent n).val=3*n+1 := rfl
  have h : (univ.filter (fun z : Fin s × Fin s => z.1.val<z.2.val ∧
      (graphLab P (E.symm z.1) (E.symm z.2)).val≠3*n+1)) ⊆
      univ.biUnion (edgePairs P E) ∪ univ.biUnion (insidePairs P E) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨_,hle,he⟩ := mem_filter.mp hz
    have hb : graphLab P (E.symm x) (E.symm y)≠absent n := fun e => he (e ▸ eq)
    simpa [ordered_eq (Fin.le_iff_val_le_val.mpr hle.le)] using all_pairs P E _ _ hb
  apply (card_le_card h).trans
  have cE : (univ.biUnion (edgePairs P E)).card≤4*m := by
    apply card_biUnion_le.trans
    have e (i : Edge m) : (edgePairs P E i).card≤4 :=
      (card_union_le _ _).trans (Nat.add_le_add (portPairs_card ..) (portPairs_card ..))
    exact (sum_le_sum (fun e' _ => e e')).trans (by simp [Nat.mul_comm])
  have cI : (univ.biUnion (insidePairs P E)).card≤4*n := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun v _ => insidePairs_card P E v)).trans (by simp [Nat.mul_comm])
  exact (card_union_le ..).trans (Nat.add_le_add cE cI)

def flag (a : Edge m → Bool) (v : Vtx n) (j : Fin 4) : Bool :=
  decide (∃ e : Incident P.l P.r v, pick P a e.val=v ∧ P.rank v e=j)

theorem hasFlag {a : Edge m → Bool} {v : Vtx n} {j : Fin 4} :
    flag P a v j=true ↔ ∃ e : Incident P.l P.r v, pick P a e.val=v ∧ P.rank v e=j := by
  simp [flag]

theorem flag_contains (a : Edge m → Bool) (v : Vtx n) :
    supportSize (flag P a v)=(positives P a v).card := by
  let F := positives P a v
  let ike (e : {e // e∈F}) : Fin 4 :=
    P.rank v ⟨e.val, (mem_pos P |>.mp e.property) ▸ incident_pick P a e.val⟩
  have hi : Injective ike := by
    intro x y h
    exact Subtype.ext (congrArg (fun e : Incident P.l P.r v => e.val) ((P.rank v).injective h))
  have he : univ.filter (fun i => flag P a v i=true)=F.attach.image ike := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_attach,hasFlag]
    constructor
    · rintro ⟨e,he,hh⟩
      exact ⟨⟨e.val,(mem_pos P).mpr he⟩,hh⟩
    · rintro ⟨e,hr⟩
      exact ⟨_,(mem_pos P).mp e.property,hr⟩
  rw [supportSize,he,card_image_of_injective _ hi,card_attach]

theorem flag_lt (a : Edge m → Bool) (v : Vtx n) {j : Fin 4} (h : flag P a v j=true) :
    j.val < (P.p v).val+3 := by
  obtain ⟨e,_,rfl⟩ := (hasFlag P).mp h
  exact P.rank_lt v e

theorem pos_le (a : Edge m → Bool) (v : Vtx n) :
    (positives P a v).card ≤ (P.p v).val+3 := by
  apply le_trans _ (P.deg_lt v)
  rw [Fintype.card_subtype]
  apply card_le_card
  intro e h
  have h := (mem_pos P).mp h
  exact mem_filter.mpr ⟨mem_univ _,h ▸ incident_pick P a e⟩

def live (a : Edge m → Bool) (v : Vtx n) : N (even P v) → Prop
  | .inl i => flag P a v i=true
  | .inr _ => True

instance (a : Edge m → Bool) (v : Vtx n) (i : N (even P v)) :
    Decidable (live P a v i) := by cases i <;> unfold live <;> infer_instance

abbrev Fiber (a : Edge m → Bool) (v : Vtx n) := {i // live P a v i}
abbrev Fibers (a : Edge m → Bool) := Σ v, Fiber P a v

def lift (a : Edge m → Bool) : G P → Fibers P a
  | .inl e =>
    let v := pick P a e
    let i : Incident P.l P.r v := ⟨e,incident_pick P a e⟩
    ⟨v,⟨.inl (P.rank v i),(hasFlag P).mpr ⟨i,rfl,rfl⟩⟩⟩
  | .inr ⟨v,j⟩ => ⟨v,⟨.inr j,trivial⟩⟩

theorem liftAt (a : Edge m → Bool) (e : Edge m) (v : Vtx n) (h : pick P a e=v) :
    lift P a (Token P e) =
      ⟨v,⟨.inl (P.rank v ⟨e,h ▸ incident_pick P a e⟩),
        (hasFlag P).mpr ⟨⟨e,h ▸ incident_pick P a e⟩,h,rfl⟩⟩⟩ := by
  subst v
  rfl

theorem lift_bij (a : Edge m → Bool) : Bijective (lift P a) := by
  constructor
  · have idx (v w : Vtx n) (e : Incident P.l P.r v) (f : Incident P.l P.r w)
        (eq : v=w) (r : P.rank v e=P.rank w f) : e.val=f.val := by
      subst w
      exact congrArg Subtype.val ((P.rank v).injective r)
    intro x y h
    let atPort (z : Fibers P a) : Option (Fin 4) := z.2.val.elim some (fun _ => none)
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg atPort h
    cases x with
    | inl e =>
      cases y with
      | inl f =>
        change some (P.rank _ ⟨e,incident_pick P a e⟩) =
          some (P.rank _ ⟨f,incident_pick P a f⟩) at h₂
        have h' := Option.some.inj h₂
        exact congrArg Sum.inl (idx _ _ _ _ h₁ h')
      | inr y => obtain ⟨w,j⟩ := y; cases h₂
    | inr x =>
      obtain ⟨v,i⟩ := x
      cases y with
      | inl f => cases h₂
      | inr y =>
        obtain ⟨w,j⟩ := y
        change v=w at h₁
        subst w
        have hi := eq_of_heq (Sigma.mk.inj h).2
        have hj : i=j := Sum.inr.inj (congrArg (fun x : Fiber P a v => x.val) hi)
        subst j
        rfl
  · rintro ⟨v,⟨i,hi⟩⟩
    cases i with
    | inl i =>
      obtain ⟨e,he,hr⟩ := (hasFlag P).mp hi
      refine ⟨Token P e.val,?_⟩
      rw [liftAt P a e.val v he]
      simp [hr]
    | inr j =>
      exact ⟨atSite P v j,rfl⟩

noncomputable def splitG (a : Edge m → Bool) : G P ≃ Fibers P a :=
  Equiv.ofBijective (lift P a) (lift_bij P a)

def packet (L : Vtx n → Fin 3 → Bool) :=
  (List.ofFn (fun v => List.ofFn (L v))).flatten ++ [true,false]

theorem block_nth (ss : List (List Bool)) (h : ∀ a∈ss, a.length=3)
    (j : Nat) (k : Fin 3) (hj : j<ss.length) :
    ss.flatten.getD (3*j+k.val) false = (ss.getD j []).getD k.val false := by
  induction ss generalizing j with
  | nil => simp at hj
  | cons a ss ih =>
    have ha := h a (by simp)
    have ht := fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases j with
    | zero =>
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_left,ha,k.isLt]
    | succ j =>
      have he : 3*(j+1)+k.val-a.length=3*j+k.val := by omega
      have hl : a.length ≤ 3*(j+1)+k.val := by omega
      have ht' : j<ss.length := by simpa using hj
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right,hl,he] using ih ht j ht'

theorem block_len (ss : List (List Bool)) (h : ∀ a∈ss, a.length=3) :
    ss.flatten.length=3*ss.length := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    have ha := h a (by simp)
    have ht := fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp [ha,ih ht,Nat.mul_succ,Nat.add_comm]

theorem packetPt (L : Vtx n → Fin 3 → Bool) (v : Vtx n) (a : Fin 3) :
    (packet L).getD (point v a).val false=L v a := by
  let ss := List.ofFn (fun v => List.ofFn (L v))
  have h : ∀ x∈ss, x.length=3 := by
    simp only [ss,List.mem_ofFn]
    rintro x ⟨i,rfl⟩
    simp
  have hlen := block_len ss h
  have hlen' : ss.length=n := by simp [ss]
  have hh : 3*v.val+a.val<ss.flatten.length := by
    rw [hlen,hlen']
    have := v.isLt
    have := a.isLt
    omega
  simp only [packet,point]
  change (ss.flatten++[true,false]).getD (3*v.val+a.val) false = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hh,← List.getD_eq_getElem?_getD,
    block_nth ss h _ _ (hlen'.symm ▸ v.isLt)]
  simp only [ss,List.getD_eq_getElem?_getD,List.getElem?_ofFn,v.isLt,a.isLt,dif_pos,Option.getD_some]

theorem packet_tail (L : Vtx n → Fin 3 → Bool) :
    (packet L).getD (present n).val false=true ∧
      (packet L).getD (absent n).val false=false := by
  let ss := List.ofFn (fun v => List.ofFn (L v))
  have h : ∀ x∈ss, x.length=3 := by
    simp only [ss,List.mem_ofFn]
    rintro x ⟨i,rfl⟩
    simp
  have hh : ss.flatten.length=3*n := by rw [block_len ss h]; simp [ss]
  change (ss.flatten++[true,false]).getD (3*n) false=true ∧
    (ss.flatten++[true,false]).getD (3*n+1) false=false
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right,hh]

theorem packetReads (L : Vtx n → Fin 3 → Bool) (v : Vtx n) (k : Fin 5) :
    (packet L).getD (translate P v k).val false=lookup (permute P L v) k := by
  unfold translate lookup
  split
  · exact packetPt L v _
  · by_cases hh : k.val=3
    · rw [if_pos hh,(packet_tail L).1]
      simp [hh]
    · rw [if_neg hh,(packet_tail L).2]
      simp [hh]

def Link (L : Vtx n → Fin 3 → Bool) (x y : G P) : Prop :=
  (packet L).getD (graphLab P x y).val false=true

theorem graphExists (L : Vtx n → Fin 3 → Bool) {e : Edge m} {v : Vtx n} {i : Loc P v}
    (h : Link P L (Token P e) (atSite P v i)) : P.l e=v ∨ P.r e=v := by
  change (packet L).getD (crossLabel P e v i).val false=true at h
  by_contra hg
  rw [crossLabel,dif_neg hg,(packet_tail L).2] at h
  contradiction

theorem matching_blocks {L : Vtx n → Fin 3 → Bool} (f : G P → G P)
    (h : ∀ x, f (f x)=x ∧ Link P L x (f x))
    (a : Edge m → Bool)
    (ha : ∀ e, owner P (f (Token P e))=some (pick P a e)) :
    ∀ x, (lift P a (f x)).1=(lift P a x).1 := by
  intro x
  have h₁ := (h x).2
  have h₂ := (h x).1
  cases x with
  | inl e =>
    have he := ha e
    cases hg : f (.inl e) with
    | inl j => simp [hg,owner] at he
    | inr y => obtain ⟨v,j⟩ := y; simpa [hg,owner,lift] using he
  | inr x =>
    obtain ⟨v,i⟩ := x
    cases hg : f (.inr ⟨v,i⟩) with
    | inl e =>
      rw [hg] at h₂
      simpa [h₂,owner,lift,hg] using (ha e).symm
    | inr y =>
      obtain ⟨w,j⟩ := y
      have eq : v=w := by
        by_contra hn
        rw [hg,Link] at h₁
        have bad : graphLab P (atSite P v i) (atSite P w j)=absent n := dif_neg hn
        change (packet L).getD (graphLab P (atSite P v i) (atSite P w j)).val false=true at h₁
        rw [bad,(packet_tail L).2] at h₁
        contradiction
      simp [hg,lift,eq]

theorem within (L : Vtx n → Fin 3 → Bool) (a : Edge m → Bool)
    {v : Vtx n} {x y : G P} {i j : Fiber P a v}
    (hx : lift P a x=⟨v,i⟩) (hy : lift P a y=⟨v,j⟩) :
    Link P L x y ↔ patch (even P v) (flag P a v) (permute P L v) i.val j.val := by
  have loc (w : Vtx n) (k : Loc P w) : lift P a (atSite P w k)=⟨w,⟨Sum.inr k,trivial⟩⟩ := rfl
  have tok (e : Edge m) (i : Fiber P a v) (h : lift P a (Token P e)=⟨v,i⟩) :
      ∃ h' : P.l e=v ∨ P.r e=v,
        pick P a e=v ∧ i.val=.inl (P.rank v ⟨e,h'⟩) := by
    have h₁ : pick P a e=v := congrArg Sigma.fst h
    have h₂ := liftAt P a e v h₁
    refine ⟨h₁ ▸ incident_pick P a e,h₁,?_⟩
    rw [h] at h₂
    exact congrArg (fun y : Fiber P a v => y.val) (eq_of_heq (Sigma.mk.inj h₂).2)
  have ht (e : Edge m) (i : Fiber P a v) (k : Loc P v)
      (h : lift P a (Token P e)=⟨v,i⟩) :
      Link P L (Token P e) (atSite P v k) ↔
        patch (even P v) (flag P a v) (permute P L v) i.val (.inr k) := by
    obtain ⟨he,hpick,heq⟩ := tok e i h
    have hf : flag P a v (P.rank v ⟨e,he⟩)=true :=
      (hasFlag P).mpr ⟨⟨e,he⟩,hpick,rfl⟩
    change (packet L).getD (crossLabel P e v k).val false=true ↔ _
    rw [crossLabel,dif_pos he,packetReads,heq,choice_reads,hf]
    simp only [true_and,eq_self]
  cases x with
  | inl e =>
    cases y with
    | inl f =>
      obtain ⟨he,hp,heq⟩ := tok e i hx
      obtain ⟨hf,_,hfeq⟩ := tok f j hy
      have ha : flag P a v (P.rank v ⟨e,he⟩)=true :=
        (hasFlag P).mpr ⟨⟨e,he⟩,hp,rfl⟩
      change (packet L).getD (absent n).val false=true ↔ _
      rw [(packet_tail L).2,heq,hfeq]
      simp [patch,ha]
    | inr y =>
      obtain ⟨w,k⟩ := y
      have hw : w=v := congrArg Sigma.fst hy
      subst w
      have e' : j.val=.inr k := congrArg (fun y : Fiber P a v => y.val)
        (eq_of_heq (Sigma.mk.inj (hy.symm.trans (loc v k))).2)
      simpa only [atSite,e'] using ht e i k hx
  | inr x =>
    obtain ⟨w,k⟩ := x
    have hw : w=v := congrArg Sigma.fst hx
    subst w
    have hℓ : i.val=.inr k := congrArg (fun y : Fiber P a v => y.val)
      (eq_of_heq (Sigma.mk.inj (hx.symm.trans (loc v k))).2)
    cases y with
    | inl e =>
      obtain ⟨he,_,hj⟩ := tok e j hy
      rw [hℓ,hj]
      have hh := ht e j k hy
      rw [hj] at hh
      exact hh
    | inr y =>
      obtain ⟨w',k'⟩ := y
      have hw : w'=v := congrArg Sigma.fst hy
      subst w'
      have hr : j.val=.inr k' :=
        congrArg (fun y : Fiber P a v => y.val) (eq_of_heq (Sigma.mk.inj (hy.symm.trans (loc v k'))).2)
      rw [hℓ,hr,inner_reads]
      change (packet L).getD (graphLab P (atSite P v k) (atSite P v k')).val false=true ↔ _
      have eq : graphLab P (atSite P v k) (atSite P v k') =
        translate P v (innerTag (even P v) k k') := dif_pos rfl
      rw [eq,packetReads]

theorem within_live (a : Edge m → Bool) (v : Vtx n) (L : Fin 3 → Bool)
    {x y : N (even P v)} (h : patch (even P v) (flag P a v) L x y) (hx : live P a v x) :
    live P a v y := by
  cases x <;> cases y <;> simp_all [live,patch]

theorem no_live_loop (a : Edge m → Bool) (v : Vtx n) (L : Fin 3 → Bool)
    (i : N (even P v)) (h : ¬live P a v i) : patch (even P v) (flag P a v) L i i := by
  cases i <;> simp_all [live,patch]

theorem local_count (a : Edge m → Bool) (v : Vtx n) (L : Vtx n → Fin 3 → Bool) :
    (pmSet (even P v) (flag P a v) (permute P L v)).card =
      if (positives P a v).card % 2 = (P.p v).val ∧ L v (expression a (site P v))=true
      then 1 else 0 := by
  have hm := (P.p v).isLt
  have pp : (P.p v).val=0 ∨ (P.p v).val=1 := by omega
  rw [csite]
  rcases pp with h|h
  · have he : even P v=true := by simp [even,h]
    rw [he,all_even (flag P a v) _ (fun i hi => by simpa [h] using flag_lt P a v hi)]
    have hb := pos_le P a v
    simp [h] at hb
    have hl : listed 3 true (flag P a v) (permute P L v) ↔
        (positives P a v).card % 2=(P.p v).val ∧ L v (colorOf P v (positives P a v).card)=true := by
      unfold listed
      rw [flag_contains,permute_nat,h]
      simp [hb]
    by_cases ht : listed 3 true (flag P a v) (permute P L v)
    · rw [if_pos ht,if_pos (hl.mp ht)]
    · rw [if_neg ht,if_neg (fun hh => ht (hl.mpr hh))]
  · have he : even P v=false := by simp [even,h]
    rw [he,all_odd]
    have hb := pos_le P a v
    simp [h] at hb
    have hl : listed 4 false (flag P a v) (permute P L v) ↔
        (positives P a v).card % 2=(P.p v).val ∧ L v (colorOf P v (positives P a v).card)=true := by
      unfold listed
      rw [flag_contains,permute_nat,h]
      simp [hb]
    by_cases ht : listed 4 false (flag P a v) (permute P L v)
    · rw [if_pos ht,if_pos (hl.mp ht)]
    · rw [if_neg ht,if_neg (fun hh => ht (hl.mpr hh))]

theorem local_iff (a : Edge m → Bool) (v : Vtx n) (L : Vtx n → Fin 3 → Bool) :
    (∃! f : N (even P v) → N (even P v), pmG (even P v) (flag P a v) (permute P L v) f) ↔
      (positives P a v).card % 2 = (P.p v).val ∧ L v (expression a (site P v))=true := by
  have eq := local_count P a v L
  let S := pmSet (even P v) (flag P a v) (permute P L v)
  have mem (f) : f∈S ↔ pmG (even P v) (flag P a v) (permute P L v) f := pm_mem _ _ _ f
  constructor
  · rintro ⟨f,hf,_⟩
    by_contra h
    have e : S.card=0 := by simpa [S,h] using eq
    have h0 := card_pos.mpr ⟨f,(mem f).mpr hf⟩
    omega
  · intro h
    have he : S.card=1 := by simpa [S,h] using eq
    obtain ⟨f,hf⟩ := card_eq_one.mp he
    refine ⟨f,(mem f).mp (by simp [hf]),?_⟩
    intro g hg
    have hh := (mem g).mpr hg
    simpa [hf] using hh

def Valid (L : Vtx n → Fin 3 → Bool) (f : G P → G P) :=
  ∀ x, f (f x)=x ∧ Link P L x (f x)

def Mates (a : Edge m → Bool) (f : G P → G P) :=
  ∀ e, owner P (f (Token P e))=some (pick P a e)

theorem mate_from_blocks {L : Vtx n → Fin 3 → Bool} {a : Edge m → Bool} {f : G P → G P}
    (h : Valid P L f) (hf : ∀ x, (lift P a (f x)).1=(lift P a x).1) : Mates P a f := by
  intro e
  have h₁ := (h (Token P e)).2
  have h₂ := hf (Token P e)
  cases eq : f (Token P e) with
  | inl j =>
    rw [eq] at h₁
    change (packet L).getD (absent n).val false=true at h₁
    rw [(packet_tail L).2] at h₁
    contradiction
  | inr x =>
    obtain ⟨v,j⟩ := x
    rw [eq] at h₂
    change v=pick P a e at h₂
    simp [owner,h₂]

def inferSigns (f : G P → G P) (e : Edge m) := decide (owner P (f (Token P e))=some (P.l e))

theorem actual_mates {L : Vtx n → Fin 3 → Bool} {f : G P → G P}
    (h : Valid P L f) : Mates P (inferSigns P f) f := by
  intro e
  have h₁ := (h (Token P e)).2
  simp only [pick,inferSigns,decide_eq_true_eq]
  cases eq : f (Token P e) with
  | inl j =>
    rw [eq] at h₁
    change (packet L).getD (absent n).val false=true at h₁
    rw [(packet_tail L).2] at h₁
    contradiction
  | inr x =>
    obtain ⟨v,j⟩ := x
    rw [eq] at h₁
    rcases graphExists P L h₁ with hv|hv
    · simp [owner,pick,hv]
    · simp [owner,pick,hv,P.noLoop e]

def OK (a : Edge m → Bool) (L : Vtx n → Fin 3 → Bool) :=
  ∀ v, (positives P a v).card % 2=(P.p v).val ∧ L v (expression a (site P v))=true

theorem liftCast {α : Type} {β : α → Type} (z : Sigma β) {v : α} (h : z.1=v) :
    z=⟨v,cast (congrArg β h) z.2⟩ := by
  obtain ⟨j,y⟩ := z
  change j=v at h
  subst v
  rfl

theorem localize (a : Edge m → Bool) (L : Vtx n → Fin 3 → Bool) (f : G P → G P)
    (h : Valid P L f) (hm : Mates P a f) :
    ∀ v, ∃ g : N (even P v) → N (even P v),
      pmG (even P v) (flag P a v) (permute P L v) g ∧
      ∀ (x : Fiber P a v) (y : G P), lift P a y=⟨v,x⟩ →
        ∃ hx : live P a v (g x.val), lift P a (f y)=⟨v,⟨g x.val,hx⟩⟩ := by
  let E := splitG P a
  let FX (x : Fibers P a) := E (f (E.symm x))
  have hB (x : Fibers P a) : (FX x).1=x.1 := by
    have he := matching_blocks P f h a hm (E.symm x)
    change (FX x).1 = (E (E.symm x)).1 at he
    simpa only [E.apply_symm_apply] using he
  have hF (x : Fibers P a) : FX (FX x)=x := by
    simp only [FX,Equiv.symm_apply_apply,(h _).1,Equiv.apply_symm_apply]
  intro v
  let onPart (x : Fiber P a v) : Fiber P a v :=
    cast (congrArg (Fiber P a) (hB ⟨v,x⟩)) (FX ⟨v,x⟩).2
  have partEq (x : Fiber P a v) : FX ⟨v,x⟩ = ⟨v,onPart x⟩ :=
    liftCast (FX ⟨v,x⟩) (hB ⟨v,x⟩)
  let gg (i : N (even P v)) : N (even P v) :=
    if hh : live P a v i then (onPart ⟨i,hh⟩).val else i
  have ggEq (x : Fiber P a v) : gg x.val = (onPart x).val := by
    simp [gg,x.property]
  refine ⟨gg,?_,?_⟩
  · intro x
    by_cases hh : live P a v x
    · let z : Fiber P a v := ⟨x,hh⟩
      let y := E.symm ⟨v,z⟩
      have e : lift P a y=⟨v,z⟩ := E.apply_symm_apply _
      have hw := partEq z
      change lift P a (f y)=_ at hw
      have k := (within P L a e hw).mp ((h y).2)
      have q : onPart (onPart z)=z := by
        have hp := hF ⟨v,z⟩
        rw [partEq z,partEq (onPart z)] at hp
        exact eq_of_heq (Sigma.mk.inj hp).2
      change gg (gg z.val)=z.val ∧ patch _ _ _ z.val (gg z.val)
      rw [ggEq z,ggEq (onPart z),q]
      exact ⟨rfl,k⟩
    · simp only [gg,dif_neg hh,true_and]
      exact no_live_loop P a v _ x hh
  · intro x y hy
    have he : E.symm ⟨v,x⟩=y := E.symm_apply_eq.mpr hy.symm
    have hw := partEq x
    simp only [FX,he] at hw
    change lift P a (f y)=_ at hw
    rw [ggEq x]
    exact ⟨(onPart x).property,hw⟩

theorem good_from_matching {a : Edge m → Bool} {L : Vtx n → Fin 3 → Bool} {f : G P → G P}
    (h : Valid P L f) (hm : Mates P a f) : OK P a L := by
  intro v
  obtain ⟨g,hg,_⟩ := localize P a L f h hm v
  have e := local_count P a v L
  by_contra hn
  rw [if_neg hn] at e
  have h0 := card_pos.mpr ⟨g,(pm_mem _ _ _ _).mpr hg⟩
  omega

theorem glue (a : Edge m → Bool) (L : Vtx n → Fin 3 → Bool) (ok : OK P a L) :
    ∃! f : G P → G P, Valid P L f ∧ Mates P a f := by
  classical
  have H (v : Vtx n) := (local_iff P a v L).mpr (ok v)
  let g (v : Vtx n) := Classical.choose (H v).exists
  have hg (v : Vtx n) : pmG (even P v) (flag P a v) (permute P L v) (g v) :=
    Classical.choose_spec (H v).exists
  have huniq (v : Vtx n) (g' : N (even P v) → N (even P v))
      (h : pmG (even P v) (flag P a v) (permute P L v) g') : g'=g v := by
    obtain ⟨k,_,hk⟩ := H v
    exact (hk g' h).trans (hk _ (hg v)).symm
  let E := splitG P a
  let act (x : Fibers P a) : Fibers P a :=
    ⟨x.1,⟨g x.1 x.2.val,within_live P a x.1 _ (hg x.1 x.2.val).2 x.2.property⟩⟩
  let f (x : G P) := E.symm (act (E x))
  have liftF (x : G P) : lift P a (f x)=act (lift P a x) := E.apply_symm_apply _
  have hF : Valid P L f := by
    intro x
    have hA (y : Fibers P a) : act (act y)=y := by
      obtain ⟨i,w⟩ := y
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subtype.ext ((hg i w.val).1))
    constructor
    · apply E.injective
      change lift P a (f (f x))=lift P a x
      rw [liftF,liftF,hA]
    · have hy := liftF x
      generalize hx : lift P a x=vx at hy
      obtain ⟨v,i⟩ := vx
      exact (within P L a hx hy).mpr ((hg v i.val).2)
  have hB : Mates P a f := mate_from_blocks P hF (fun x => by rw [liftF])
  refine ⟨f,⟨hF,hB⟩,?_⟩
  rintro f' ⟨ok',mat'⟩
  funext x
  apply E.injective
  change lift P a (f' x)=lift P a (f x)
  generalize hx : lift P a x=w
  obtain ⟨v,i⟩ := w
  obtain ⟨g',hg',k⟩ := localize P a L f' ok' mat' v
  have hh := huniq v g' hg'
  obtain ⟨_,he⟩ := k i x hx
  rw [liftF,hx,he]
  subst g'
  rfl

def IsGood (L : Vtx n → Fin 3 → Bool) (c : V m → Fin 3) :=
  c 0=0 ∧ proper c ∧ (∀ v, L v (c (site P v))=true) ∧
    ∀ v, (positives P (fun e => decide (c (u e)=1)) v).card % 2=(P.p v).val

theorem signs_expr (a : Edge m → Bool) :
    (fun e => decide (expression a (u e)=1))=a := by
  funext e
  unfold expression
  rw [form_unit]
  cases h : a e <;> simp [sg,h]

theorem color_ok (a : Edge m → Bool) (L : Vtx n → Fin 3 → Bool) :
    IsGood P L (expression a) ↔ OK P a L := by
  constructor
  · intro h v
    exact ⟨by simpa only [signs_expr] using h.2.2.2 v,h.2.2.1 v⟩
  · intro h
    refine ⟨by simp [expression,form], expr_proper a, fun v => (h v).2,?_⟩
    rw [signs_expr]
    exact fun v => (h v).1

theorem represent (L : Vtx n → Fin 3 → Bool) :
    ∃ F : {c // IsGood P L c} ≃ {f // Valid P L f},
      ∀ c e, owner P ((F c).val (Token P e)) =
        some (pick P (fun j => decide (c.val (u j)=1)) e) := by
  classical
  let S (c : {c // IsGood P L c}) (e : Edge m) := decide (c.val (u e)=1)
  have hc (c : {c // IsGood P L c}) := c_eq c.val c.property.1 c.property.2.1
  have hG (c : {c // IsGood P L c}) :
      ∃! f : G P → G P, Valid P L f ∧ Mates P (S c) f := by
    apply glue
    apply (color_ok P _ L).mp
    rw [show expression (S c)=c.val from hc c]
    exact c.property
  let F (c : {c // IsGood P L c}) : {f // Valid P L f} :=
    ⟨Classical.choose (hG c).exists,(Classical.choose_spec (hG c).exists).1⟩
  have hF (c : {c // IsGood P L c}) : Mates P (S c) (F c).val :=
    (Classical.choose_spec (hG c).exists).2
  have H : Bijective F := by
    constructor
    · intro c d he
      have hs : S c=S d := by
        funext e
        have hp := (hF c e).symm.trans (he.symm ▸ hF d e)
        have hp := Option.some.inj hp
        cases a : S c e <;> cases b : S d e <;>
          simp_all [pick,P.noLoop e,Ne.symm (P.noLoop e)]
      apply Subtype.ext
      exact (hc c).symm.trans ((congrArg expression hs).trans (hc d))
    · intro f
      let a := inferSigns P f.val
      have ha : Mates P a f.val := actual_mates P f.property
      have ok := good_from_matching P f.property ha
      let c : {c // IsGood P L c} := ⟨expression a,(color_ok P a L).mpr ok⟩
      have hS : S c=a := signs_expr a
      have h' : Mates P (S c) f.val := hS.symm ▸ ha
      refine ⟨c,Subtype.ext ?_⟩
      obtain ⟨g,_,hg⟩ := hG c
      exact (hg _ ⟨(F c).property,hF c⟩).trans (hg _ ⟨f.property,h'⟩).symm
  exact ⟨Equiv.ofBijective F H,hF⟩

end Graph

theorem filter_irrel {α : Type} (q : α → Prop) (a b : DecidablePred q) (s : Finset α) :
    @Finset.filter α q a s=@Finset.filter α q b s := by
  ext i
  simp only [Finset.mem_filter]

theorem unit_eq {m : Nat} (e : Fin m) :
    u e=(fun j => if e=j then (1 : Fin 3) else 0) := by
  funext j
  by_cases h : e=j <;> simp [u,Pi.single_apply,h,eq_comm]

theorem unit_any {m : Nat} (e : Fin m) (D : DecidablePred (fun j => e=j)) :
    (fun j => @ite (Fin 3) (e=j) (D j) 1 0)=u e := by
  rw [unit_eq]
  funext j
  by_cases h : e=j
  · simp only [if_pos h]
  · simp only [if_neg h]

theorem update_irrel {α β : Type} (d₁ d₂ : DecidableEq α) (x : α → β) (j : α) (v : β) :
    @Function.update α (fun _ => β) d₁ x j v = @Function.update α (fun _ => β) d₂ x j v := by
  rw [Subsingleton.elim d₁ d₂]

theorem pick_irrel {m : Nat} {α : Type} (c : (Fin m → Fin 3) → Fin 3) (e : Fin m) (l r : α)
    (D₁ D₂ : DecidablePred (fun j => e=j))
    (d₁ : Decidable (c (fun j => @ite (Fin 3) (e=j) (D₁ j) 1 0)=1))
    (d₂ : Decidable (c (fun j => @ite (Fin 3) (e=j) (D₂ j) 1 0)=1)) :
    @ite α _ d₁ l r = @ite α _ d₂ l r := by
  have h := congrArg (fun x => c x=1) ((unit_any e D₁).trans (unit_any e D₂).symm)
  by_cases p : c (fun j => @ite (Fin 3) (e=j) (D₁ j) 1 0)=1
  · rw [if_pos p,if_pos (h.mp p)]
  · rw [if_neg p,if_neg (fun q => p (h.mpr q))]

end PEqualNP.Outside.L_lib_1759_aux

theorem PEqualNP.Outside.L_lib_1759 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (l r : Fin m → Fin n) (p : Fin n → Fin 2),
  (∀ e, l e ≠ r e) →
  (∀ v, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ (p v).val+3) →
  let V := Fin m → Fin 3
  let unit := fun (e : Fin m) (j : Fin m) => if e = j then (1 : Fin 3) else 0
  let site := fun v e => if l e = v then (1 : Fin 3) else if r e = v then 2 else 0
  ∃ (s : Nat) (lab : Fin s → Fin s → Fin (3*n+2)) (node : Fin m → Fin s)
    (owner : Fin s → Option (Fin n)),
    s ≤ m+5*n ∧ Function.Injective node ∧ (∀ e, owner (node e) = none) ∧
    (∀ x y, lab x y = lab y x) ∧ (∀ x, (lab x x).val = 3*n+1) ∧
    (Finset.univ.filter (fun z : Fin s × Fin s =>
      z.1.val < z.2.val ∧ (lab z.1 z.2).val ≠ 3*n+1)).card ≤ 4*m+4*n ∧
    ∀ L : Fin n → Fin 3 → Bool,
      let bits := (List.ofFn (fun v => List.ofFn (L v))).flatten ++ [true, false]
      let pm := fun (f : Fin s → Fin s) => ∀ x, f (f x) = x ∧
        bits.getD (lab x (f x)).val false = true
      let good := fun (c : V → Fin 3) => c 0 = 0 ∧
        (∀ x j, c x ≠ c (Function.update x j (x j+1))) ∧
        (∀ v, L v (c (site v)) = true) ∧
        ∀ v, (Finset.univ.filter (fun e =>
          (if c (unit e) = 1 then l e else r e) = v)).card % 2 = (p v).val
      ∃ F : {c // good c} ≃ {f // pm f},
        ∀ c e, owner ((F c).val (node e)) =
          some (if c.val (unit e) = 1 then l e else r e) := by
  dsimp only
  intro n m l r p ne bd
  let I := PEqualNP.Outside.L_lib_1759_aux.Incident l r
  have dg (v : Fin n) : Fintype.card (I v) ≤ (p v).val+3 := by
    rw [Fintype.card_subtype]
    convert bd v using 1
    exact congrArg Finset.card (PEqualNP.Outside.L_lib_1759_aux.filter_irrel _ _ _ _)
  let P := PEqualNP.Outside.L_lib_1759_aux.shape l r p ne dg
  let s := Fintype.card (PEqualNP.Outside.L_lib_1759_aux.G P)
  let E : PEqualNP.Outside.L_lib_1759_aux.G P ≃ Fin s := Fintype.equivFin _
  let lab (x y : Fin s) := PEqualNP.Outside.L_lib_1759_aux.graphLab P (E.symm x) (E.symm y)
  refine ⟨s,lab,fun e => E (Sum.inl e),fun x => PEqualNP.Outside.L_lib_1759_aux.owner P (E.symm x),
    PEqualNP.Outside.L_lib_1759_aux.size_bound P,
    fun _ _ h => Sum.inl.inj (E.injective h),
    fun e => by
      change PEqualNP.Outside.L_lib_1759_aux.owner P (E.symm (E (Sum.inl e)))=none
      rw [E.symm_apply_apply]
      rfl,
    fun x y => PEqualNP.Outside.L_lib_1759_aux.graph_symm P _ _,?_,?_,?_⟩
  · intro x
    change (PEqualNP.Outside.L_lib_1759_aux.graphLab P (E.symm x) (E.symm x)).val=_
    rw [PEqualNP.Outside.L_lib_1759_aux.graph_diag]
    rfl
  · have hh := PEqualNP.Outside.L_lib_1759_aux.edge_bound P E
    convert hh using 1
    exact congrArg Finset.card (PEqualNP.Outside.L_lib_1759_aux.filter_irrel _ _ _ _)
  · intro L
    dsimp only
    let pm (f : Fin s → Fin s) := ∀ x, f (f x)=x ∧
      (PEqualNP.Outside.L_lib_1759_aux.packet L).getD (lab x (f x)).val false=true
    obtain ⟨F,hF⟩ := PEqualNP.Outside.L_lib_1759_aux.represent P L
    let A := Equiv.arrowCongr E E
    have hPM (f : PEqualNP.Outside.L_lib_1759_aux.G P → PEqualNP.Outside.L_lib_1759_aux.G P) :
        PEqualNP.Outside.L_lib_1759_aux.Valid P L f ↔ pm (A f) := by
      constructor
      · intro h x
        have h' := h (E.symm x)
        change E (f (E.symm (E (f (E.symm x)))))=x ∧
          (PEqualNP.Outside.L_lib_1759_aux.packet L).getD
            (lab x (E (f (E.symm x)))).val false=true
        simp only [lab,E.symm_apply_apply,h'.1,E.apply_symm_apply]
        exact ⟨trivial,h'.2⟩
      · intro h x
        have h' := h (E x)
        change E (f (E.symm (E (f (E.symm (E x))))))=E x ∧
          (PEqualNP.Outside.L_lib_1759_aux.packet L).getD
            (lab (E x) (E (f (E.symm (E x))))).val false=true at h'
        simp only [lab,E.symm_apply_apply] at h'
        exact ⟨E.injective h'.1,h'.2⟩
    let R := Equiv.subtypeEquiv A hPM
    let good (c : (Fin m → Fin 3) → Fin 3) :=
      c 0=0 ∧ (∀ x j, c x ≠ c (Function.update x j (x j+1))) ∧
      (∀ v, L v (c (fun e => if l e=v then (1 : Fin 3) else if r e=v then 2 else 0))=true) ∧
      ∀ v, (@Finset.filter _ (fun e =>
        (if c (fun j => if e=j then (1 : Fin 3) else 0)=1 then l e else r e)=v)
        (fun _ => Classical.propDecidable _) Finset.univ).card % 2=(p v).val
    have gEq (c : (Fin m → Fin 3) → Fin 3) :
        good c ↔ PEqualNP.Outside.L_lib_1759_aux.IsGood P L c := by
      have filt (v : Fin n) :
          (@Finset.filter _ (fun e =>
            (if c (fun j => if e=j then (1 : Fin 3) else 0)=1 then l e else r e)=v)
            (fun _ => Classical.propDecidable _) Finset.univ).card =
          (PEqualNP.Outside.L_lib_1759_aux.positives P (fun e =>
            decide (c (PEqualNP.Outside.L_lib_1759_aux.u e)=1)) v).card := by
        congr 1
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,
          PEqualNP.Outside.L_lib_1759_aux.positives,
          PEqualNP.Outside.L_lib_1759_aux.pick,
          PEqualNP.Outside.L_lib_1759_aux.unit_eq,decide_eq_true_eq]
        rfl
      unfold good PEqualNP.Outside.L_lib_1759_aux.IsGood
      simp_rw [filt]
      rfl
    refine ⟨(Equiv.subtypeEquiv (Equiv.refl _) ?_).trans (F.trans R),?_⟩
    · intro c
      change _ ↔ PEqualNP.Outside.L_lib_1759_aux.IsGood P L c
      rw [←gEq c]
      unfold good
      refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
      · apply forall_congr'
        intro x
        apply forall_congr'
        intro j
        exact (congrArg (fun y => c x ≠ c y)
          (PEqualNP.Outside.L_lib_1759_aux.update_irrel _ _ x j (x j+1))).to_iff
      · apply forall_congr'
        intro v
        apply Iff.of_eq
        congr 3
        all_goals first | rfl | (funext e; split_ifs <;> rfl)
      · apply forall_congr'
        intro v
        apply Iff.of_eq
        congr 3
        ext e
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact (congrArg (fun x => x=v)
          (PEqualNP.Outside.L_lib_1759_aux.pick_irrel c e (l e) (r e) _ _ _ _)).to_iff
    · intro c e
      change PEqualNP.Outside.L_lib_1759_aux.owner P
        (E.symm (E ((F _).val (E.symm (E (Sum.inl e)))))) = _
      rw [E.symm_apply_apply,E.symm_apply_apply,hF]
      simp only [PEqualNP.Outside.L_lib_1759_aux.pick,PEqualNP.Outside.L_lib_1759_aux.unit_eq,decide_eq_true_eq]
      exact congrArg some (PEqualNP.Outside.L_lib_1759_aux.pick_irrel c.val e (l e) (r e) _ _ _ _)
