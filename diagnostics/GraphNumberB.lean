import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171444_aux.Encoding
open PEqualNP
abbrev count (n : Nat) := n*(n-1)/2
abbrev Bits (n : Nat) := Fin (count n)→Bool
def read (x : List Bool) (i j : Nat) := x.getD (UniformTemplate.pairIdx i j) false
def adj {n} (x : Bits n) (i j : Fin n) := i≠j ∧ read (List.ofFn x) i j=true

theorem symm (x : List Bool) (i j : Nat) : read x i j=read x j i := by
  simp only [read,UniformTemplate.pairIdx,min_comm i j,max_comm i j]

theorem agree {n : Nat} (x z : List Bool) (sub : ∀i j : Nat,i<j→j<n → read z i j=read x i j)
    {i j : Nat} (a : i<n) (b : j<n) (ne : i≠j) : read z i j=read x i j := by
  rcases lt_or_gt_of_ne ne with l|r
  · exact sub i j l b
  · rw [symm z i j,symm x i j,sub j i r a]

theorem mono {n} {x z : Bits n} (h : ∀b,x b=true → z b=true) {i j : Fin n} (hx : adj x i j) : adj z i j := by
  refine ⟨hx.1,?_⟩
  let p:=UniformTemplate.pairIdx i j
  change (List.ofFn z).getD p false=true
  have q:=hx.2
  change (List.ofFn x).getD p false=true at q
  by_cases good : p<count n
  · simpa [List.getD_eq_getElem?_getD,good] using h ⟨p,good⟩ (by simpa [List.getD_eq_getElem?_getD,good] using q)
  · simp [List.getD_eq_getElem?_getD,good] at q

def joinV {n m} : Fin n ⊕ Fin m → Fin (n+m)
| .inl i=>⟨i,by omega⟩
| .inr j=>⟨n+j,by omega⟩
def splitV {n m} (j : Fin (n+m)) : Fin n⊕Fin m :=
  if h:j.val<n then .inl ⟨j,h⟩ else .inr ⟨j-n,by omega⟩

theorem join_split {n m} (i : Fin (n+m)) : joinV (splitV i)=i := by
  unfold splitV;split <;> apply Fin.ext <;> simp [joinV] <;> omega

theorem join_inj {n m} : Function.Injective (@joinV n m) := by
  rintro (i|i) (j|j) h <;> have eq:=congrArg Fin.val h <;> simp [joinV] at eq ⊢ <;> first | exact Fin.ext eq | omega

def plusV {n} : Option (Fin n)→Fin (n+1)
| none=>⟨n,by omega⟩
| some i=>⟨i,by omega⟩
def minusV {n} (j : Fin (n+1)) : Option (Fin n) :=
  if h:j.val<n then some ⟨j,h⟩ else none
theorem plus_minus {n} (i : Fin (n+1)) : plusV (minusV i)=i := by
  unfold minusV;split <;> apply Fin.ext <;> simp [plusV] <;> omega
theorem plus_inj {n} : Function.Injective (@plusV n) := by
  rintro (_|i) (_|j) h <;> have eq:=congrArg Fin.val h <;> simp [plusV] at eq ⊢ <;> first | exact Fin.ext eq | omega

def separate {V U : Type} (E : V→V→Prop) (F : U→U→Prop) : V⊕U→V⊕U→Prop
| .inl i,.inl j=>E i j
| .inr i,.inr j=>F i j
| _,_=> False
def apex {V : Type} (E : V→V→Prop) (yes : Bool) : Option V→Option V→Prop
| some i,some j=>E i j
| none,none=>False
| _,_=>yes=true

theorem cone_rel {n} (x : Bits n) (z : Bits (n+1)) (yes : Bool)
    (sub : ∀i j : Nat,i<j→j<n → read (List.ofFn z) i j=read (List.ofFn x) i j)
    (new : ∀i : Nat,i<n → read (List.ofFn z) i n=yes)
    (i j : Option (Fin n)) : apex (adj x) yes i j ↔ adj z (plusV i) (plusV j) := by
  cases i with
  | none =>
    cases j with
    | none=>simp [apex,adj]
    | some j=>
      have ne : n≠j.val := by omega
      simp [apex,adj,plusV,Fin.ext_iff,ne,symm (List.ofFn z) n j,new j j.isLt]
  | some i =>
    cases j with
    | none=>
      have ne : i.val≠n := by omega
      simp [apex,adj,plusV,Fin.ext_iff,ne,new i i.isLt]
    | some j=>
      by_cases e:i=j
      · subst j;simp [apex,adj]
      have ne : i.val≠j.val := fun eq=>e (Fin.ext eq)
      simp [apex,adj,plusV,Fin.ext_iff,ne,agree _ _ sub i.isLt j.isLt ne]

theorem union_rel {n m} (x : Bits n) (y : Bits m) (z : Bits (n+m))
    (mix : ∀i j : Nat,i<j→j<n+m → read (List.ofFn z) i j=
      (if j<n then read (List.ofFn x) i j else if i<n then false else read (List.ofFn y) (i-n) (j-n)))
    (i j : Fin n ⊕ Fin m) : separate (adj x) (adj y) i j ↔ adj z (joinV i) (joinV j) := by
  have old (i j : Nat) (hi : i<j) (hj : j<n) : read (List.ofFn z) i j=read (List.ofFn x) i j := by
    simpa [hj] using mix i j hi (by omega)
  have right (i j : Nat) (hi : i<j) (hj : j<m) :
      read (List.ofFn z) (n+i) (n+j)=read (List.ofFn y) i j := by
    simpa using mix (n+i) (n+j) (by omega) (by omega)
  have rpair (i j : Fin m) (ne : i.val≠j.val) :
      read (List.ofFn z) (n+i) (n+j)=read (List.ofFn y) i j := by
    rcases lt_or_gt_of_ne ne with l|r
    · exact right i j l j.isLt
    · rw [symm (List.ofFn z) (n+i) (n+j), symm (List.ofFn y) i j,right j i r i.isLt]
  have cross (i : Fin n) (j : Fin m) : read (List.ofFn z) i (n+j)=false := by
    simpa [i.isLt] using mix i (n+j) (by omega) (by omega)
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      by_cases eq:i=j
      · subst j;simp [separate,adj]
      have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
      simp [separate,adj,joinV,Fin.ext_iff,ne,agree _ _ old i.isLt j.isLt ne]
    | inr j=>simp [separate,adj,joinV,cross]
  | inr i=>
    cases j with
    | inl j=>simp [separate,adj,joinV,symm (List.ofFn z) (n+i) j,cross]
    | inr j=>
      by_cases eq:i=j
      · subst j;simp [separate,adj]
      have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
      simp [separate,adj,joinV,Fin.ext_iff,ne,rpair i j ne]
end PEqualNP.Outside.L_meta_171444_aux.Encoding


namespace PEqualNP.Outside.L_meta_171444_aux.CenterGram
noncomputable section
open Finset
variable {V U I : Type} [Fintype I]

def form (A : V→V→ℝ) (v : I→V) (w : I→ℝ) : ℝ :=
  ∑ i, ∑ j, w i*w j*A (v i) (v j)

def psd (A : V→V→ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (v : I→V) (w : I→ℝ),0≤form A v w

structure Model (E : V→V→Prop) (t : ℝ) where
  entry : V→V→ℝ
  nonneg : 0≤t
  symm : ∀i j,entry i j=entry j i
  diag : ∀i,entry i i≤t-1
  edge : ∀i j,E i j → entry i j = -1
  pos : psd entry

def feasible (E : V→V→Prop) (t : ℝ) := Nonempty (Model E t)
def rank (E : V→V→Prop) := sInf {t : ℝ | feasible E t}

def pull {E : V→V→Prop} {F : U→U→Prop} {t : ℝ} (m : Model F t) (g : V→U)
    (h : ∀i j,E i j → F (g i) (g j)) : Model E t where
  entry i j := m.entry (g i) (g j)
  nonneg := m.nonneg
  symm i j := m.symm _ _
  diag i := m.diag _
  edge i j e := m.edge _ _ (h i j e)
  pos I _ v w := m.pos I (g ∘ v) w

def grow {E : V→V→Prop} {s t : ℝ} (m : Model E s) (h : s≤t) : Model E t :=
  { m with nonneg := m.nonneg.trans h, diag := fun i=>(m.diag i).trans (by linarith) }

theorem form_const (c : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun _ _=>c) v w=c*(∑i,w i)^2 := by
  simp only [form, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_linear {A : V→V→ℝ} (a b : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>a*A i j+b) v w=a*form A v w+b*(∑i,w i)^2 := by
  rw [←form_const b v w]
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem square_sum (w : I→ℝ) : (∑i,w i)^2 ≤ (Fintype.card I:ℝ)*∑i,(w i)^2 := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (s:=(Finset.univ : Finset I)) (f:=fun _=> (1:ℝ)) (g:=w)
  simpa using h

def unitColor {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z) (i j : V) : ℝ :=
  (if f i=f j then (Fintype.card Z:ℝ) else 0) - 1

theorem unitColor_pos {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z) : psd (unitColor f) := by
  classical
  intro I _ v w
  let u (z : Z) (i : I) := if f (v i)=z then w i else 0
  have sum (i : I) : ∑z,u z i=w i := by simp [u]
  have total : ∑z,∑i,u z i=∑i,w i := by rw [Finset.sum_comm]; simp [sum]
  have sq (i j : I) : ∑z,u z i*u z j = if f (v i)=f (v j) then w i*w j else 0 := by
    simp [u,ite_mul,Finset.sum_ite_eq',eq_comm]
  have expand : (∑z,(∑i,u z i)^2)=form (fun i j : V=>if f i=f j then 1 else 0) v w := by
    simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
    simp only [sq,form]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : f (v i)=f (v j)
    · simp [eq,mul_comm]
    · simp [eq,Ne.symm eq]
  have h:=square_sum (fun z=>∑i,u z i)
  rw [total,expand] at h
  have same : unitColor f = (fun i j=> (Fintype.card Z:ℝ)*(if f i=f j then 1 else 0)+(-1)) := by
    funext i j; unfold unitColor; split <;> simp [sub_eq_add_neg]
  rw [same,form_linear]
  linarith

theorem coloring {E : V→V→Prop} {Z : Type} [Fintype Z] [DecidableEq Z] (f : V→Z)
    (sep : ∀i j,E i j → f i≠f j) : feasible E (Fintype.card Z:ℝ) :=
  ⟨{entry:=unitColor f, nonneg:=by positivity, symm:=fun i j=>by simp [unitColor,eq_comm],
    diag:=fun i=>by simp [unitColor], edge:=fun i j h=>by simp [unitColor,sep i j h], pos:=unitColor_pos f}⟩

theorem clique {E : V→V→Prop} {t : ℝ} (m : Model E t) (v : I→V)
    (complete : ∀i j,i≠j → E (v i) (v j)) : (Fintype.card I:ℝ)≤t := by
  classical
  have h:=m.pos I v (fun _=>1)
  have sum (i : I) : (∑j,m.entry (v i) (v j)) ≤ t-Fintype.card I := by
    calc _ ≤ ∑j : I, ((if i=j then t else 0)-1) := by
              apply Finset.sum_le_sum
              intro j _
              by_cases eq : i=j
              · subst j;simpa using m.diag (v i)
              · simp [eq,m.edge _ _ (complete i j eq)]
         _ = _ := by simp [Finset.sum_sub_distrib]
  have z:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) =>sum i)
  simp only [form,one_mul] at h
  simp at z
  by_cases non : Fintype.card I=0
  · simpa [non] using m.nonneg
  · have p : (0:ℝ)<Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero non
    nlinarith


def pad (A : V→V→ℝ) : Option V→Option V→ℝ
| some i,some j=>A i j
| _,_=>0

theorem pad_pos {A : V→V→ℝ} (h : psd A) : psd (pad A) := by
  classical
  intro I _ v w
  by_cases hv : Nonempty V
  · let d:=Classical.choice hv
    let p i := (v i).getD d
    let a i := if (v i).isSome then w i else 0
    have z:=h I p a
    convert z using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases hi : v i <;> cases hj : v j <;> simp [pad,p,a,hi,hj]
  · have nv (i : I) : v i=none := by
      cases e : v i with
      | none => rfl
      | some a => exact (hv ⟨a⟩).elim
    simp [form,nv,pad]

theorem form_mix (A B : V→V→ℝ) (a b : ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>a*A i j+b*B i j) v w=a*form A v w+b*form B v w := by
  simp only [form,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_rankOne (b : V→ℝ) (v : I→V) (w : I→ℝ) :
    form (fun i j=>b i*b j) v w=(∑i,w i*b (v i))^2 := by
  simp only [form,pow_two,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def disj (E : V→V→Prop) (F : U→U→Prop) : V⊕U → V⊕U → Prop
| .inl i,.inl j=> E i j
| .inr i,.inr j=> F i j
| _,_=> False

def lp : V⊕U→Option V
| .inl i=>some i
| .inr _=>none
def rp : V⊕U→Option U
| .inr i=>some i
| .inl _=>none

def combine {E : V→V→Prop} {F : U→U→Prop} {t : ℝ} (m : Model E t) (n : Model F t) : Model (disj E F) t where
  entry x y:=pad m.entry (lp x) (lp y)+pad n.entry (rp x) (rp y)
  nonneg:=m.nonneg
  symm x y:=by cases x <;> cases y <;> simp [lp,rp,pad,m.symm,n.symm]
  diag x:=by cases x with
             | inl i=>simpa [lp,rp,pad] using m.diag i
             | inr i=>simpa [lp,rp,pad] using n.diag i
  edge x y e:=by cases x <;> cases y <;> simp_all [lp,rp,pad,disj,m.edge,n.edge]
  pos I _ v w:=by
    have h:=form_mix (fun i j=>pad m.entry (lp i) (lp j)) (fun i j=>pad n.entry (rp i) (rp j)) 1 1 v w
    simpa using (show 0≤form (fun i j=>1*pad m.entry (lp i) (lp j)+1*pad n.entry (rp i) (rp j)) v w from by
      rw [h]; simpa [form,Function.comp_def] using add_nonneg (pad_pos m.pos I (lp ∘ v) w) (pad_pos n.pos I (rp ∘ v) w))

def con (E : V→V→Prop) : Option V→Option V→Prop
| some i,some j=>E i j
| none,none=>False
| _,_=>True

def sign (t : ℝ) : Option V→ℝ
| none=>-t
| some _=>1

def extend {E : V→V→Prop} {t : ℝ} (m : Model E t) (ht : 0<t) : Model (con E) (t+1) where
  entry x y := (1+1/t)*pad m.entry x y +(1/t)*(sign t x*sign t y)
  nonneg := by linarith
  symm x y:=by cases x <;> cases y <;> simp [pad,sign,m.symm,mul_comm]
  diag x:=by
    cases x with
    | none => simp [pad,sign]; field_simp; nlinarith
    | some a =>
      simp only [pad,sign,mul_one,add_sub_cancel_right]
      calc _ ≤ (1+1/t)*(t-1)+1/t := by gcongr;exact m.diag a
           _ = t := by field_simp;ring
  edge x y h:=by
    cases x <;> cases y <;> simp_all [con,pad,sign,m.edge] <;> field_simp <;> ring
  pos I _ v w:=by
    rw [form_mix,form_rankOne]
    exact add_nonneg (mul_nonneg (by positivity) (pad_pos m.pos I v w)) (mul_nonneg (by positivity) (sq_nonneg _))

def push (v : I→V) (z : V) : Option I→V
| none=>z
| some i=>v i

theorem con_test {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v : I→V) (w : I→ℝ) (b : ℝ) :
    0≤form (fun i j=>m.entry (some i) (some j)) v w - 2*b*(∑i,w i)+b^2*m.entry none none := by
  have z:=m.pos (Option I) (push (some ∘ v) none) (push w b)
  have a (u : V) : m.entry (some u) none= -1 := m.edge _ _ trivial
  have c (u : V) : m.entry none (some u)= -1 := m.edge _ _ trivial
  simp only [form,Fintype.sum_option,push,Function.comp_apply,a,c,Finset.sum_add_distrib] at z ⊢
  simp only [mul_neg_one,Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul] at z
  linarith only [z]

theorem con_one {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v : V) : 2≤t := by
  have h:=con_test m (fun _ : Unit=>v) (fun _=>1) 1
  simp [form] at h
  linarith [m.diag (some v), m.diag none]

def restrictCon {E : V→V→Prop} {t : ℝ} (m : Model (con E) t) (v₀ : V) : Model E (t-1) where
  entry i j:=((t-1)/t)*m.entry (some i) (some j) + (-1/t)
  nonneg:=by linarith [con_one m v₀]
  symm i j:=by rw [m.symm (some i) (some j)]
  diag i:=by
    have tt:=con_one m v₀
    calc _ ≤ ((t-1)/t)*(t-1)+(-1/t) := by exact add_le_add_right (mul_le_mul_of_nonneg_left (m.diag _) (div_nonneg (by linarith) (by linarith))) _
         _ = t-1-1 := by field_simp;ring
  edge i j h:=by
    rw [m.edge _ _ (show con E (some i) (some j) from h)]
    have tt:=con_one m v₀
    field_simp
    ring
  pos I _ v w:=by
    let S:=∑i,w i
    let Q:=form (fun i j=>m.entry (some i) (some j)) v w
    have tt:=con_one m v₀
    have r : 0<t-1 := by linarith
    have h:=con_test m v w (S/(t-1))
    change 0≤Q-2*(S/(t-1))*S+(S/(t-1))^2*m.entry none none at h
    have m₂:=mul_le_mul_of_nonneg_left (m.diag none) (sq_nonneg (S/(t-1)))
    have z : S^2 ≤ (t-1)*Q := by
      have z' : 0≤Q-2*(S/(t-1))*S+(S/(t-1))^2*(t-1) := by linarith
      have simpl : Q-2*(S/(t-1))*S+(S/(t-1))^2*(t-1)=((t-1)*Q-S^2)/(t-1) := by
        field_simp [ne_of_gt r];ring
      rw [simpl] at z'
      exact sub_nonneg.mp (by simpa using (le_div_iff₀ r).mp z')
    rw [form_linear]
    change 0≤(t-1)/t*Q+(-1/t)*S^2
    rw [show (t-1)/t*Q+(-1/t)*S^2=((t-1)*Q-S^2)/t from by ring]
    exact div_nonneg (sub_nonneg.mpr z) (by linarith)



def Ready (E : V→V→Prop) := ∃ t,feasible E t

theorem rank_le_model {E : V→V→Prop} {t : ℝ} (m : feasible E t) : rank E≤t :=
  csInf_le ⟨0,fun _ ht=>ht.some.nonneg⟩ m

theorem rank_lower {E : V→V→Prop} (r : Ready E) {b : ℝ}
    (h : ∀t,feasible E t→b≤t) : b≤rank E :=
  le_csInf r h

theorem above {E : V→V→Prop} (r : Ready E) {t : ℝ} (h : rank E<t) : feasible E t := by
  by_contra no
  have low : t≤rank E := rank_lower r (fun u m=>by
    by_contra! less
    exact no ⟨grow m.some less.le⟩)
  linarith

theorem rank_map {E : V→V→Prop} {F : U→U→Prop} (r : Ready F)
    (f : V→U) (map : ∀i j,E i j→F (f i) (f j)) : rank E≤rank F :=
  rank_lower r (fun _ h=>rank_le_model ⟨pull h.some f map⟩)

theorem rank_disj {E : V→V→Prop} {F : U→U→Prop} (a : Ready E) (b : Ready F) :
    rank (disj E F)=max (rank E) (rank F) := by
  have build (t : ℝ) (h : max (rank E) (rank F)<t) : feasible (disj E F) t :=
    ⟨combine (above a ((le_max_left _ _).trans_lt h)).some (above b ((le_max_right _ _).trans_lt h)).some⟩
  have r : Ready (disj E F) := ⟨_,build _ (show max (rank E) (rank F)<max (rank E) (rank F)+1 by linarith)⟩
  apply le_antisymm
  · by_contra! no
    let t:=(rank (disj E F)+max (rank E) (rank F))/2
    have c : max (rank E) (rank F)<t := by dsimp [t]; linarith
    have l:=rank_le_model (build t c)
    dsimp [t] at l
    linarith
  · exact max_le (rank_map r Sum.inl (fun _ _ h=>h)) (rank_map r Sum.inr (fun _ _ h=>h))

theorem rank_con {E : V→V→Prop} (a : Ready E) (v : V)
    (positive : ∀t,feasible E t→0<t) : rank (con E)=rank E+1 := by
  have build (t) (h : feasible E t) : feasible (con E) (t+1) := ⟨extend h.some (positive t h)⟩
  have r : Ready (con E) := by obtain ⟨t,h⟩:=a; exact ⟨_,build t h⟩
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    exact rank_lower a (fun t h=>sub_le_iff_le_add.mpr (rank_le_model (build t h)))
  · apply rank_lower r
    intro t h
    have l:=rank_le_model (show feasible E (t-1) from ⟨restrictCon h.some v⟩)
    linarith

def RealLaws (A : (N : ℕ) → (Fin (N * (N - 1) / 2) → Bool) → ℝ) : Prop :=
  let edge : List Bool → ℕ → ℕ → Bool := fun l i j => l.getD (PEqualNP.UniformTemplate.pairIdx i j) false;
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool),
    (∀ K : Finset (Fin N), (∀ i ∈ K, ∀ j ∈ K, i ≠ j → edge (List.ofFn x) i j = true) →
      (K.card:ℝ) ≤ A N x) ∧
    (∀ (q : ℕ) (col : Fin N → Fin q), (∀ i j : Fin N, i ≠ j → edge (List.ofFn x) i j = true →
      col i ≠ col j) → A N x ≤ (q:ℝ))) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool) (π : Equiv.Perm (Fin N)),
    (∀ i j : Fin N, i ≠ j → edge (List.ofFn z) (π i) (π j) = edge (List.ofFn x) i j) →
      A N z = A N x) ∧
  (∀ (N : ℕ) (x z : Fin (N * (N - 1) / 2) → Bool),
    (∀ b, x b = true → z b = true) → A N x ≤ A N z) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = true) → A (N + 1) z = A N x + 1) ∧
  (∀ (N : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) (z : Fin ((N + 1) * (N + 1 - 1) / 2) → Bool), 1 ≤ N →
    (∀ i j : ℕ, i < j → j < N → edge (List.ofFn z) i j = edge (List.ofFn x) i j) →
    (∀ i : ℕ, i < N → edge (List.ofFn z) i N = false) → A (N + 1) z = A N x) ∧
  (∀ (N₁ N₂ : ℕ) (x : Fin (N₁ * (N₁ - 1) / 2) → Bool) (y : Fin (N₂ * (N₂ - 1) / 2) → Bool)
      (z : Fin ((N₁ + N₂) * (N₁ + N₂ - 1) / 2) → Bool),
    (∀ i j : ℕ, i < j → j < N₁ + N₂ → edge (List.ofFn z) i j =
      (if j < N₁ then edge (List.ofFn x) i j
        else if i < N₁ then false else edge (List.ofFn y) (i - N₁) (j - N₁))) →
    A (N₁ + N₂) z = max (A N₁ x) (A N₂ y))


theorem ready_congr {E : V→V→Prop} {F : U→U→Prop} (r : Ready F) (f : V→U)
    (h : ∀i j,E i j→F (f i) (f j)) : Ready E := by
  obtain ⟨t,m⟩:=r
  exact ⟨t,⟨pull m.some f h⟩⟩

theorem rank_iso {E : V→V→Prop} {F : U→U→Prop} (r : Ready F) (f : V→U) (g : U→V)
    (fg : ∀x,f (g x)=x) (h : ∀i j,E i j↔F (f i) (f j)) : rank E=rank F := by
  have go : ∀i j,E i j→F (f i) (f j) := fun i j=>(h i j).1
  apply le_antisymm (rank_map r f go)
  apply rank_map (ready_congr r f go) g
  intro i j hi
  exact (h _ _).2 (by simpa [fg] using hi)

open PEqualNP.Outside.L_meta_171444_aux.Encoding
def value (n : Nat) (x : Bits n) := rank (adj x)

theorem ready_board {n} (x : Bits n) : Ready (adj x) :=
  ⟨_,coloring (fun i=>i) (fun _ _ h=>h.1)⟩

theorem vertex_pos {E : V→V→Prop} (i : V) {t : ℝ} (m : feasible E t) : 0<t := by
  have h:=clique m.some (fun _ : Unit=>i) (by intro x y ne;exact (ne (Subsingleton.elim _ _)).elim)
  simp at h
  linarith

theorem real_laws : RealLaws value := by
  dsimp only [RealLaws]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n x
    constructor
    · intro K hk
      apply rank_lower (ready_board x)
      intro t ht
      have h:=clique ht.some (fun i : K=>i.val) (by
        intro i j ij
        have neq : i.val≠j.val := fun h=>ij (Subtype.ext h)
        exact ⟨neq,hk i.val i.property j.val j.property neq⟩)
      simpa using h
    · intro q c proper
      apply rank_le_model
      simpa using coloring c (fun i j (h : adj x i j)=>proper i j h.1 h.2)
  · intro n x z p h
    apply Eq.symm
    apply rank_iso (ready_board z) p p.symm p.apply_symm_apply
    intro i j
    by_cases ne : i=j
    · subst j;simp [adj]
    · have nz : p i≠p j := fun e=>ne (p.injective e)
      simp [adj,ne,nz,Encoding.read,h i j ne]
  · intro n x z sub
    exact rank_map (ready_board z) id (fun _ _ h=>Encoding.mono sub h)
  · intro n x z non old fresh
    let v : Fin n:=⟨0,by omega⟩
    have eq : rank (con (adj x))=value (n+1) z := by
      apply rank_iso (ready_board z) plusV minusV plus_minus
      intro i j
      have h:=cone_rel x z true old fresh i j
      cases i <;> cases j <;> simpa [con,apex] using h
    rw [←eq]
    exact rank_con (ready_board x) v (fun _=>vertex_pos v)
  · intro n x z non old fresh
    let v : Fin n:=⟨0,by omega⟩
    let E:=apex (adj x) false
    have eq : rank E=value (n+1) z := rank_iso (ready_board z) plusV minusV plus_minus (cone_rel x z false old fresh)
    have em : ∀i j,adj x i j → E (some i) (some j) := fun _ _ h=>h
    have down : ∀i j,E i j → adj x (i.getD v) (j.getD v) := by
      rintro (_|i) (_|j) e <;> simp_all [E,apex]
    rw [←eq]
    exact le_antisymm (rank_map (ready_board x) (fun i=>i.getD v) down)
      (rank_map (ready_congr (ready_board x) (fun i=>i.getD v) down) some em)
  · intro n m x y z mix
    have eq : rank (disj (adj x) (adj y))=value (n+m) z := by
      apply rank_iso (ready_board z) joinV splitV join_split
      intro i j
      have h:=union_rel x y z mix i j
      cases i <;> cases j <;> exact h
    rw [←eq]
    exact rank_disj (ready_board x) (ready_board y)

end
end PEqualNP.Outside.L_meta_171444_aux.CenterGram
