import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1705_aux

open Finset
open scoped Classical

noncomputable section

abbrev C := Fin 3
abbrev Wire (d m : ℕ) := Fin (d+m+1)
abbrev Word (α : Type) := α→C

def zero {α : Type} : Word α := fun _ => 0
def point {α : Type} [DecidableEq α] (j : α) (c : C) : Word α := fun i => if i=j then c else 0
def active {α : Type} [Fintype α] (x : Word α) : Finset α := univ.filter (fun i => x i≠0)
def changes {α : Type} [Fintype α] (x y : Word α) := univ.filter (fun i => x i≠y i)
def Adj {α : Type} [Fintype α] (x y : Word α) : Prop := (changes x y).card=1

instance adj_dec {α : Type} [Fintype α] (x y : Word α) : Decidable (Adj x y) := by
  unfold Adj
  infer_instance

lemma mem_act {α : Type} [Fintype α] {x : Word α} {j : α} : j∈active x ↔ x j≠0 := by
  simp [active]

lemma adj_iff {α : Type} [Fintype α] (x y : Word α) :
    Adj x y ↔ ∃ i, x i≠y i ∧ ∀ j, j≠i → x j=y j := by
  unfold Adj
  constructor
  · intro h
    obtain ⟨i,e⟩ := card_eq_one.mp h
    have hi : i∈changes x y := by rw [e]; simp
    refine ⟨i,(mem_filter.mp hi).2,fun j hj => ?_⟩
    by_contra hn
    have hh : j∈changes x y := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [e] at hh
    exact hj (mem_singleton.mp hh)
  · rintro ⟨i,hi,e⟩
    have eq : changes x y={i} := by
      ext j
      by_cases h : j=i
      · subst j; simp [changes,hi]
      · simp [changes,h,e j h]
    rw [eq,card_singleton]

lemma adj_swap {α : Type} [Fintype α] {x y : Word α} : Adj x y → Adj y x := by
  rw [adj_iff,adj_iff]
  rintro ⟨i,hi,h⟩
  exact ⟨i,Ne.symm hi,fun j hj=>(h j hj).symm⟩

lemma adj_at {α : Type} [Fintype α] {x y : Word α} {i : α} (h : Adj x y) (d : x i≠y i) :
    ∀ j,j≠i → x j=y j := by
  obtain ⟨j,_,hj⟩ := (adj_iff _ _).mp h
  have e : i=j := by by_contra hn; exact d (hj i hn)
  rwa [e]

def spread {α β : Type} (e : α ↪ β) (x : Word α) : Word β :=
  fun j => if h : ∃ i,e i=j then x (Classical.choose h) else 0

lemma spread_pos {α β : Type} (e : α ↪ β) (x : Word α) (i : α) : spread e x (e i)=x i := by
  have he : ∃ j,e j=e i := ⟨i,rfl⟩
  unfold spread
  rw [dif_pos he]
  exact congrArg x (e.injective (Classical.choose_spec he))

lemma spread_none {α β : Type} (e : α ↪ β) (x : Word α) {j : β}
    (h : ¬∃ i,e i=j) : spread e x j=0 := by unfold spread; rw [dif_neg h]

lemma spread_inj {α β : Type} (e : α ↪ β) : Function.Injective (spread e) := by
  intro x y h
  funext i
  simpa only [spread_pos] using congrFun h (e i)

lemma changes_spread {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (x y : Word α) :
    changes (spread e x) (spread e y) = (changes x y).map e := by
  ext j
  by_cases he : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := he
    simp [changes,spread_pos]
  · simp [changes,spread_none _ _ he,mem_map]
    intro i _ h
    exact he ⟨i,h⟩

lemma adj_spread {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (x y : Word α) :
    Adj (spread e x) (spread e y) ↔ Adj x y := by
  simp [Adj,changes_spread,card_map]

lemma active_spread {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (x : Word α) :
    active (spread e x) = (active x).map e := by
  ext j
  by_cases he : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := he
    simp [active,spread_pos]
  · simp [active,spread_none _ _ he,mem_map]
    intro i _ h
    exact he ⟨i,h⟩

lemma spread_zero {α β : Type} (e : α ↪ β) : spread e zero=zero := by
  funext j
  by_cases he : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := he
    rw [spread_pos]
    rfl
  · rw [spread_none _ _ he]
    rfl

lemma spread_point {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ↪ β) (i : α) (a : C) :
    spread e (point i a)=point (e i) a := by
  funext j
  by_cases he : ∃ q,e q=j
  · obtain ⟨q,rfl⟩ := he
    rw [spread_pos]
    simp [point,e.injective.eq_iff]
  · rw [spread_none _ _ he]
    have h : j≠e i := fun e => he ⟨i,e.symm⟩
    simp [point,h]

def digit (i : Bool) : C := if i then 2 else 1
def colorBit (i : Bool) : C := if i then 1 else 2
def unitColor (v i : Bool) : C := if i then colorBit (!v) else colorBit v

lemma goodBase : ∀ i : Bool, digit i≠0 := by decide
lemma digit_inj : Function.Injective digit := by intro i j; cases i <;> cases j <;> decide
lemma goodUnit : ∀ (v i : Bool), unitColor v i≠0 := by decide
lemma unit_inj (v : Bool) : Function.Injective (unitColor v) := by
  cases v <;> intro i j <;> cases i <;> cases j <;> decide
lemma color_inv : ∀ c : C, c≠0 → colorBit (decide (c=1))=c := by decide
lemma color_read : ∀ b : Bool, decide (colorBit b=1) = b := by decide
lemma opposite : ∀ a b : C, a≠0 → b≠0 → a≠b → b=colorBit (!(decide (a=1))) := by decide

abbrev Base (α : Type) := Unit ⊕ (α×Bool)
abbrev Local (k r : ℕ) := Base (Fin k) ⊕ Fin r

def baseWord {α : Type} [DecidableEq α] : Base α→Word α
  | .inl _ => zero
  | .inr (i,b) => point i (digit b)

def geom {k r : ℕ} (s : Fin r → Word (Fin k)) : Local k r → Word (Fin k)
  | .inl b => baseWord b
  | .inr i => s i

def localColor {k r : ℕ} (bits : Fin k→Bool) (values : Fin r→C) : Local k r → C
  | .inl (.inl _) => 0
  | .inl (.inr (i,b)) => unitColor (bits i) b
  | .inr i => values i

def localOK {k r : ℕ} (s : Fin r→Word (Fin k)) (permit : Fin r→C→Bool)
    (bits : Fin k→Bool) (values : Fin r→C) : Prop :=
  (∀ i, permit i (values i)=true) ∧
  ∀ u v, Adj (geom s u) (geom s v) → localColor bits values u ≠ localColor bits values v

instance localOK_dec {k r : ℕ} (s : Fin r→Word (Fin k)) (permit : Fin r→C→Bool)
    (bits : Fin k→Bool) (values : Fin r→C) : Decidable (localOK s permit bits values) := by
  unfold localOK
  infer_instance

def nandPos : Fin 6→Word (Fin 3) :=
  ![![0,1,1],![0,2,1],![1,0,1],![1,1,1],![1,2,1],![2,0,1]]

def nandList (p : Fin 6) (z : C) : Bool :=
  if p=0 ∨ p=2 then decide (z≠1) else if p=3 then decide (z≠0) else true

def nandValues (a b : Bool) : Fin 6→C :=
  if a then (if b then ![0,1,0,1,2,1] else ![0,2,2,1,0,0])
  else (if b then ![2,0,0,1,2,2] else ![0,2,0,2,1,2])

def notPos : Fin 2→Word (Fin 2) := ![![1,1],![2,1]]
def notList (p : Fin 2) (z : C) : Bool := if p=0 then decide (z=0) else true
def notValues (a : Bool) : Fin 2→C := ![0,colorBit a]

set_option maxHeartbeats 12000000 in
lemma nand_local (a b c : Bool) :
    ∀ R : Fin 6→C, localOK nandPos nandList ![a,b,c] R ↔
      c=(!(a&&b)) ∧ R=nandValues a b := by
  cases a <;> cases b <;> cases c <;> decide +kernel

lemma not_local (a b : Bool) :
    ∀ R : Fin 2→C, localOK notPos notList ![a,b] R ↔ b=(!a) ∧ R=notValues a := by
  cases a <;> cases b <;> decide +kernel

lemma nand_code_inj : Function.Injective nandPos := by decide +kernel
lemma not_code_inj : Function.Injective notPos := by decide +kernel

lemma nand_shape : ∀ r, nandPos r 2=1 ∧ 2≤(active (nandPos r)).card ∧ (active (nandPos r)).card≤3 := by decide
lemma not_shape : ∀ r, notPos r 1=1 ∧ (active (notPos r)).card=2 := by decide

lemma nand_pair_policy : ∀ r, (active (nandPos r)).card=2 →
    (∀ j,nandPos r j≠2) → ∀ a b, nandValues a b r≠1 := by decide

lemma not_pair_policy : ∀ r, (∀ j,notPos r j≠2) → ∀ a, notValues a r≠1 := by decide

lemma triple_cases : ∀ r, 3≤(active (nandPos r)).card → r=3 ∨ r=4 := by decide
lemma main_ab : ∀ a b : Bool, (a=true ∧ b=true) → nandValues a b 3=1 := by decide
lemma main_nonzero : ∀ a b : Bool, nandValues a b 3≠0 := by decide

lemma act_zero {α : Type} [Fintype α] : active (zero : Word α)=∅ := by ext j; simp [active,zero]

lemma act_point {α : Type} [Fintype α] [DecidableEq α] (i : α) (c : C) (hc : c≠0) :
    active (point i c)={i} := by
  ext j
  by_cases he : j=i <;> simp [point,mem_act,he,hc]

lemma base_card {α : Type} [Fintype α] [DecidableEq α] (v : Base α) : (active (baseWord v)).card≤1 := by
  rcases v with _ | ⟨j,b⟩
  · simp [baseWord,act_zero]
  · simp [baseWord,act_point,goodBase]

lemma base_proper {α : Type} [Fintype α] [DecidableEq α] (bits : α→Bool)
    (p q : Base α) (h : Adj (baseWord p) (baseWord q)) :
    (Sum.elim (fun _ : Unit => (0:C)) (fun v : α×Bool => unitColor (bits v.1) v.2) p) ≠
    (Sum.elim (fun _ : Unit => (0:C)) (fun v : α×Bool => unitColor (bits v.1) v.2) q) := by
  rcases p with _ | ⟨i,b⟩ <;> rcases q with _ | ⟨j,c⟩
  · have H := (adj_iff _ _).mp h
    obtain ⟨_,hn,_⟩ := H
    exact (hn rfl).elim
  · exact (goodUnit _ _).symm
  · exact goodUnit _ _
  · by_cases he : i=j
    · subst j
      have hn : b≠c := by
        intro eq
        subst c
        obtain ⟨_,hh,_⟩ := (adj_iff _ _).mp h
        exact hh rfl
      exact fun e => hn (unit_inj _ e)
    · have d : (point i (digit b)) i≠(point j (digit c)) i := by simp [point,he,goodBase]
      have e := adj_at h d j (Ne.symm he)
      have f : (point i (digit b)) j≠(point j (digit c)) j := by
        simp [point,show j≠i from Ne.symm he,Ne.symm (goodBase c)]
      exact (f e).elim

def last {d m : ℕ} (i : Fin m) : Wire d m := (i.natAdd d).succ
def inp {d m : ℕ} (i : Fin d) : Wire d m := (i.castAdd m).succ

lemma last_strict {d m : ℕ} : StrictMono (last (d:=d) (m:=m)) := by
  intro i j h
  change d+i.val+1 < d+j.val+1
  exact Nat.add_lt_add_right (Nat.add_lt_add_left h d) 1

structure Program (d m : ℕ) where
  a : Fin m→Wire d m
  b : Fin m→Wire d m
  lt : ∀ i, a i < last i ∧ b i < last i

def lo {d m : ℕ} (P : Program d m) (i : Fin m) := min (P.a i) (P.b i)
def hi {d m : ℕ} (P : Program d m) (i : Fin m) := max (P.a i) (P.b i)

lemma hi_lt {d m : ℕ} (P : Program d m) (i : Fin m) : hi P i < last i :=
  max_lt_iff.mpr (P.lt i)

lemma lo_lt {d m : ℕ} (P : Program d m) (i : Fin m) : lo P i < last i :=
  (min_le_left _ _).trans_lt (P.lt i).1

lemma lo_hi {d m : ℕ} (P : Program d m) (i : Fin m) (h : P.a i≠P.b i) :
    lo P i < hi P i := by
  rcases lt_or_gt_of_ne h with h | h <;> simpa [lo,hi,min_def,max_def,h,h.le,not_le_of_gt h]

def frameN {d m : ℕ} (P : Program d m) (i : Fin m) (he : P.a i≠P.b i) : Fin 3 ↪ Wire d m := by
  let e : Fin 3→Wire d m := ![lo P i,hi P i,last i]
  have h₁ := lo_hi P i he
  have h₂ := hi_lt P i
  have h₃ := lo_lt P i
  refine ⟨e,?_⟩
  intro a b h
  have H : ∀ b : Fin 3,b=0 ∨ b=1 ∨ b=2 := by decide
  rcases H a with rfl | rfl | rfl <;> rcases H b with rfl | rfl | rfl <;> try rfl
  · exact (h₁.ne h).elim
  · exact (h₃.ne h).elim
  · exact (h₁.ne h.symm).elim
  · exact (h₂.ne h).elim
  · exact (h₃.ne h.symm).elim
  · exact (h₂.ne h.symm).elim

def frameS {d m : ℕ} (P : Program d m) (i : Fin m) : Fin 2 ↪ Wire d m := by
  let e : Fin 2→Wire d m := ![P.a i,last i]
  have h₁ := (P.lt i).1
  refine ⟨e,?_⟩
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  · exact (h₁.ne h).elim
  · exact (h₁.ne h.symm).elim

lemma frameN0 {d m : ℕ} (P : Program d m) (i : Fin m) (h) : frameN P i h 0=lo P i := rfl
lemma frameN1 {d m : ℕ} (P : Program d m) (i : Fin m) (h) : frameN P i h 1=hi P i := rfl
lemma frameN2 {d m : ℕ} (P : Program d m) (i : Fin m) (h) : frameN P i h 2=last i := rfl
lemma frameS0 {d m : ℕ} (P : Program d m) (i : Fin m) : frameS P i 0=P.a i := rfl
lemma frameS1 {d m : ℕ} (P : Program d m) (i : Fin m) : frameS P i 1=last i := rfl

lemma value_and {d m : ℕ} (P : Program d m) (i : Fin m) (u : Wire d m→Bool) :
    (u (lo P i) && u (hi P i)) = (u (P.a i) && u (P.b i)) := by
  rcases le_total (P.a i) (P.b i) with h | h
  · rw [lo,hi,min_eq_left h,max_eq_right h]
  · rw [lo,hi,min_eq_right h,max_eq_left h,Bool.and_comm]

def aliases (r : Fin 6) : Fin 2 := if r=1 then 1 else 0
def asSix (r : Fin 2) : Fin 6 := r.castLE (by decide)
lemma alias_inv (r : Fin 2) : aliases (asSix r)=r := by fin_cases r <;> decide

def site {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) : Word (Wire d m) :=
  if h : P.a i=P.b i then spread (frameS P i) (notPos (aliases r))
  else spread (frameN P i h) (nandPos r)

def siteValue {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (i : Fin m) (r : Fin 6) : C :=
  if P.a i=P.b i then notValues (u (P.a i)) (aliases r)
  else nandValues (u (lo P i)) (u (hi P i)) r

lemma site_N {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) (h : P.a i≠P.b i) :
    site P i r=spread (frameN P i h) (nandPos r) := by unfold site; rw [dif_neg h]

lemma site_S {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) (h : P.a i=P.b i) :
    site P i r=spread (frameS P i) (notPos (aliases r)) := by unfold site; rw [dif_pos h]

lemma siteValue_N {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (i : Fin m) (r : Fin 6) (h : P.a i≠P.b i) :
    siteValue P u i r=nandValues (u (lo P i)) (u (hi P i)) r := by simp [siteValue,h]

lemma siteValue_S {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (i : Fin m) (r : Fin 6) (h : P.a i=P.b i) :
    siteValue P u i r=notValues (u (P.a i)) (aliases r) := by simp [siteValue,h]

lemma site_high {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) :
    site P i r (last i)=1 := by
  by_cases h : P.a i=P.b i
  · rw [site_S P i r h,←frameS1 P i,spread_pos]
    exact (not_shape _).1
  · rw [site_N P i r h,←frameN2 P i h,spread_pos]
    exact (nand_shape _).1

lemma site_le {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) :
    ∀ j∈active (site P i r),j≤last i := by
  intro j hj
  by_cases h : P.a i=P.b i
  · rw [site_S P i r h,active_spread] at hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hj
    fin_cases u
    · exact (P.lt i).1.le
    · exact le_rfl
  · rw [site_N P i r h,active_spread] at hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hj
    fin_cases u
    · exact (lo_lt P i).le
    · exact (hi_lt P i).le
    · exact le_rfl

lemma site_size {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) :
    let X := active (site P i r)
    2≤X.card ∧ X.card≤3 := by
  dsimp only
  by_cases h : P.a i=P.b i
  · rw [site_S P i r h,active_spread,card_map,(not_shape _).2]
    decide
  · rw [site_N P i r h,active_spread,card_map]
    exact (nand_shape _).2

lemma no_site_outside {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6)
    (j : Wire d m) (h : last i < j) : site P i r j=0 := by
  by_contra e
  exact not_le_of_gt h (site_le P i r j (mem_act.mpr e))

lemma frameN_le {d m : ℕ} (P : Program d m) (i : Fin m) (h : P.a i≠P.b i)
    (b : Fin 3) (e : b≠2) : frameN P i h b≤hi P i := by
  fin_cases b
  · exact min_le_max
  · exact le_rfl
  · exact (e rfl).elim

abbrev Desc (d m : ℕ) := Base (Wire d m) ⊕ (Fin m×Fin 6)

def vertex {d m : ℕ} (P : Program d m) : Desc d m→Word (Wire d m)
  | .inl b => baseWord b
  | .inr r => site P r.1 r.2

def descColor {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) : Desc d m→C
  | .inl (.inl _) => 0
  | .inl (.inr (i,b)) => unitColor (u i) b
  | .inr r => siteValue P u r.1 r.2

def frameLoc {k r : ℕ} {d m : ℕ} (e : Fin k ↪ Wire d m) (i : Fin m) (sel : Fin r→Fin 6) :
    Local k r→Desc d m
  | .inl (.inl _) => .inl (.inl ())
  | .inl (.inr (a,b)) => .inl (.inr (e a,b))
  | .inr p => .inr (i,sel p)

lemma vertex_frame {k r d m : ℕ} (P : Program d m) (e : Fin k ↪ Wire d m) (i : Fin m)
    (f : Fin r→Fin 6) (T : Fin r→Word (Fin k))
    (site_eq : ∀ p, site P i (f p)=spread e (T p)) (p : Local k r) :
    vertex P (frameLoc e i f p)=spread e (geom T p) := by
  rcases p with (_|⟨a,b⟩) | r
  · exact (spread_zero e).symm
  · exact (spread_point e a (digit b)).symm
  · exact site_eq r

lemma color_frame {k r d m : ℕ} (P : Program d m) (e : Fin k ↪ Wire d m) (i : Fin m)
    (s : Fin r→Fin 6) (u : Wire d m→Bool) (p : Local k r) :
    descColor P u (frameLoc e i s p)=
      localColor (u ∘ e) (fun r => siteValue P u i (s r)) p := by
  rcases p with (_|⟨a,b⟩) | r <;> rfl

lemma frame_base {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α↪β) (x : Word α) (h : 2 ≤ (active (spread e x)).card)
    (v : Base β) (adj : Adj (baseWord v) (spread e x)) :
    ∃ w : Base α, v = w.map id (Prod.map e id) := by
  rcases v with unit | ⟨j,b⟩
  · exact ⟨.inl unit,rfl⟩
  · by_cases he : ∃ i,e i=j
    · obtain ⟨i,rfl⟩ := he
      exact ⟨.inr (i,b),rfl⟩
    · have h0 := spread_none e x he
      have ne : (point j (digit b)) j≠spread e x j := by simp [point,h0,goodBase]
      have H := adj_at adj ne
      have Z : active (spread e x)=∅ := by
        ext i
        by_cases hj : i=j
        · subst i; simp [mem_act,h0]
        · have eq : spread e x i=0 := by
            simpa [baseWord,point,hj] using (H i hj).symm
          simp [mem_act,eq]
      rw [Z,card_empty] at h
      omega

def validGate {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) :=
  ∀ i,u (last i)=(!(u (P.a i)&&u (P.b i)))

lemma local_correct_N {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (V : validGate P u)
    (i : Fin m) (h : P.a i≠P.b i) :
    localOK nandPos nandList (u ∘ frameN P i h) (fun r => siteValue P u i r) := by
  have eq : (u ∘ frameN P i h) = ![u (lo P i),u (hi P i),u (last i)] := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  apply (nand_local _ _ _ _).mpr
  refine ⟨?_,funext (fun r => siteValue_N P u i r h)⟩
  rw [value_and]
  exact V i

lemma local_correct_S {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (V : validGate P u)
    (i : Fin m) (h : P.a i=P.b i) :
    localOK notPos notList (u ∘ frameS P i) (fun r => siteValue P u i (asSix r)) := by
  have eq : (u ∘ frameS P i) = ![u (P.a i),u (last i)] := by funext j; fin_cases j <;> rfl
  rw [eq]
  apply (not_local _ _ _).mpr
  refine ⟨?_,funext (fun r => (siteValue_S P u i (asSix r) h).trans (by rw [alias_inv]))⟩
  simpa [←h] using V i

lemma lift_good {k r d m : ℕ} (P : Program d m) (e : Fin k ↪ Wire d m) (i : Fin m)
    (f : Fin r→Fin 6) (T : Fin r→Word (Fin k)) (L : Fin r→C→Bool)
    (site_eq : ∀ p, site P i (f p)=spread e (T p)) (u : Wire d m→Bool)
    (H : localOK T L (u ∘ e) (fun r => siteValue P u i (f r))) (p q : Local k r) :
    Adj (vertex P (frameLoc e i f p)) (vertex P (frameLoc e i f q)) →
      descColor P u (frameLoc e i f p) ≠ descColor P u (frameLoc e i f q) := by
  simp only [vertex_frame P e i f T site_eq,adj_spread,color_frame]
  exact H.2 _ _

lemma alias_eq {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) (h : P.a i=P.b i) (u : Wire d m→Bool) :
    site P i r=site P i (asSix (aliases r)) ∧ siteValue P u i r=siteValue P u i (asSix (aliases r)) := by
  simp [site_S P i _ h,siteValue_S P u i _ h,alias_inv]

def baseLift {k d m : ℕ} (e : Fin k↪Wire d m) : Base (Fin k)→Base (Wire d m) :=
  Sum.map id (Prod.map e id)

lemma local_base_good {k r d m : ℕ} (P : Program d m) (e : Fin k ↪ Wire d m) (i : Fin m)
    (f : Fin r→Fin 6) (T : Fin r→Word (Fin k)) (L : Fin r→C→Bool)
    (eq : ∀ p, site P i (f p)=spread e (T p)) (u : Wire d m→Bool)
    (H : localOK T L (u ∘ e) (fun r => siteValue P u i (f r))) (p : Base (Wire d m)) (q : Fin r) :
    Adj (vertex P (.inl p)) (site P i (f q)) →
      descColor P u (.inl p) ≠ siteValue P u i (f q) := by
  intro ha
  change Adj (baseWord p) (site P i (f q)) at ha
  have ha' : Adj (baseWord p) (spread e (T q)) := by simpa only [eq] using ha
  have bound : 2 ≤ (active (spread e (T q))).card := by rw [←eq]; exact (site_size P i (f q)).1
  obtain ⟨p',hp⟩ := frame_base e (T q) bound p ha'
  subst p
  have ee : frameLoc e i f (.inl p') = .inl (baseLift e p') := by
    rcases p' with _ | ⟨a,b⟩ <;> rfl
  have h := lift_good P e i f T L eq u H (.inl p') (.inr q)
  rw [ee] at h
  exact h ha

lemma cross_pair_low {d m : ℕ} (P : Program d m) (u : Wire d m→Bool)
    (i j : Fin m) (hij : i<j) (r s : Fin 6)
    (AD : Adj (site P i r) (site P j s)) :
    (active (site P i r)).card=2 ∧ (∀ a,site P i r a≠2) ∧
      site P j s (last i)=1 ∧ 3≤(active (site P j s)).card := by
  let x := site P i r
  let y := site P j s
  have e : x (last j)=0 := no_site_outside P i r _ (last_strict hij)
  have y1 : y (last j)=1 := site_high _ _ _
  have ne : x (last j)≠y (last j) := by rw [e,y1]; decide
  have eq : ∀ a, a≠last j → x a=y a := adj_at AD ne
  have act : active y=insert (last j) (active x) := by
    ext a
    by_cases ha : a=last j
    · rw [ha]
      simp [mem_act,y1]
    · simp [mem_act,ha,eq a ha]
  have len : (active y).card=(active x).card+1 := by
    have hn : last j∉active x := by intro h; exact (mem_act.mp h) e
    rw [act,card_insert_of_notMem hn]
  have h₁ := (site_size P i r).1
  have h₂ := (site_size P j s).2
  change 2≤(active x).card at h₁
  change (active y).card≤3 at h₂
  change (active x).card=2 ∧ (∀ a,x a≠2) ∧ y (last i)=1 ∧ 3≤(active y).card
  refine ⟨by omega,?_,?_,by omega⟩
  · intro a
    by_cases h : a=last j
    · rw [h,e]; decide
    · have ha : x a=y a := eq a h
      rw [ha]
      by_cases G : P.a j=P.b j
      · have h := (not_shape (aliases s)).2
        have E : (active y).card=2 := by
          change (active (site P j s)).card=2
          rw [site_S P j s G,active_spread,card_map,h]
        omega
      · have H : 3≤(active (nandPos s)).card := by
          have E : (active y).card=(active (nandPos s)).card := by
            change (active (site P j s)).card=_
            rw [site_N P j s G,active_spread,card_map]
          omega
        rcases triple_cases s H with hs | hs
        · subst s
          change site P j 3 a≠2
          rw [site_N P j 3 G]
          by_cases hk : ∃ b,frameN P j G b=a
          · obtain ⟨b,rfl⟩ := hk
            rw [spread_pos]
            fin_cases b <;> decide
          · rw [spread_none _ _ hk]
            decide
        · subst s
          have hk : x (hi P j)=2 := by
            rw [eq (hi P j) (hi_lt P j).ne]
            change site P j 4 (hi P j)=2
            rw [site_N P j 4 G,←frameN1 P j G,spread_pos]
            rfl
          have H0 : hi P j≤last i := site_le P i r _ (mem_act.mpr (by change x (hi P j)≠0; rw [hk]; decide))
          have H1 : last i≤hi P j := by
            have mk : y (last i)=1 := (eq (last i) (last_strict hij).ne).symm.trans (site_high _ _ _)
            by_contra! h
            have ni : ¬∃ b,frameN P j G b=last i := by
              rintro ⟨b,hb⟩
              by_cases B : b=2
              · subst b
                exact (last_strict hij).ne hb.symm
              · exact not_le_of_gt h (hb ▸ frameN_le P j G b B)
            have E : y (last i)=0 := by
              change site P j 4 (last i)=0
              rw [site_N P j 4 G,spread_none _ _ ni]
            rw [mk] at E
            contradiction
          have E : hi P j=last i := le_antisymm H0 H1
          rw [E] at hk
          change site P i r (last i)=2 at hk
          rw [site_high] at hk
          contradiction
  · exact (eq (last i) (last_strict hij).ne).symm.trans (site_high _ _ _)

lemma early_not_one {d m : ℕ} (P : Program d m) (u : Wire d m→Bool)
    (i : Fin m) (r : Fin 6) (sz : (active (site P i r)).card=2)
    (H : ∀ a,site P i r a≠2) : siteValue P u i r≠1 := by
  by_cases h : P.a i=P.b i
  · rw [siteValue_S P u i r h]
    apply not_pair_policy
    intro a
    have e := H (frameS P i a)
    rwa [site_S P i r h,spread_pos] at e
  · rw [siteValue_N P u i r h]
    apply nand_pair_policy
    · rwa [site_N P i r h,active_spread,card_map] at sz
    · intro a
      have e := H (frameN P i h a)
      rwa [site_N P i r h,spread_pos] at e

lemma cross_lower {d m : ℕ} (P : Program d m) (i j : Fin m) (hij : i<j) (r s : Fin 6)
    (AD : Adj (site P i r) (site P j s)) :
    ∃ ne : P.a j≠P.b j, s=3 ∧ last i=hi P j ∧
      (site P i r (lo P j)=1) := by
  obtain ⟨_,plain,atI,large⟩ := cross_pair_low P (fun _=>false) i j hij r s AD
  have ne : P.a j≠P.b j := by
    intro h
    rw [site_S P j s h,active_spread,card_map,(not_shape _).2] at large
    omega
  have e : site P i r (last j)=0 := no_site_outside P i r _ (last_strict hij)
  have nh : site P i r (last j)≠site P j s (last j) := by rw [e,site_high]; decide
  have eq := adj_at AD nh
  have H : 3≤(active (nandPos s)).card := by rwa [site_N P j s ne,active_spread,card_map] at large
  have no4 : s≠4 := by
    intro hs
    subst s
    have h := plain (hi P j)
    rw [eq _ (hi_lt P j).ne,site_N P j 4 ne,←frameN1 P j ne,spread_pos] at h
    exact h rfl
  have se : s=3 := (triple_cases s H).resolve_right no4
  subst s
  have hL : site P i r (lo P j)=1 := by
    rw [eq _ (lo_lt P j).ne,site_N P j 3 ne,←frameN0 P j ne,spread_pos]
    rfl
  have hH : site P i r (hi P j)=1 := by
    rw [eq _ (hi_lt P j).ne,site_N P j 3 ne,←frameN1 P j ne,spread_pos]
    rfl
  have hHi : hi P j≤last i := site_le P i r _ (mem_act.mpr (by rw [hH]; decide))
  have hIH : last i≤hi P j := by
    by_contra! h
    have non : ¬∃ a,frameN P j ne a=last i := by
      rintro ⟨a,e⟩
      by_cases A : a=2
      · subst a
        exact (last_strict hij).ne e.symm
      · exact not_le_of_gt h (e ▸ frameN_le P j ne a A)
    rw [site_N P j 3 ne,spread_none _ _ non] at atI
    contradiction
  exact ⟨ne,rfl,le_antisymm hIH hHi,hL⟩

lemma plain_pair {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (i : Fin m) (r : Fin 6)
    (j : Wire d m) (h : j<last i) (e : site P i r j=1)
    (p : (active (site P i r)).card=2) (q : ∀ a,site P i r a≠2) :
    siteValue P u i r=0 ∨ u j=true := by
  have HN : ∀ r : Fin 6, (active (nandPos r)).card=2 → (∀ j,nandPos r j≠2) →
      ∀ j : Fin 3, j≠2 → nandPos r j=1 →
      ∀ a b : Bool, nandValues a b r=0 ∨ (![a,b,true] : Fin 3→Bool) j=true := by decide
  have HS : ∀ r : Fin 2, (∀ j,notPos r j≠2) → ∀ a : Bool, notValues a r=0 := by decide
  by_cases he : P.a i=P.b i
  · left
    rw [siteValue_S P u i r he]
    apply HS
    intro k
    have eq := q (frameS P i k)
    rwa [site_S P i r he,spread_pos] at eq
  · have jIn : ∃ a,frameN P i he a=j := by
      by_contra hn
      rw [site_N P i r he,spread_none _ _ hn] at e
      exact (by decide : (0:C)≠1) e
    obtain ⟨z,rfl⟩ := jIn
    have z2 : z≠2 := fun hz => (by subst z; exact (lt_irrefl _ h))
    rw [siteValue_N P u i r he]
    have H := HN r (by rwa [site_N P i r he,active_spread,card_map] at p)
      (fun k => by have e := q (frameN P i he k); rwa [site_N P i r he,spread_pos] at e)
      z z2 (by rwa [site_N P i r he,spread_pos] at e) (u (lo P i)) (u (hi P i))
    fin_cases z <;> (first | exact H | exact (z2 rfl).elim)

lemma cross_color {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (i j : Fin m) (hij : i<j)
    (r s : Fin 6) (V : validGate P u) (AD : Adj (site P i r) (site P j s)) :
    siteValue P u i r≠siteValue P u j s := by
  obtain ⟨sz,plain,_,_⟩ := cross_pair_low P u i j hij r s AD
  obtain ⟨ne,hs,he,hl⟩ := cross_lower P i j hij r s AD
  subst s
  rw [siteValue_N P u j 3 ne]
  by_cases h0 : siteValue P u i r=0
  · rw [h0]
    exact (main_nonzero _ _).symm
  · have low : lo P j<last i := he.symm ▸ lo_hi P j ne
    have B := (plain_pair P u i r (lo P j) low hl sz plain).resolve_left h0
    have hiL : u (last i)=true := by
      by_cases h : P.a i=P.b i
      · have E : ∀ p : Fin 2, (∀ j,notPos p j≠2) → ∀ a : Bool, notValues a p=0 := by decide
        have ep : ∀ j, notPos (aliases r) j≠2 := by
          intro q
          have hh := plain (frameS P i q)
          rwa [site_S P i r h,spread_pos] at hh
        exact (h0 ((siteValue_S _ _ _ _ h).trans (E _ ep _))).elim
      · have E : ∀ p : Fin 6, (active (nandPos p)).card=2 →
            (∀ j,nandPos p j≠2) → ∀ a b : Bool, nandValues a b p≠0 → (!(a&&b))=true := by decide
        have sz' : (active (nandPos r)).card=2 := by rwa [site_N P i r h,active_spread,card_map] at sz
        have ep : ∀ j, nandPos r j≠2 := by
          intro q
          have hh := plain (frameN P i h q)
          rwa [site_N P i r h,spread_pos] at hh
        have value := E r sz' ep (u (lo P i)) (u (hi P i)) (by rwa [siteValue_N _ _ _ _ h] at h0)
        rw [value_and] at value
        exact (V i).trans value
    have H := main_ab (u (lo P j)) (u (hi P j)) ⟨B,by rwa [←he]⟩
    rw [H]
    exact early_not_one P u i r sz plain

lemma desc_equal {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (p q : Desc d m)
    (he : vertex P p=vertex P q) : descColor P u p=descColor P u q := by
  rcases p with p | ⟨i,r⟩ <;> rcases q with q | ⟨j,s⟩
  · have hbase : Function.Injective (baseWord : Base (Wire d m) → Word (Wire d m)) := by
      rintro (_|⟨i,b⟩) (_|⟨j,c⟩) e
      · rfl
      · have h := congrFun e j
        change 0=point j (digit c) j at h
        simp only [point,if_true] at h
        exact (goodBase c h.symm).elim
      · have h := congrFun e i
        change point i (digit b) i=0 at h
        simp only [point,if_true] at h
        exact (goodBase b h).elim
      · have h := congrArg active e
        change active (point i (digit b))=active (point j (digit c)) at h
        rw [act_point _ _ (goodBase b),act_point _ _ (goodBase c)] at h
        have h' : i=j := by simpa using h
        subst j
        have h := congrFun e i
        change point i (digit b) i=point i (digit c) i at h
        simp only [point,if_true] at h
        rw [digit_inj h]
    rw [hbase he]
  · have l := base_card p
    have r := (site_size P j s).1
    change baseWord p=site P j s at he
    rw [he] at l
    omega
  · have l := (site_size P i r).1
    have u := base_card q
    change site P i r=baseWord q at he
    rw [he] at l
    omega
  · change site P i r=site P j s at he
    have e : i=j := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have H := congrFun he (last j)
        rw [no_site_outside P i r _ (last_strict h),site_high] at H
        contradiction
      · have H := congrFun he (last i)
        rw [no_site_outside P j s _ (last_strict h),site_high] at H
        contradiction
    subst j
    change siteValue P u i r=siteValue P u i s
    by_cases h : P.a i=P.b i
    · rw [site_S P i r h,site_S P i s h] at he
      have eq := not_code_inj (spread_inj _ he)
      rw [siteValue_S P u i r h,siteValue_S P u i s h]
      rw [eq]
    · rw [site_N P i r h,site_N P i s h] at he
      rw [nand_code_inj (spread_inj _ he)]

lemma desc_adj {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (V : validGate P u)
    (p q : Desc d m) (he : Adj (vertex P p) (vertex P q)) :
    descColor P u p≠descColor P u q := by
  have left (p : Base (Wire d m)) (i : Fin m) (r : Fin 6)
      (he : Adj (vertex P (.inl p)) (site P i r)) :
      descColor P u (.inl p)≠siteValue P u i r := by
    by_cases h : P.a i=P.b i
    · have eq := alias_eq P i r h u
      rw [eq.2]
      rw [eq.1] at he
      exact local_base_good P (frameS P i) i asSix notPos notList
        (fun v => by rw [site_S P i _ h,alias_inv]) u (local_correct_S P u V i h) p (aliases r) he
    · exact local_base_good P (frameN P i h) i id nandPos nandList
        (fun v => site_N P i v h) u (local_correct_N P u V i h) p r he
  rcases p with p | ⟨i,r⟩ <;> rcases q with q | ⟨j,s⟩
  · have E (p : Base (Wire d m)) : descColor P u (.inl p) =
        Sum.elim (fun _ : Unit => (0:C)) (fun v : Wire d m×Bool => unitColor (u v.1) v.2) p := by
      rcases p with _ | ⟨i,b⟩ <;> rfl
    rw [E,E]
    exact base_proper u p q he
  · exact left p j s he
  · exact (left q i r (adj_swap he)).symm
  · change Adj (site P i r) (site P j s) at he
    change siteValue P u i r≠siteValue P u j s
    rcases lt_trichotomy i j with h | rfl | h
    · exact cross_color P u i j h r s V he
    · by_cases h : P.a i=P.b i
      · have hr := alias_eq P i r h u
        have hs := alias_eq P i s h u
        rw [hr.1,hs.1] at he
        rw [hr.2,hs.2]
        exact lift_good P (frameS P i) i asSix notPos notList
          (fun v => by rw [site_S P i _ h,alias_inv])
          u (local_correct_S P u V i h) (.inr (aliases r)) (.inr (aliases s)) he
      · exact lift_good P (frameN P i h) i id nandPos nandList
          (fun v => site_N P i v h) u (local_correct_N P u V i h) (.inr r) (.inr s) he
    · exact (cross_color P u j i h s r V (adj_swap he)).symm

def board {d m : ℕ} (P : Program d m) : Finset (Word (Wire d m)) :=
  (univ : Finset (Desc d m)).image (vertex P)

def liftV {d m : ℕ} (P : Program d m) (p : Desc d m) : board P :=
  ⟨vertex P p,mem_image_of_mem _ (mem_univ _)⟩

def BColor {d m : ℕ} (P : Program d m) := board P→C

def origin {d m : ℕ} (P : Program d m) : board P := liftV P (.inl (.inl ()))
def unit {d m : ℕ} (P : Program d m) (i : Wire d m) (b : Bool) : board P :=
  liftV P (.inl (.inr (i,b)))
def gadget {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 6) : board P :=
  liftV P (.inr (i,r))

def baseList : Fin 3→Fin 6 := ![0,2,3]

def locPin {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 3) : board P :=
  if P.a i=P.b i then gadget P i 0 else gadget P i (baseList r)

def locList {d m : ℕ} (P : Program d m) (i : Fin m) (r : Fin 3) (a : C) : Bool :=
  if P.a i=P.b i then notList 0 a else nandList (baseList r) a

lemma nand_rules_finite : ∀ (x : Fin 6→C),
    (∀ r : Fin 3, nandList (baseList r) (x (baseList r))=true) →
    ∀ r, nandList r (x r)=true := by
  intro x h i
  fin_cases i
  · exact h 0
  · rfl
  · exact h 1
  · exact h 2
  · rfl
  · rfl

abbrev pinIndex (m : ℕ) := Bool ⊕ (Fin m × Fin 3)

def pinAt {d m : ℕ} (P : Program d m) (out : Wire d m) : pinIndex m → board P
  | .inl b => unit P (if b then out else 0) false
  | .inr (i,r) => locPin P i r

def lists {d m : ℕ} (P : Program d m) : pinIndex m → C→Bool
  | .inl b,a => decide (a=colorBit b)
  | .inr (i,r),a => locList P i r a

def Accept {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool) (u : Wire d m→Bool) :=
  u 0=false ∧ u out=true ∧ validGate P u ∧ ∀ i,A i (u (inp i))=true

def Fits {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool) (c : BColor P) :=
  c (origin P)=0 ∧ (∀ x y : board P, Adj x.val y.val → c x≠c y) ∧
    (∀ p,lists P p (c (pinAt P out p))=true) ∧
    ∀ i,A i (decide (c (unit P (inp i) false)=1))=true

lemma pin_shape {d m : ℕ} (P : Program d m) (out : Wire d m) :
    ∀ p j,(pinAt P out p).val j≠2 := by
  rintro (b | ⟨i,r⟩) j
  · change point (if b then out else 0) 1 j≠2
    unfold point
    split <;> split <;> decide
  · change (locPin P i r).val j≠2
    unfold locPin
    by_cases h : P.a i=P.b i
    · rw [ite_eq_left h]
      change site P i 0 j≠2
      rw [site_S P i _ h]
      by_cases e : ∃ a,frameS P i a=j
      · obtain ⟨a,rfl⟩ := e
        rw [spread_pos]
        fin_cases a <;> decide
      · rw [spread_none _ _ e]; decide
    · rw [ite_eq_right h]
      change site P i (baseList r) j≠2
      rw [site_N P i _ h]
      by_cases e : ∃ a,frameN P i h a=j
      · obtain ⟨a,rfl⟩ := e
        rw [spread_pos]
        fin_cases r <;> fin_cases a <;> decide
      · rw [spread_none _ _ e]; decide

lemma exists_desc {d m : ℕ} (P : Program d m) (v : board P) : ∃ p, liftV P p=v := by
  obtain ⟨p,_,hp⟩ := mem_image.mp v.prop
  exact ⟨p,Subtype.ext hp⟩

def encode {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) : BColor P :=
  fun v => descColor P u (Classical.choose (exists_desc P v))

lemma encode_read {d m : ℕ} (P : Program d m) (u : Wire d m→Bool) (p : Desc d m) :
    encode P u (liftV P p)=descColor P u p := by
  apply desc_equal P u _ _
  exact congrArg Subtype.val (Classical.choose_spec (exists_desc P (liftV P p)))

lemma encode_fits {d m : ℕ} (P : Program d m) (out : Wire d m)
    (A : Fin d→Bool→Bool) (u : Wire d m→Bool) (h : Accept P out A u) :
    Fits P out A (encode P u) := by
  refine ⟨encode_read P u _,?_,?_,?_⟩
  · intro x y p
    obtain ⟨a,rfl⟩ := exists_desc P x
    obtain ⟨b,rfl⟩ := exists_desc P y
    rw [encode_read,encode_read]
    exact desc_adj P u h.2.2.1 a b p
  · rintro (b | ⟨i,r⟩)
    · change decide (encode P u (unit P (if b then out else 0) false)=colorBit b)=true
      apply decide_eq_true
      have he (v : Wire d m) : encode P u (unit P v false)=colorBit (u v) :=
        encode_read P u (.inl (.inr (v,false)))
      rw [he]
      cases b
      · exact congrArg colorBit h.1
      · exact congrArg colorBit h.2.1
    · change locList P i r (encode P u (locPin P i r))=true
      by_cases he : P.a i=P.b i
      · have H := (local_correct_S P u h.2.2.1 i he).1 0
        simpa only [locList,locPin,ite_eq_left he,gadget,encode_read,descColor,show asSix 0=0 from rfl] using H
      · have H := (local_correct_N P u h.2.2.1 i he).1 (baseList r)
        simpa only [locList,locPin,ite_eq_right he,gadget,encode_read,descColor] using H
  · intro i
    have e : encode P u (unit P (inp i) false)=colorBit (u (inp i)) :=
      encode_read P u (.inl (.inr (inp i,false)))
    rw [e,color_read]
    exact h.2.2.2 i

def decode {d m : ℕ} {P : Program d m} (c : BColor P) : Wire d m→Bool :=
  fun i => decide (c (unit P i false)=1)

lemma board_base {d m : ℕ} (P : Program d m) (out : Wire d m)
    (A : Fin d→Bool→Bool) (c : BColor P) (h : Fits P out A c) :
    ∀ p : Base (Wire d m), c (liftV P (.inl p))=descColor P (decode c) (.inl p) := by
  have oneNZ (i : Wire d m) (b : Bool) : c (unit P i b)≠0 := by
    have ad : Adj (unit P i b).val (origin P).val := by
      apply (adj_iff _ _).mpr
      change ∃ j, point i (digit b) j≠zero j ∧ ∀ k,k≠j → point i (digit b) k=zero k
      exact ⟨i,by simpa [point,zero] using goodBase b,fun k hk => by simp [point,zero,hk]⟩
    have e := h.2.1 _ _ ad
    rwa [h.1] at e
  rintro (_ | ⟨i,b⟩)
  · exact h.1
  · cases b
    · exact (color_inv _ (oneNZ i false)).symm
    · have ad : Adj (unit P i false).val (unit P i true).val := by
        apply (adj_iff _ _).mpr
        change ∃ j, point i (digit false) j≠point i (digit true) j ∧
          ∀ k,k≠j → point i (digit false) k=point i (digit true) k
        exact ⟨i,by simp [point,digit],fun k hk=>by simp [point,hk]⟩
      exact opposite _ _ (oneNZ i false) (oneNZ i true) (h.2.1 _ _ ad)

lemma frame_read {k r d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool)
    (c : BColor P) (hc : Fits P out A c) (e : Fin k ↪ Wire d m) (i : Fin m)
    (f : Fin r→Fin 6) (T : Fin r→Word (Fin k)) (L : Fin r→C→Bool)
    (eq : ∀ j, site P i (f j)=spread e (T j))
    (hl : ∀ j,L j (c (gadget P i (f j)))=true) :
    localOK T L (decode c ∘ e) (fun r => c (gadget P i (f r))) := by
  refine ⟨hl,fun p q hpq => ?_⟩
  have col (p : Local k r) :
      c (liftV P (frameLoc e i f p)) =
        localColor (decode c ∘ e) (fun r => c (gadget P i (f r))) p := by
    rcases p with (_|⟨a,b⟩) | j
    · exact hc.1
    · exact board_base P out A c hc (.inr (e a,b))
    · rfl
  rw [←col,←col]
  apply hc.2.1
  change Adj (vertex P (frameLoc e i f p)) (vertex P (frameLoc e i f q))
  rwa [vertex_frame P e i f T eq,vertex_frame P e i f T eq,adj_spread]

lemma readN {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool)
    (c : BColor P) (hc : Fits P out A c) (i : Fin m) (hn : P.a i≠P.b i) :
    decode c (last i)=(!(decode c (P.a i)&&decode c (P.b i))) ∧
      ∀ r,c (gadget P i r)=siteValue P (decode c) i r := by
  have h (x : Fin 3) :
      nandList (baseList x) (c (gadget P i (baseList x)))=true := by
    have e := hc.2.2.1 (.inr (i,x))
    simpa only [lists,pinAt,locList,locPin,ite_eq_right hn] using e
  have core := frame_read P out A c hc (frameN P i hn) i id nandPos nandList
    (fun r => site_N P i r hn) (nand_rules_finite _ h)
  have be : (decode c ∘ frameN P i hn) =
      ![decode c (lo P i),decode c (hi P i),decode c (last i)] := by
    funext j
    fin_cases j <;> rfl
  rw [be] at core
  have hh := (nand_local _ _ _ _).mp core
  refine ⟨?_,fun r => ?_⟩
  · rw [←value_and P i]
    exact hh.1
  · rw [siteValue_N P _ _ _ hn]
    exact congrFun hh.2 r

lemma readS {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool)
    (c : BColor P) (hc : Fits P out A c) (i : Fin m) (he : P.a i=P.b i) :
    decode c (last i)=(!(decode c (P.a i)&&decode c (P.b i))) ∧
      ∀ r,c (gadget P i r)=siteValue P (decode c) i r := by
  have h (x : Fin 2) : notList x (c (gadget P i (asSix x)))=true := by
    fin_cases x
    · change notList 0 (c (gadget P i 0))=true
      have e := hc.2.2.1 (.inr (i,0))
      simpa only [lists,pinAt,locList,locPin,ite_eq_left he] using e
    · rfl
  have core := frame_read P out A c hc (frameS P i) i asSix notPos notList
    (fun r => by rw [site_S P i _ he,alias_inv]) h
  have be : (decode c ∘ frameS P i) = ![decode c (P.a i),decode c (last i)] := by
    funext j
    fin_cases j <;> rfl
  rw [be] at core
  have hh := (not_local _ _ _).mp core
  refine ⟨?_,fun r => ?_⟩
  · simpa [←he] using hh.1
  · have ep : gadget P i r = gadget P i (asSix (aliases r)) :=
      Subtype.ext (alias_eq P i r he (decode c)).1
    rw [ep,siteValue_S P _ _ _ he]
    exact congrFun hh.2 (aliases r)

lemma decode_accept {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool)
    (c : BColor P) (hc : Fits P out A c) : Accept P out A (decode c) := by
  refine ⟨?_,?_,?_,hc.2.2.2⟩
  · have he := of_decide_eq_true (hc.2.2.1 (.inl false))
    change c (unit P 0 false)=2 at he
    simp [decode,he]
  · have he := of_decide_eq_true (hc.2.2.1 (.inl true))
    change c (unit P out false)=1 at he
    simp [decode,he]
  · intro i
    by_cases h : P.a i=P.b i
    · exact (readS P out A c hc i h).1
    · exact (readN P out A c hc i h).1

lemma inverse_enc {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool)
    (c : BColor P) (hc : Fits P out A c) : encode P (decode c)=c := by
  funext v
  obtain ⟨a,rfl⟩ := exists_desc P v
  rw [encode_read]
  rcases a with p | ⟨i,r⟩
  · exact (board_base P out A c hc p).symm
  · by_cases h : P.a i=P.b i
    · exact ((readS P out A c hc i h).2 r).symm
    · exact ((readN P out A c hc i h).2 r).symm

def equiv {d m : ℕ} (P : Program d m) (out : Wire d m) (A : Fin d→Bool→Bool) :
    {u // Accept P out A u} ≃ {c // Fits P out A c} where
  toFun u := ⟨encode P u.val,encode_fits P out A u.val u.prop⟩
  invFun c := ⟨decode c.val,decode_accept P out A c.val c.prop⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    change decide (encode P u.val (unit P i false)=1)=u.val i
    rw [show encode P u.val (unit P i false)=colorBit (u.val i) from encode_read P u.val _]
    exact color_read _
  right_inv c := Subtype.ext (inverse_enc P out A c.val c.prop)

lemma board_bound {d m : ℕ} (P : Program d m) : (board P).card≤1+2*(d+m+1)+10*m := by
  have h : (board P).card≤Fintype.card (Desc d m) :=
    card_image_le.trans (le_of_eq card_univ)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit] at h
  omega

lemma board_sparse {d m : ℕ} (P : Program d m) (x : board P) : (active x.val).card≤3 := by
  obtain ⟨p,rfl⟩ := exists_desc P x
  rcases p with p | ⟨i,r⟩
  · exact (base_card p).trans (by decide)
  · exact (site_size P i r).2

lemma sparse_any {d m : ℕ} (P : Program d m) (x : board P)
    (D : DecidablePred (fun j => x.val j≠0)) :
    (@Finset.filter (Wire d m) _ D univ).card≤3 := by
  have E : @Finset.filter (Wire d m) _ D univ = active x.val := by
    ext j
    simp [mem_act]
  exact E.symm ▸ board_sparse P x

lemma isTrue_congr {A : Bool→Bool} {p q : Prop} (e : p↔q) (P : Decidable p) (Q : Decidable q) :
    A (@decide p P)=true ↔ A (@decide q Q)=true := by
  cases P with
  | isFalse h =>
    cases Q with
    | isFalse _ => rfl
    | isTrue h' => exact (h (e.mpr h')).elim
  | isTrue h =>
    cases Q with
    | isFalse h' => exact (h' (e.mp h)).elim
    | isTrue _ => rfl

end

end PEqualNP.Outside.L_lib_1705_aux

theorem PEqualNP.Outside.L_lib_1705 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d m : Nat),
  let W := Fin (d+m+1)
  let V := W → Fin 3
  let z : V := fun _ => 0
  let unit := fun (i j : W) => if j = i then (1 : Fin 3) else 0
  let input := fun (i : Fin d) => (i.castAdd m).succ
  let gate := fun (i : Fin m) => (i.natAdd d).succ
  let adj := fun (x y : V) => (Finset.univ.filter (fun j => x j ≠ y j)).card = 1
  ∀ (a b : Fin m → W) (out : W),
    (∀ i, (a i).val < (gate i).val ∧ (b i).val < (gate i).val) →
    ∃ (U : Finset V) (hz : z ∈ U) (hu : ∀ j, unit j ∈ U)
      (t : Nat) (p : Fin t → U) (L : Fin t → Fin 3 → Bool),
      U.card ≤ 1+2*(d+m+1)+10*m ∧ t ≤ 3*m+2 ∧
      (∀ x : U, (Finset.univ.filter (fun j => x.val j ≠ 0)).card ≤ 3) ∧
      (∀ i j, (p i).val j ≠ 2) ∧
      ∀ A : Fin d → Bool → Bool,
        let readWire := fun (c : U → Fin 3) j => c ⟨unit j, hu j⟩
        let fits := fun (c : U → Fin 3) =>
          c ⟨z,hz⟩ = 0 ∧ (∀ x y : U, adj x.val y.val → c x ≠ c y) ∧
          (∀ i, L i (c (p i)) = true) ∧
          ∀ i, A i (decide (readWire c (input i) = 1)) = true
        let accepts := fun (u : W → Bool) =>
          u 0 = false ∧ u out = true ∧ (∀ i, u (gate i) = !(u (a i) && u (b i))) ∧
          ∀ i, A i (u (input i)) = true
        ∃ F : {u : W → Bool // accepts u} ≃ {c : U → Fin 3 // fits c},
          ∀ u j, readWire (F u).val j = (if u.val j then 1 else 2) := by
  intro d m W V z unit input gate adj a b out hh
  let P : L_lib_1705_aux.Program d m := ⟨a,b,hh⟩
  let U := L_lib_1705_aux.board P
  have eqUnit (j : W) : unit j=(L_lib_1705_aux.unit P j false).val := by
    funext k
    by_cases h : k=j <;>
      simp [unit,L_lib_1705_aux.unit,L_lib_1705_aux.liftV,L_lib_1705_aux.vertex,L_lib_1705_aux.baseWord,
        L_lib_1705_aux.digit,L_lib_1705_aux.point,h]
  have hu (j : W) : unit j∈U := (eqUnit j).symm ▸ (L_lib_1705_aux.unit P j false).prop
  have hz : z∈U := (L_lib_1705_aux.origin P).prop
  let t := Fintype.card (L_lib_1705_aux.pinIndex m)
  let e := (Fintype.equivFin (L_lib_1705_aux.pinIndex m)).symm
  let pins (i : Fin t) := L_lib_1705_aux.pinAt P out (e i)
  let L (i : Fin t) := L_lib_1705_aux.lists P (e i)
  have ht : t≤3*m+2 := by
    simp [t,L_lib_1705_aux.pinIndex]
    omega
  have AdjE (x y : V) : adj x y ↔ L_lib_1705_aux.Adj x y := by
    have E : (@Finset.filter W (fun j => x j≠y j) (fun _=>Classical.propDecidable _) Finset.univ) =
        L_lib_1705_aux.changes x y := by ext j; simp [L_lib_1705_aux.changes]
    exact (congrArg (fun F : Finset W => F.card=1) E).to_iff
  refine ⟨U,hz,hu,t,pins,L,L_lib_1705_aux.board_bound P,ht,(fun x => L_lib_1705_aux.sparse_any P x _),
    (fun i j => L_lib_1705_aux.pin_shape P out (e i) j),?_⟩
  intro A read fits accepts
  have he (u : W→Bool) : accepts u ↔ L_lib_1705_aux.Accept P out A u := Iff.rfl
  have er (c : U→Fin 3) (j : W) : read c j=c (L_lib_1705_aux.unit P j false) :=
    congrArg c (Subtype.ext (eqUnit j))
  have inputE (c : U→Fin 3) (j : Fin d) :
      A j (@decide (read c (input j)=1) (Classical.propDecidable _))=true ↔
      A j (@decide (c (L_lib_1705_aux.unit P (L_lib_1705_aux.inp j) false)=1) (inferInstance))=true := by
    apply L_lib_1705_aux.isTrue_congr _ _ _
    exact (congrArg (fun a : Fin 3 => a=1) (er c (input j))).to_iff
  have H (c : U→Fin 3) : fits c ↔ L_lib_1705_aux.Fits P out A c := by
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      refine ⟨h₁,fun x y ha => h₂ x y ((AdjE _ _).mpr ha),fun j => ?_,fun j => ?_⟩
      · obtain ⟨i,rfl⟩ := e.surjective j
        exact h₃ i
      · exact (inputE c j).mp (h₄ j)
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      refine ⟨h₁,fun x y ha => h₂ x y ((AdjE _ _).mp ha),fun j => h₃ (e j),fun j => ?_⟩
      exact (inputE c j).mpr (h₄ j)
  let e₁ : {u // accepts u} ≃ {u // L_lib_1705_aux.Accept P out A u} :=
    Equiv.subtypeEquivProp (funext fun u => propext (he u))
  let e₂ : {c // L_lib_1705_aux.Fits P out A c} ≃ {c // fits c} :=
    Equiv.subtypeEquivProp (funext fun c => propext (H c).symm)
  let F := e₁.trans ((L_lib_1705_aux.equiv P out A).trans e₂)
  refine ⟨F,fun u j => ?_⟩
  rw [er]
  change L_lib_1705_aux.encode P u.val (L_lib_1705_aux.unit P j false) =
    @ite (Fin 3) (u.val j=true) (Classical.propDecidable _) 1 2
  have H : L_lib_1705_aux.encode P u.val (L_lib_1705_aux.unit P j false) =
      L_lib_1705_aux.colorBit (u.val j) := L_lib_1705_aux.encode_read P u.val _
  rw [H]
  cases h : u.val j <;> simp [L_lib_1705_aux.colorBit,h]
