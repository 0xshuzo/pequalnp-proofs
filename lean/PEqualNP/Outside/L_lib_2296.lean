import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2296_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open scoped Classical

noncomputable section

def raw {n : Nat} (x : Fin n → Bool) := List.ofFn x ++ [false,true]
def ext {n : Nat} (x : Fin n → Bool) (t : Bool) := List.ofFn x ++ [t,false,true]
def val (G : List Gate) (x : List Bool) (a : Nat) := ((⟨G,0⟩ : Circuit).wires x).getD a false
def opGood (op : GateOp) := op = .and ∨ op = .or ∨ op = .not
def good (d : Nat) (G : List Gate) :=
  (∀ g∈G, opGood g.op ∧ g.inputs.length ≤ 2) ∧
    ∀ (j : Nat) (h : j < G.length), ∀ i∈(G[j]'h).inputs, i < d+j

theorem good_iff (d : Nat) (C : Circuit) : good d C.gates ↔ FanInTwo C ∧ ReadsBack d C := by
  unfold good FanInTwo ReadsBack opGood
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor <;> rintro ⟨h,k⟩ <;> refine ⟨h,?_⟩
  · intro j hj i hi
    apply k j hj i
    simpa only [gateAt,List.getD_eq_getElem _ _ hj] using hi
  · intro j hj i hi
    apply k j hj i
    simpa only [gateAt,List.getD_eq_getElem _ _ hj] using hi

theorem good_empty (d : Nat) : good d [] := by simp [good]

theorem good_snoc {d : Nat} {G : List Gate} (h : good d G) (g : Gate) :
    good d (G++[g]) ↔ opGood g.op ∧ g.inputs.length ≤ 2 ∧ ∀ i∈g.inputs,i < d+G.length := by
  have last : (G++[g])[G.length]'(by simp) = g := by simp
  constructor
  · intro k
    exact ⟨(k.1 g (by simp)).1,(k.1 g (by simp)).2,fun i hi =>
      k.2 G.length (by simp) i (last.symm ▸ hi)⟩
  · rintro ⟨ho,hl,hr⟩
    refine ⟨?_,?_⟩
    · intro g' hg
      rcases List.mem_append.mp hg with hg | hg
      · exact h.1 _ hg
      · obtain rfl := List.mem_singleton.mp hg
        exact ⟨ho,hl⟩
    · intro j hj i hi
      by_cases e : j < G.length
      · exact h.2 j e i (by simpa only [List.getElem_append_left e] using hi)
      · have e' : j = G.length := by simp at hj; omega
        subst j
        exact hr i (by simpa only [last] using hi)

theorem good_take {d : Nat} {G : List Gate} (h : good d G) (k : Nat) : good d (G.take k) := by
  refine ⟨fun _ hg => h.1 _ (List.mem_of_mem_take hg),?_⟩
  intro j hj i hi
  have hj' : j < G.length := by simp at hj; omega
  apply h.2 j hj' i
  simpa only [List.getElem_take] using hi

def writer (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun a => w.getD a false))]

theorem wires_length (G : List Gate) (x : List Bool) :
    (G.foldl writer x).length = x.length + G.length := by
  induction G generalizing x with
  | nil => simp
  | cons a G ih => simp only [List.foldl_cons,ih,writer,List.length_append,List.length_cons,List.length_nil]; omega

theorem fold_prefix (G : List Gate) (x : List Bool) : x <+: G.foldl writer x := by
  induction G generalizing x with
  | nil => exact ⟨[],by simp⟩
  | cons a G ih => exact (List.prefix_append _ _).trans (ih (writer x a))

theorem val_keep {G G' : List Gate} (hG : G <+: G') {x : List Bool} {a : Nat}
    (ha : a < x.length+G.length) : val G' x a = val G x a := by
  obtain ⟨T,rfl⟩ := hG
  unfold val Circuit.wires
  change ((G++T).foldl writer x).getD a false = (G.foldl writer x).getD a false
  rw [List.foldl_append]
  obtain ⟨U,e⟩ := fold_prefix T (G.foldl writer x)
  rw [←e,List.getD_append _ _ _ _ (by rwa [wires_length])]

theorem val_snoc (G : List Gate) (x : List Bool) (g : Gate) :
    val (G++[g]) x (x.length+G.length) = g.op.eval (g.inputs.map (val G x)) := by
  unfold val Circuit.wires
  change ((G++[g]).foldl writer x).getD (x.length+G.length) false = _
  rw [List.foldl_append]
  change (writer (G.foldl writer x) g).getD (x.length+G.length) false = _
  change ((G.foldl writer x) ++ [g.op.eval (g.inputs.map (fun i =>
    (G.foldl writer x).getD i false))]).getD (x.length+G.length) false = _
  rw [List.getD_append_right _ _ _ _ (by rw [wires_length]),wires_length,Nat.sub_self,List.getD_cons_zero]
  rfl

theorem raw_len {n : Nat} (x : Fin n → Bool) : (raw x).length = n+2 := by simp [raw]
theorem ext_len {n : Nat} (x : Fin n → Bool) (t : Bool) : (ext x t).length = n+3 := by simp [ext]

theorem raw_const {n : Nat} (G : List Gate) (x : Fin n → Bool) (b : Bool) :
    val G (raw x) (n+b.toNat) = b := by
  rw [val_keep List.nil_prefix (by rw [raw_len]; cases b <;> simp <;> omega)]
  change (raw x).getD (n+b.toNat) false = b
  rw [raw,List.getD_append_right _ _ _ _ (by simp)]
  cases b <;> simp

theorem ext_const {n : Nat} (G : List Gate) (x : Fin n → Bool) (t b : Bool) :
    val G (ext x t) (n+1+b.toNat) = b := by
  rw [val_keep List.nil_prefix (by rw [ext_len]; cases b <;> simp <;> omega)]
  change (ext x t).getD (n+1+b.toNat) false = b
  rw [ext,List.getD_append_right _ _ _ _ (by simpa using (show n ≤ n+1+b.toNat by omega))]
  rw [List.length_ofFn,Nat.add_assoc,Nat.add_sub_cancel_left]
  cases b <;> rfl

theorem ext_tag {n : Nat} (G : List Gate) (x : Fin n → Bool) (t : Bool) :
    val G (ext x t) n = t := by
  rw [val_keep List.nil_prefix (by rw [ext_len]; simp)]
  change (ext x t).getD n false = t
  rw [ext,List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem raw_var {n : Nat} (G : List Gate) (x : Fin n → Bool) {a : Nat} (h : a<n) :
    val G (raw x) a = x ⟨a,h⟩ := by
  rw [val_keep List.nil_prefix (by rw [raw_len]; simp; omega)]
  change (raw x).getD a false = x ⟨a,h⟩
  rw [raw,List.getD_append _ _ _ _ (by simpa using h),List.getD_eq_getElem _ _ (by simpa using h),List.getElem_ofFn]

theorem ext_var {n : Nat} (G : List Gate) (x : Fin n → Bool) (t : Bool) {a : Nat} (h : a<n) :
    val G (ext x t) a = x ⟨a,h⟩ := by
  rw [val_keep List.nil_prefix (by rw [ext_len]; simp; omega)]
  change (ext x t).getD a false = x ⟨a,h⟩
  rw [ext,List.getD_append _ _ _ _ (by simpa using h),List.getD_eq_getElem _ _ (by simpa using h),List.getElem_ofFn]

def redirect (n : Nat) (H L : Finset Nat) (a a' : Nat) :=
  a'=a ∨ (a∈H ∧ a'=n+1) ∨ (a∈L ∧ a'=n)

def link (n : Nat) (H L : Finset Nat) (G T : List Gate) :=
  List.Forall₂ (fun (g t : Gate) => g.op=t.op ∧ List.Forall₂ (redirect n H L) g.inputs t.inputs) G T

theorem redirect_mono {n : Nat} {H L H' L' : Finset Nat} (hh : H⊆H') (hl : L⊆L') {a b : Nat}
    (h : redirect n H L a b) : redirect n H' L' a b := by
  rcases h with e | ⟨hm,e⟩ | ⟨hm,e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨hh hm,e⟩)
  · exact Or.inr (Or.inr ⟨hl hm,e⟩)

theorem link_mono {n : Nat} {H L H' L' : Finset Nat} (hh : H⊆H') (hl : L⊆L') {G T : List Gate}
    (h : link n H L G T) : link n H' L' G T :=
  List.Forall₂.imp (fun _ _ h => ⟨h.1,List.Forall₂.imp (fun _ _ => redirect_mono hh hl) h.2⟩) h

inductive Mark where
  | fixed (old dup : Bool)
  | wire (a : Nat) (pol : Option Bool)

def base (n : Nat) : Mark → Nat
  | .fixed a _ => n+a.toNat
  | .wire a _ => a

def alt (n : Nat) : Mark → Nat
  | .fixed _ b => n+b.toNat
  | .wire a none => a
  | .wire _ (some b) => n+b.toNat

structure State where
  G : List Gate
  T : List Gate
  H : Finset Nat
  L : Finset Nat
  neg : Bool

def width (n : Nat) (P : State) := n+2+P.G.length

def bill (P : State) := P.G.length+P.H.card+P.L.card+P.neg.toNat

structure Good (n : Nat) (P : State) : Prop where
  legalG : good (n+2) P.G
  legalT : good (n+2) P.T
  tie : link n P.H P.L P.G P.T
  bound : P.H ∪ P.L ⊆ Finset.range (width n P)
  lower : P.L.Nonempty → P.neg=true

def stored (n : Nat) (P : State) : Mark → Prop
  | .fixed a b => a=true → b=false → P.neg=true
  | .wire a p => a < width n P ∧ ∀ b, p=some b → a ∈ (if b then P.H else P.L)

def evalA {n : Nat} (P : State) (x : Fin n → Bool) (a : Mark) := val P.G (raw x) (base n a)
def evalB {n : Nat} (P : State) (z : Fin n → Bool) (a : Mark) := val P.T (raw z) (alt n a)

theorem a_fixed {n : Nat} (P : State) (x : Fin n → Bool) (a b : Bool) : evalA P x (.fixed a b)=a :=
  raw_const P.G x a
theorem b_fixed {n : Nat} (P : State) (x : Fin n → Bool) (a b : Bool) : evalB P x (.fixed a b)=b :=
  raw_const P.T x b
theorem b_forced {n : Nat} (P : State) (x : Fin n → Bool) (a : Nat) (b : Bool) :
    evalB P x (.wire a (some b))=b := raw_const P.T x b

theorem base_bound {n : Nat} {P : State} {a : Mark} (h : stored n P a) : base n a < width n P := by
  cases a with
  | fixed a b => cases a <;> simp [base,width] <;> omega
  | wire a p => exact h.1

theorem alt_bound {n : Nat} {P : State} {a : Mark} (h : stored n P a) : alt n a < width n P := by
  cases a with
  | fixed a b => cases b <;> simp [alt,width] <;> omega
  | wire a p =>
    cases p with
    | none => exact h.1
    | some b => cases b <;> simp [alt,width] <;> omega

theorem stored_link {n : Nat} {P : State} {a : Nat} {f : Option Bool} (h : stored n P (.wire a f)) :
    redirect n P.H P.L (base n (.wire a f)) (alt n (.wire a f)) := by
  cases f with
  | none => exact Or.inl rfl
  | some b =>
    cases b
    · exact Or.inr (Or.inr ⟨h.2 false rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨h.2 true rfl,rfl⟩)

structure Grows (P Q : State) : Prop where
  preG : P.G <+: Q.G
  preT : P.T <+: Q.T
  hi : P.H⊆Q.H
  lo : P.L⊆Q.L
  ne : P.neg=true → Q.neg=true

theorem Grows.self (P : State) : Grows P P :=
  ⟨⟨[],by simp⟩, ⟨[],by simp⟩, Finset.Subset.rfl, Finset.Subset.rfl, id⟩

theorem Grows.store_mono {n : Nat} {P Q : State} (h : Grows P Q) {a : Mark} (ha : stored n P a) :
    stored n Q a := by
  cases a with
  | fixed a b => exact fun e f => h.ne (ha e f)
  | wire a pol =>
    refine ⟨ha.1.trans_le (by have := h.preG.length_le; unfold width; omega),?_⟩
    intro b e
    have he := ha.2 b e
    cases b
    · exact h.lo he
    · exact h.hi he

theorem Grows.keepA {n : Nat} {P Q : State} (h : Grows P Q) {a : Mark} (ha : stored n P a) (x : Fin n → Bool) :
    evalA Q x a = evalA P x a :=
  val_keep h.preG (by rw [raw_len]; exact base_bound ha)

theorem Grows.keepB {n : Nat} {P Q : State} (h : Grows P Q) (hp : Good n P) {a : Mark}
    (ha : stored n P a) (x : Fin n → Bool) : evalB Q x a = evalB P x a :=
  val_keep h.preT (by rw [raw_len,←hp.tie.length_eq]; exact alt_bound ha)

structure Step {n : Nat} (z : Fin n → Bool) (P : State) (f : (Fin n → Bool) → Bool)
    (d : Bool) (Q : State) (a : Mark) : Prop where
  goodQ : Good n Q
  grow : Grows P Q
  pay : bill Q ≤ bill P+1
  store : stored n Q a
  old : ∀ x, evalA Q x a=f x
  dup : evalB Q z a=d

def Can {n : Nat} (z : Fin n → Bool) (P : State) (f : (Fin n → Bool) → Bool) (d : Bool) :=
  ∃ Q a, Step z P f d Q a

theorem can_cast {n : Nat} {z : Fin n → Bool} {P : State} {f g : (Fin n → Bool) → Bool}
    {a b : Bool} (h : Can z P f a) (e : ∀ x, f x = g x) (he : a=b) : Can z P g b := by
  rw [funext e,he] at h
  exact h

theorem can_same {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P) {a : Mark}
    (ha : stored n P a) : Can z P (fun x => evalA P x a) (evalB P z a) :=
  ⟨P,a,⟨hp,Grows.self P,by omega,ha,fun _ => rfl,rfl⟩⟩

theorem can_fixed {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P)
    (a b : Bool) (ha : a=true → b=false → P.neg=true) : Can z P (fun _ => a) b :=
  ⟨P,.fixed a b,⟨hp,Grows.self P,by omega,ha,fun x => a_fixed P x a b,b_fixed P z a b⟩⟩

theorem can_not_fixed {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P)
    (a b : Bool) : Can z P (fun _ => !a) (!b) := by
  let Q := {P with neg := true}
  refine ⟨Q,.fixed (!a) (!b),⟨⟨hp.legalG,hp.legalT,hp.tie,hp.bound,fun _ => rfl⟩,
    ⟨⟨[],List.append_nil _⟩,⟨[],List.append_nil _⟩,Finset.Subset.rfl,Finset.Subset.rfl,fun _ => rfl⟩,
    ?_,fun _ _ => rfl,fun x => a_fixed Q x _ _,b_fixed Q z _ _⟩⟩
  simp [Q,bill]

theorem can_force {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P) (a : Nat)
    (ha : a<width n P) (b : Bool) (hb : b=false → P.neg=true) :
    Can z P (fun x => val P.G (raw x) a) b := by
  cases b
  · let Q := {P with L := insert a P.L}
    have hs : P.L⊆Q.L := Finset.subset_insert _ _
    refine ⟨Q,.wire a (some false),⟨⟨hp.legalG,hp.legalT,link_mono Finset.Subset.rfl hs hp.tie,?_,fun _ => hb rfl⟩,
      ⟨⟨[],List.append_nil _⟩,⟨[],List.append_nil _⟩,Finset.Subset.rfl,hs,id⟩,?_,?_,fun _ => rfl,b_forced Q z a false⟩⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with ih | ih
      · exact hp.bound (Finset.mem_union_left _ ih)
      · rcases Finset.mem_insert.mp ih with rfl | ih
        · exact Finset.mem_range.mpr ha
        · exact hp.bound (Finset.mem_union_right _ ih)
    · have := Finset.card_insert_le (a := a) (s := P.L)
      simp only [bill,Q]
      omega
    · exact ⟨ha,fun b e => by cases e; exact Finset.mem_insert_self _ _⟩
  · let Q := {P with H := insert a P.H}
    have hs : P.H⊆Q.H := Finset.subset_insert _ _
    refine ⟨Q,.wire a (some true),⟨⟨hp.legalG,hp.legalT,link_mono hs Finset.Subset.rfl hp.tie,?_,hp.lower⟩,
      ⟨⟨[],List.append_nil _⟩,⟨[],List.append_nil _⟩,hs,Finset.Subset.rfl,id⟩,?_,?_,fun _ => rfl,b_forced Q z a true⟩⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with ih | ih
      · rcases Finset.mem_insert.mp ih with rfl | ih
        · exact Finset.mem_range.mpr ha
        · exact hp.bound (Finset.mem_union_left _ ih)
      · exact hp.bound (Finset.mem_union_right _ ih)
    · have := Finset.card_insert_le (a := a) (s := P.H)
      simp only [bill,Q]
      omega
    · exact ⟨ha,fun b e => by cases e; exact Finset.mem_insert_self _ _⟩

def live : Mark → Prop
  | .fixed _ _ => False
  | .wire _ _ => True

theorem can_gate {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P) (o : GateOp)
    (e : opGood o) (M : List Mark) (hl : M.length≤2) (ha : ∀ a∈M,stored n P a)
    (hr : ∀ a∈M, live a) :
    Can z P (fun x => o.eval (M.map (evalA P x))) (o.eval (M.map (evalB P z))) := by
  let g : Gate := ⟨o,M.map (base n)⟩
  let t : Gate := ⟨o,M.map (alt n)⟩
  let Q := {P with G:=P.G++[g], T:=P.T++[t]}
  have pre : Grows P Q :=
    ⟨List.prefix_append _ _,List.prefix_append _ _,Finset.Subset.rfl,Finset.Subset.rfl,id⟩
  refine ⟨Q,.wire (width n P) none,⟨⟨?_,?_,?_,?_,hp.lower⟩,pre,?_,?_,?_,?_⟩⟩
  · apply (good_snoc hp.legalG g).mpr
    refine ⟨e,by simpa [g] using hl,?_⟩
    intro i hi
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hi
    exact base_bound (ha a ha')
  · apply (good_snoc hp.legalT t).mpr
    refine ⟨e,by simpa [t] using hl,?_⟩
    intro i hi
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hi
    rw [←hp.tie.length_eq]
    exact alt_bound (ha a ha')
  · apply List.rel_append hp.tie
    refine List.Forall₂.cons ⟨rfl,?_⟩ List.Forall₂.nil
    change List.Forall₂ _ (M.map (base n)) (M.map (alt n))
    suffices ∀ (N : List Mark), (∀ a∈N, a∈M) →
        List.Forall₂ (redirect n P.H P.L) (N.map (base n)) (N.map (alt n)) from this M (fun _ h => h)
    intro N
    induction N with
    | nil => exact fun _ => .nil
    | cons a N ih =>
      intro hs
      have hm := hs a (by simp)
      refine .cons ?_ (ih fun b hb => hs b (List.mem_cons_of_mem _ hb))
      cases a with
      | fixed a b => exact False.elim (hr _ hm)
      | wire a b => exact stored_link (ha _ hm)
  · intro i hi
    have hi' := Finset.mem_range.mp (hp.bound hi)
    apply Finset.mem_range.mpr
    simp only [Q,width,List.length_append,List.length_cons,List.length_nil] at *
    omega
  · simp only [bill,Q,List.length_append,List.length_cons,List.length_nil]
    omega
  · refine ⟨?_,by simp⟩
    simp [width,Q]
  · intro x
    unfold evalA
    change val (P.G++[g]) (raw x) (width n P) = _
    rw [show width n P=(raw x).length+P.G.length by rw [raw_len]; rfl,val_snoc]
    simp [g,List.map_map,Function.comp_def,evalA]
  · unfold evalB
    change val (P.T++[t]) (raw z) (width n P) = _
    rw [show width n P=(raw z).length+P.T.length by rw [raw_len,←hp.tie.length_eq]; rfl,val_snoc]
    simp [t,List.map_map,Function.comp_def,evalB]

def mix (o a b : Bool) := if o then a && b else a || b

theorem mix_comm (o a b : Bool) : mix o a b=mix o b a := by cases o <;> cases a <;> cases b <;> rfl

theorem can_mix_left {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P) (o a b : Bool)
    (h : stored n P (.fixed a b)) (v : Mark) (hv : stored n P v) :
    Can z P (fun x => mix o a (evalA P x v)) (mix o b (evalB P z v)) := by
  cases v with
  | fixed c d =>
    simp only [a_fixed,b_fixed]
    refine can_fixed hp _ _ ?_
    intro h₁ h₂
    cases o <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [mix] at h₁ h₂ <;>
      first | exact h rfl rfl | exact hv rfl rfl
  | wire a' p =>
    by_cases he : a=o
    · subst a
      by_cases hf : b=o
      · subst b
        exact can_cast (can_same hp hv) (fun x => by cases o <;> simp [mix]) (by cases o <;> simp [mix])
      · refine can_cast (can_force hp a' hv.1 (!o) ?_) (fun x => ?_) ?_
        · intro hno
          cases o
          · cases hno
          · exact h rfl (Bool.eq_false_of_not_eq_true hf)
        · cases o <;> simp [mix,evalA,base]
        · cases o <;> cases b <;> first | contradiction | simp [mix]
    · have hn : a = !o := by cases o <;> cases a <;> first | contradiction | rfl
      refine can_cast (can_fixed hp a (mix o b (evalB P z (.wire a' p))) ?_) (fun x => ?_) rfl
      · intro e f
        have ho : o=false := by subst a; cases o <;> first | contradiction | rfl
        subst o
        subst a
        have hb : b=false := by cases b <;> first | rfl | simp [mix] at f
        exact h rfl hb
      · rw [hn]
        cases o <;> simp [mix]

theorem can_op {n : Nat} {z : Fin n → Bool} {P : State} (hp : Good n P) (o : GateOp)
    (e : opGood o) (M : List Mark) (hl : M.length≤2) (ha : ∀ a∈M,stored n P a) :
    Can z P (fun x => o.eval (M.map (evalA P x))) (o.eval (M.map (evalB P z))) := by
  have hnull (b : Bool) : Can z P (fun _ => b) b :=
    can_fixed hp b b (by intro h k; cases h; cases k)
  have hmix (o' : Bool) (a b : Mark) (hA : stored n P a) (hB : stored n P b) :
      Can z P (fun x => mix o' (evalA P x a) (evalA P x b))
        (mix o' (evalB P z a) (evalB P z b)) := by
    cases a with
    | fixed a a' => simpa only [a_fixed,b_fixed] using can_mix_left hp o' a a' hA b hB
    | wire a f =>
      cases b with
      | fixed b b' =>
        refine can_cast (can_mix_left hp o' b b' hB (.wire a f) hA) (fun x => ?_) ?_
        · rw [a_fixed,mix_comm]
        · rw [b_fixed,mix_comm]
      | wire b g =>
        cases o'
        · simpa [GateOp.eval,mix] using can_gate (z:=z) hp .or (Or.inr (Or.inl rfl))
            [.wire a f,.wire b g] (by simp) (by simpa using And.intro hA hB) (by simp [live])
        · simpa [GateOp.eval,mix] using can_gate (z:=z) hp .and (Or.inl rfl)
            [.wire a f,.wire b g] (by simp) (by simpa using And.intro hA hB) (by simp [live])
  have hnot (a : Mark) (hA : stored n P a) :
      Can z P (fun x => !(evalA P x a)) (!(evalB P z a)) := by
    cases a with
    | fixed a b => simpa only [a_fixed,b_fixed] using can_not_fixed hp a b
    | wire a p =>
      exact can_gate hp .not (Or.inr (Or.inr rfl)) [Mark.wire a p] (by simp)
        (by simpa using hA) (by simp [live])
  rcases e with rfl | rfl | rfl
  <;> cases M with
  | nil => first | exact hnull false | exact hnull true
  | cons a M =>
    have hA := ha a (by simp)
    cases M with
    | nil =>
      first
      | simpa [GateOp.eval] using can_same (z:=z) hp hA
      | exact hnot a hA
    | cons b M =>
      have hB := ha b (by simp)
      cases M with
      | nil =>
        first
        | simpa [GateOp.eval,mix] using hmix false a b hA hB
        | simpa [GateOp.eval,mix] using hmix true a b hA hB
        | exact hnot a hA
      | cons c M => simp at hl

structure Sim {n : Nat} (z : Fin n → Bool) (G : List Gate) (P : State) (M : Nat → Mark) : Prop where
  goodP : Good n P
  pay : bill P≤G.length
  st : ∀ i < n+3+G.length, stored n P (M i)
  old : ∀ i < n+3+G.length, ∀ x : Fin n → Bool, val G (ext x false) i=evalA P x (M i)
  dup : ∀ i < n+3+G.length, val G (ext z true) i=evalB P z (M i)

theorem reduce_program {n : Nat} (z : Fin n → Bool) (G : List Gate) (hG : good (n+3) G) :
    ∃ P M, Sim z G P M := by
  induction G using List.reverseRecOn with
  | nil =>
    let P : State := ⟨[],[],∅,∅,false⟩
    let M (a : Nat) := if a<n then Mark.wire a none else
      if a=n then .fixed false true else .fixed (decide (a=n+2)) (decide (a=n+2))
    refine ⟨P,M,⟨⟨good_empty _,good_empty _,.nil,by simp [P],by simp [P]⟩,by simp [P,bill],?_,?_,?_⟩⟩
    · intro i hi
      unfold M
      split <;> rename_i e
      · exact ⟨by simp [width,P]; omega,by simp⟩
      · split <;> simp [stored]
    · intro i hi x
      unfold M
      by_cases e : i < n
      · rw [if_pos e,ext_var _ _ _ e]
        exact (raw_var _ _ e).symm
      · by_cases h : i=n
        · subst i
          simp [ext_tag,a_fixed]
        · have hh : i=n+1 ∨ i=n+2 := by simp at hi; omega
          rcases hh with e' | e' <;> rw [e'] <;>
            simp [e,h,a_fixed,show ¬ n+1<n by omega,show ¬ n+2<n by omega,show n+1≠n by omega,show n+2≠n by omega]
          · exact ext_const [] x false false
          · exact ext_const [] x false true
    · intro i hi
      unfold M
      by_cases e : i < n
      · rw [if_pos e,ext_var _ _ _ e]
        exact (raw_var _ _ e).symm
      · by_cases h : i=n
        · subst i
          simp [ext_tag,b_fixed]
        · have hh : i=n+1 ∨ i=n+2 := by simp at hi; omega
          rcases hh with e' | e' <;> rw [e'] <;>
            simp [e,h,b_fixed,show ¬ n+1<n by omega,show ¬ n+2<n by omega,show n+1≠n by omega,show n+2≠n by omega]
          · exact ext_const [] z true false
          · exact ext_const [] z true true
  | append_singleton G g ih =>
    have hP : good (n+3) G := by simpa using good_take hG G.length
    obtain ⟨P,M,h⟩ := ih hP
    obtain ⟨hop,hLen,hBack⟩ := (good_snoc hP g).mp hG
    obtain ⟨Q,a,hQ⟩ := can_op (z:=z) h.goodP g.op hop (g.inputs.map M) (by simpa) (by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact h.st i (hBack i hi))
    let last := n+3+G.length
    let M' (i : Nat) := if i=last then a else M i
    have i_bound (i : Nat) (hi : i<n+3+(G++[g]).length) (e : i≠last) : i<last := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hi
      unfold last at *
      omega
    refine ⟨Q,M',⟨hQ.goodQ,?_,?_,?_,?_⟩⟩
    · have e := h.pay
      have w := hQ.pay
      simp
      omega
    · intro i hi
      by_cases e : i=last
      · simpa [M',e] using hQ.store
      · simpa [M',e] using hQ.grow.store_mono (h.st i (i_bound i hi e))
    · intro i hi x
      by_cases e : i=last
      · subst i
        simp only [M',if_pos rfl]
        rw [hQ.old,show last=(ext x false).length+G.length by rw [ext_len],val_snoc]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left (fun j hj => h.old j (hBack j hj) x)
      · have hb := i_bound i hi e
        rw [show M' i=M i by simp [M',e],val_keep (List.prefix_append G [g]) (by rw [ext_len]; exact hb),
          h.old i hb x,hQ.grow.keepA (h.st i hb)]
    · intro i hi
      by_cases e : i=last
      · subst i
        simp only [M',if_pos rfl]
        rw [hQ.dup,show last=(ext z true).length+G.length by rw [ext_len],val_snoc]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left (fun j hj => h.dup j (hBack j hj))
      · have hb := i_bound i hi e
        rw [show M' i=M i by simp [M',e],val_keep (List.prefix_append G [g]) (by rw [ext_len]; exact hb),
          h.dup i hb,hQ.grow.keepB h.goodP (h.st i hb)]

def span (n : Nat) (E : List Gate) := n+3+E.length

structure Port {n : Nat} (z : Fin n → Bool) (E : List Gate) (i : Nat)
    (f : (Fin n → Bool) → Bool) (d : Bool) : Prop where
  bound : i < span n E
  old : ∀ x, val E (ext x false) i = f x
  dup : val E (ext z true) i = d

theorem Port.retain {n : Nat} {z : Fin n → Bool} {E E' : List Gate} {i : Nat} {f : (Fin n → Bool) → Bool}
    {d : Bool} (h : Port z E i f d) (he : E <+: E') : Port z E' i f d :=
  ⟨h.bound.trans_le (Nat.add_le_add_left he.length_le _),
    fun x => (val_keep he (by rw [ext_len]; exact h.bound)).trans (h.old x),
    (val_keep he (by rw [ext_len]; exact h.bound)).trans h.dup⟩

theorem tagPort {n : Nat} (z : Fin n → Bool) (E : List Gate) : Port z E n (fun _ => false) true :=
  ⟨by unfold span; omega,fun x => ext_tag E x false,ext_tag E z true⟩

theorem Port.put {n : Nat} {z : Fin n → Bool} {E : List Gate} (hG : good (n+3) E) (g : Gate)
    (ho : opGood g.op) (hl : g.inputs.length≤2) (hb : ∀ a∈g.inputs,a < span n E) :
    good (n+3) (E++[g]) ∧ Port z (E++[g]) (span n E)
      (fun x => g.op.eval (g.inputs.map (val E (ext x false))))
      (g.op.eval (g.inputs.map (val E (ext z true)))) := by
  refine ⟨(good_snoc hG g).mpr ⟨ho,hl,hb⟩,⟨?_,?_,?_⟩⟩
  · simp only [span,List.length_append,List.length_cons,List.length_nil]
    omega
  · intro x
    simpa only [ext_len,span] using val_snoc E (ext x false) g
  · simpa only [ext_len,span] using val_snoc E (ext z true) g

def inverseFee (L : Finset Nat) := if L.Nonempty then 1 else 0

theorem inverse_build {n : Nat} (z : Fin n → Bool) (L : Finset Nat) :
    ∃ E : List Gate, good (n+3) E ∧ E.length = inverseFee L ∧
      (L.Nonempty → Port z E (n+3) (fun _ => true) false) := by
  by_cases h : L.Nonempty
  · let g : Gate := ⟨.not,[n]⟩
    have he : ∀ a∈g.inputs, a < span n [] := by simp [g,span]
    have k := Port.put (z:=z) (good_empty (n+3)) g (Or.inr (Or.inr rfl)) (by simp [g]) he
    refine ⟨[g],k.1,by simp [inverseFee,h],?_⟩
    intro _
    simpa [g,span,GateOp.eval,ext_tag] using k.2
  · exact ⟨[],good_empty _,by simp [inverseFee,h],fun hh => (h hh).elim⟩

def feeAt (H L : Finset Nat) (a : Nat) := (if a∈H then 1 else 0)+(if a∈L then 1 else 0)
def feeTo (H L : Finset Nat) (k : Nat) := ∑ a∈Finset.range k,feeAt H L a

theorem fee_more (H L : Finset Nat) (a : Nat) :
    feeTo H L (a+1) = feeTo H L a + feeAt H L a := Finset.sum_range_succ _ _

theorem fee_total {H L : Finset Nat} {k : Nat} (b : H ∪ L ⊆ Finset.range k) :
    feeTo H L k = H.card+L.card := by
  have hH : (Finset.range k).filter (fun a => a∈H) = H := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨b (Finset.mem_union_left _ h),h⟩⟩
  have hL : (Finset.range k).filter (fun a => a∈L) = L := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨b (Finset.mem_union_right _ h),h⟩⟩
  unfold feeTo feeAt
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,hH,hL]
  simp

structure Slots where
  wire : Nat
  hi : Nat
  lo : Nat

structure Ready {n : Nat} (z : Fin n → Bool) (E : List Gate) (H L : Finset Nat) (a : Nat)
    (j : Slots) (f : (Fin n → Bool) → Bool) (d : Bool) : Prop where
  core : Port z E j.wire f d
  hi : a∈H → Port z E j.hi f true
  lo : a∈L → Port z E j.lo f false

theorem Ready.retain {n : Nat} {z : Fin n → Bool} {E E' : List Gate} {H L : Finset Nat} {a : Nat}
    {j : Slots} {f : (Fin n → Bool) → Bool} {d : Bool} (h : Ready z E H L a j f d) (he : E <+: E') :
    Ready z E' H L a j f d :=
  ⟨h.core.retain he,fun ha => (h.hi ha).retain he,fun ha => (h.lo ha).retain he⟩

theorem slots_install {n : Nat} {z : Fin n → Bool} {E : List Gate} {H L : Finset Nat} {a i : Nat}
    {f : (Fin n → Bool) → Bool} {d : Bool} (hG : good (n+3) E)
    (inv : L.Nonempty → Port z E (n+3) (fun _ => true) false) (p : Port z E i f d) :
    ∃ E' j, good (n+3) E' ∧ E <+: E' ∧ E'.length ≤ E.length+feeAt H L a ∧
      Ready z E' H L a j f d := by
  have Hh : ∃ E₁ k, good (n+3) E₁ ∧ E <+: E₁ ∧ E₁.length ≤ E.length+(if a∈H then 1 else 0) ∧
      (a∈H → Port z E₁ k f true) := by
    by_cases hh : a∈H
    · let g : Gate := ⟨.or,[i,n]⟩
      have ht := tagPort z E
      have hb : ∀ a∈g.inputs,a < span n E := by simpa [g] using And.intro p.bound ht.bound
      obtain ⟨hg,hport⟩ := Port.put (z:=z) hG g (Or.inr (Or.inl rfl)) (by simp [g]) hb
      refine ⟨E++[g],span n E,hg,List.prefix_append _ _,by simp [hh],fun _ => ⟨hport.bound,?_,?_⟩⟩
      · intro x
        rw [hport.old]
        simp [g,GateOp.eval,p.old,ht.old]
      · rw [hport.dup]
        simp [g,GateOp.eval,ht.dup]
    · exact ⟨E,0,hG,⟨[],by simp⟩,by simp [hh],fun ht => (hh ht).elim⟩
  obtain ⟨E₁,k,hG₁,hpre,hpay,h₁⟩ := Hh
  by_cases hl : a∈L
  · let g : Gate := ⟨.and,[i,n+3]⟩
    have ht := (inv ⟨a,hl⟩).retain hpre
    have px := p.retain hpre
    have hb : ∀ a∈g.inputs,a < span n E₁ := by simpa [g] using And.intro px.bound ht.bound
    obtain ⟨hg,hport⟩ := Port.put (z:=z) hG₁ g (Or.inl rfl) (by simp [g]) hb
    have hq : E₁ <+: E₁++[g] := List.prefix_append _ _
    refine ⟨E₁++[g],⟨i,k,span n E₁⟩,hg,hpre.trans hq,?_,
      ⟨px.retain hq,fun h => (h₁ h).retain hq,fun _ => ⟨hport.bound,?_,?_⟩⟩⟩
    · simp only [feeAt,if_pos hl,List.length_append,List.length_cons,List.length_nil]
      omega
    · intro x
      rw [hport.old]
      simp [g,GateOp.eval,px.old,ht.old]
    · rw [hport.dup]
      simp [g,GateOp.eval,ht.dup]
  · exact ⟨E₁,⟨i,k,0⟩,hG₁,hpre,by simpa [feeAt,hl] using hpay,
      ⟨p.retain hpre,h₁,fun h => (hl h).elim⟩⟩

theorem route {n : Nat} {z : Fin n → Bool} {E T : List Gate} {H L : Finset Nat} {a b : Nat}
    {j : Slots} {f : (Fin n → Bool) → Bool} (h : redirect n H L a b)
    (hp : Ready z E H L a j f (val T (raw z) a)) :
    ∃ k, Port z E k f (val T (raw z) b) := by
  rcases h with rfl | ⟨hh,rfl⟩ | ⟨hl,rfl⟩
  · exact ⟨j.wire,hp.core⟩
  · exact ⟨j.hi, (raw_const T z true).symm ▸ hp.hi hh⟩
  · exact ⟨j.lo, (raw_const T z false).symm ▸ hp.lo hl⟩

theorem install_raw {n : Nat} (z : Fin n → Bool) (H L : Finset Nat) (k : Nat) (hk : k≤n+2) :
    ∃ (E : List Gate) (J : Nat → Slots), good (n+3) E ∧ E.length ≤ inverseFee L + feeTo H L k ∧
      (L.Nonempty → Port z E (n+3) (fun _ => true) false) ∧
      ∀ a < k, Ready z E H L a (J a) (fun x => val [] (raw x) a) (val [] (raw z) a) := by
  induction k with
  | zero =>
    obtain ⟨E,hG,hpay,hInv⟩ := inverse_build z L
    exact ⟨E,fun _ => ⟨0,0,0⟩,hG,by simp [feeTo,hpay],hInv,by simp⟩
  | succ a ih =>
    obtain ⟨E,J,hG,hpay,hInv,hReady⟩ := ih (by omega)
    let r := if a < n then a else a+1
    have hP : Port z E r (fun x => val [] (raw x) a) (val [] (raw z) a) := by
      have hval (x : Fin n → Bool) (t : Bool) : val E (ext x t) r = val [] (raw x) a := by
        by_cases hh : a < n
        · rw [show r=a by simp [r,hh],ext_var _ _ _ hh,raw_var _ _ hh]
        · rw [show r=a+1 by simp [r,hh]]
          have e : a=n ∨ a=n+1 := by omega
          rcases e with rfl | e
          · exact (ext_const E x t false).trans (raw_const [] x false).symm
          · rw [e]
            exact (ext_const E x t true).trans (raw_const [] x true).symm
      exact ⟨by unfold r span; split <;> omega,fun x => hval x false,hval z true⟩
    obtain ⟨E',j,hg,pre,hp,hj⟩ := slots_install (H:=H) (a:=a) hG hInv hP
    refine ⟨E',fun b => if b=a then j else J b,hg,?_,fun h => (hInv h).retain pre,?_⟩
    · rw [fee_more]
      omega
    · intro b hb
      by_cases he : b=a
      · subst b
        simpa using hj
      · simpa only [if_neg he] using (hReady b (by omega)).retain pre

theorem select_ports {n : Nat} (z : Fin n → Bool) {H L : Finset Nat}
    (E G T : List Gate) {A B : List Nat} (h : List.Forall₂ (redirect n H L) A B)
    (ready : ∀ a∈A,∃ j,Ready z E H L a j (fun x => val G (raw x) a) (val T (raw z) a)) :
    ∃ U : List Nat, U.length = A.length ∧ (∀ a∈U,a < span n E) ∧
      (∀ x : Fin n → Bool, U.map (val E (ext x false)) = A.map (val G (raw x))) ∧
      U.map (val E (ext z true)) = B.map (val T (raw z)) := by
  induction h with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl,rfl⟩
  | @cons a b A B hab h ih =>
    obtain ⟨j,hj⟩ := ready a (by simp)
    obtain ⟨i,hi⟩ := route hab hj
    obtain ⟨U,hL,hB,hOld,hDup⟩ := ih (fun a ha => ready a (List.mem_cons_of_mem _ ha))
    exact ⟨i::U,by simp [hL],by simpa using And.intro hi.bound hB,
      fun x => by simp [hi.old,hOld],by simp [hi.dup,hDup]⟩

theorem link_last {n : Nat} {H L : Finset Nat} {G T : List Gate} {g : Gate}
    (h : link n H L (G++[g]) T) :
    ∃ U u, T=U++[u] ∧ link n H L G U ∧ g.op=u.op ∧ List.Forall₂ (redirect n H L) g.inputs u.inputs := by
  unfold link at h
  rw [←List.forall₂_reverse_iff,List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  cases e : T.reverse with
  | nil => rw [e] at h; cases h
  | cons u V =>
    rw [e] at h
    cases h with
    | cons ha hr =>
      have e' := congrArg List.reverse e
      simp only [List.reverse_reverse,List.reverse_cons] at e'
      exact ⟨V.reverse,u,e',by unfold link; simpa only [List.reverse_reverse] using List.rel_reverse hr,ha.1,ha.2⟩

theorem expand_program {n : Nat} (z : Fin n → Bool) (H L : Finset Nat)
    (G T : List Gate) (hG : good (n+2) G) (hTie : link n H L G T) :
    ∃ (E : List Gate) (J : Nat → Slots), good (n+3) E ∧ E.length ≤ G.length+inverseFee L+feeTo H L (n+2+G.length) ∧
      (L.Nonempty → Port z E (n+3) (fun _ => true) false) ∧
      ∀ a < n+2+G.length, Ready z E H L a (J a) (fun x => val G (raw x) a) (val T (raw z) a) := by
  induction G using List.reverseRecOn generalizing T with
  | nil =>
    have e : T=[] := List.forall₂_nil_left_iff.mp hTie
    subst T
    simpa using install_raw z H L (n+2) (Nat.le_refl _)
  | append_singleton G g ih =>
    obtain ⟨T',t,rfl,ht,htOp,htInputs⟩ := link_last hTie
    have hg' : good (n+2) G := by simpa using good_take hG G.length
    obtain ⟨ho,hl,hBack⟩ := (good_snoc hg' g).mp hG
    obtain ⟨E,J,hE,hyp,hInv,hReady⟩ := ih T' hg' ht
    obtain ⟨U,hLen,hB,hO,hD⟩ := select_ports z E G T' htInputs
      (fun a ha => ⟨J a,hReady a (hBack a ha)⟩)
    let g' : Gate := ⟨g.op,U⟩
    let E₁ := E++[g']
    have pre : E <+: E₁ := List.prefix_append _ _
    have hb : ∀ a∈g'.inputs,a<span n E := hB
    obtain ⟨hE₁,hp⟩ := Port.put (z:=z) hE g' ho (by rw [show g'.inputs=U from rfl,hLen]; exact hl) hb
    let a := n+2+G.length
    have hBase : Port z E₁ (span n E) (fun x => val (G++[g]) (raw x) a) (val (T'++[t]) (raw z) a) := by
      refine ⟨hp.bound,fun x => ?_,?_⟩
      · rw [hp.old,show a=(raw x).length+G.length by rw [raw_len],val_snoc]
        exact congrArg g.op.eval (hO x)
      · rw [hp.dup,show a=(raw z).length+T'.length by rw [raw_len,←ht.length_eq],val_snoc]
        simpa only [g',htOp] using congrArg t.op.eval hD
    obtain ⟨E',j,hFinal,hPre,hFee,hJ⟩ := slots_install (H:=H) (a:=a) hE₁ (fun h => (hInv h).retain pre) hBase
    have hFull := pre.trans hPre
    refine ⟨E',fun b => if b=a then j else J b,hFinal,?_,fun h => (hInv h).retain hFull,?_⟩
    · have e : n+2+(G++[g]).length = a+1 := by simp [a,Nat.add_assoc]
      rw [e,fee_more]
      have he : (G++[g]).length = G.length+1 := by simp
      rw [he]
      change E.length ≤ G.length+inverseFee L+feeTo H L a at hyp
      simp only [E₁,List.length_append,List.length_cons,List.length_nil] at hFee
      omega
    · intro b hbb
      by_cases e : b=a
      · subst b
        simpa using hJ
      · have hba : b<a := by simp only [List.length_append,List.length_cons,List.length_nil] at hbb; unfold a at *; omega
        have old (x : Fin n → Bool) : val (G++[g]) (raw x) b = val G (raw x) b :=
          val_keep (List.prefix_append _ _) (by rw [raw_len]; exact hba)
        have dup : val (T'++[t]) (raw z) b = val T' (raw z) b :=
          val_keep (List.prefix_append _ _) (by rw [raw_len,←ht.length_eq]; exact hba)
        simpa only [if_neg e,old,dup] using (hReady b hba).retain hFull

theorem tap_live {n : Nat} {z : Fin n → Bool} {G : List Gate} {P : State} {M : Nat → Mark}
    (h : Sim z G P M) {S : Set (Fin n → Bool)} {a : Nat} (ha : a < n+3+G.length)
    (f : (Fin n → Bool) → Bool) (he : ∀ x∈S, val G (ext x false) a = f x)
    (hz : z ∈ S) (hv : ∃ x∈S, f x ≠ f z) : ∃ i p, M a = .wire i p := by
  cases e : M a with
  | wire i p => exact ⟨i,p,rfl⟩
  | fixed c d =>
    obtain ⟨x,hx,hne⟩ := hv
    have ex := (he x hx).symm.trans (h.old a ha x)
    have ez := (he z hz).symm.trans (h.old a ha z)
    rw [e,a_fixed] at ex ez
    exact False.elim (hne (ex.trans ez.symm))

end

end PEqualNP.Outside.L_lib_2296_aux

theorem PEqualNP.Outside.L_lib_2296 :
    let valid := fun (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C
∀ (n b : Nat) (S : Set (Fin n → Bool)) (z : Fin n → Bool)
    (f g : (Fin n → Bool) → Bool) (u v : Bool),
  let raw := fun (x : Fin n → Bool) => List.ofFn x ++ [false,true]
  let ext := fun (x : Fin n → Bool) (tag : Bool) => List.ofFn x ++ [tag,false,true]
  let holds := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Nat) =>
    ∀ x ∈ S, (C.wires (raw x)).getD p false = f x ∧ (C.wires (raw x)).getD q false = g x
  let enlarged := fun (j : Nat) =>
    ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (n+3+D.size)),
      valid (n+3) D ∧ D.size ≤ j ∧
      (∀ x ∈ S, (D.wires (ext x false)).getD p.val false = f x ∧
        (D.wires (ext x false)).getD q.val false = g x) ∧
      (D.wires (ext z true)).getD p.val false = u ∧ (D.wires (ext z true)).getD q.val false = v
  z ∈ S → (∃ x ∈ S, f x ≠ f z) → (∃ y ∈ S, g y ≠ g z) →
    (enlarged b ↔
      ∃ (C D : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (n+2+C.size))
          (H L : Finset Nat) (p' q' : Nat),
        valid (n+2) C ∧ holds C p.val q.val ∧
        C.size + H.card + L.card + (if L.Nonempty then 1 else 0) ≤ b ∧
        H ∪ L ⊆ Finset.range (n+2+C.size) ∧
        let redirect := fun (a a' : Nat) =>
          a' = a ∨ (a ∈ H ∧ a' = n+1) ∨ (a ∈ L ∧ a' = n)
        List.Forall₂ (fun (a a' : PEqualNP.CircuitLowerBounds.Gate) =>
          a.op = a'.op ∧ List.Forall₂ redirect a.inputs a'.inputs) C.gates D.gates ∧
        redirect p.val p' ∧ redirect q.val q' ∧
        (D.wires (raw z)).getD p' false = u ∧ (D.wires (raw z)).getD q' false = v) := by
  intro valid n b S z f g u v r e holds enlarged hz hf hg
  exact open PEqualNP.Outside.L_lib_2296_aux PEqualNP.CircuitLowerBounds in by
    constructor
    · rintro ⟨E,p,q,hG,hS,hOld,hu,hv⟩
      obtain ⟨P,M,h⟩ := reduce_program z E.gates ((good_iff _ _).mpr hG)
      have pl : p.val < n+3+E.gates.length := p.isLt
      have ql : q.val < n+3+E.gates.length := q.isLt
      obtain ⟨a,j,ha⟩ := tap_live h pl f (fun x hx => (hOld x hx).1) hz hf
      obtain ⟨c,k,hc⟩ := tap_live h ql g (fun x hx => (hOld x hx).2) hz hg
      have hP : stored n P (.wire a j) := ha ▸ h.st p.val pl
      have hQ : stored n P (.wire c k) := hc ▸ h.st q.val ql
      let C : Circuit := ⟨P.G,0⟩
      let D : Circuit := ⟨P.T,0⟩
      refine ⟨C,D,⟨a,hP.1⟩,⟨c,hQ.1⟩,P.H,P.L,alt n (.wire a j),alt n (.wire c k),
        (good_iff _ _).mp h.goodP.legalG,?_,?_,h.goodP.bound,h.goodP.tie,stored_link hP,stored_link hQ,?_,?_⟩
      · intro x hx
        have hA := (h.old p.val pl x).symm.trans (hOld x hx).1
        have hB := (h.old q.val ql x).symm.trans (hOld x hx).2
        rw [ha] at hA
        rw [hc] at hB
        exact ⟨hA,hB⟩
      · apply Nat.le_trans _ (h.pay.trans hS)
        change P.G.length+P.H.card+P.L.card+inverseFee P.L ≤ bill P
        have hNeg : inverseFee P.L ≤ P.neg.toNat := by
          by_cases hL : P.L.Nonempty
          · simp [inverseFee,hL,h.goodP.lower hL]
          · simp [inverseFee,hL]
        exact Nat.add_le_add_left hNeg _
      · have eq := (h.dup p.val pl).symm.trans hu
        rwa [ha] at eq
      · have eq := (h.dup q.val ql).symm.trans hv
        rwa [hc] at eq
    · rintro ⟨C,D,p,q,H,L,p',q',hG,hOld,hCost,hB,hTie,hP,hQ,hu,hv⟩
      have hTie' : link n H L C.gates D.gates := hTie
      obtain ⟨E,J,hE,hS,hInv,hJ⟩ := expand_program z H L C.gates D.gates ((good_iff _ _).mpr hG) hTie'
      obtain ⟨a,ha⟩ := route hP (hJ p.val p.isLt)
      obtain ⟨c,hc⟩ := route hQ (hJ q.val q.isLt)
      let E' : Circuit := ⟨E,0⟩
      refine ⟨E',⟨a,ha.bound⟩,⟨c,hc.bound⟩,(good_iff _ _).mp hE,?_,?_,ha.dup.trans hu,hc.dup.trans hv⟩
      · have hB' : H ∪ L ⊆ Finset.range (n+2+C.gates.length) := hB
        rw [fee_total hB'] at hS
        change E.length ≤ b
        change C.gates.length + H.card + L.card + inverseFee L ≤ b at hCost
        omega
      · intro x hx
        exact ⟨(ha.old x).trans (hOld x hx).1,(hc.old x).trans (hOld x hx).2⟩
