import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2158_aux

open Finset
open scoped Classical
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

noncomputable section

inductive Tree where
  | pin (i : ℕ)
  | con (v : Bool)
  | both (a b : Tree)
  | either (a b : Tree)

def Tree.pins : Tree → List ℕ
  | .pin i => [i]
  | .con _ => []
  | .both a b | .either a b => a.pins ++ b.pins

def Tree.eval (x : ℕ→Bool) : Tree → Bool
  | .pin i => x i
  | .con v => v
  | .both a b => a.eval x && b.eval x
  | .either a b => a.eval x || b.eval x

def Tree.pure : Tree → Prop
  | .pin _ => True
  | .con _ => False
  | .both a b | .either a b => a.pure ∧ b.pure

def Tree.replace (F : Tree) (i : ℕ) (r : Tree) : Tree :=
  match F with
  | .pin j => if j=i then r else .pin j
  | .con v => .con v
  | .both a b => .both (Tree.replace a i r) (Tree.replace b i r)
  | .either a b => .either (Tree.replace a i r) (Tree.replace b i r)

lemma replace_pins (F : Tree) (i : ℕ) (r : Tree) :
    (F.replace i r).pins = F.pins.flatMap (fun j => if j=i then r.pins else [j]) := by
  induction F <;> simp_all [Tree.replace,Tree.pins]
  rename_i j
  by_cases h : j=i <;> simp [h,Tree.pins]

lemma replace_pure (F : Tree) (i : ℕ) (r : Tree) (hr : r.pure) (hf : F.pure) :
    (F.replace i r).pure := by
  induction F <;> simp_all [Tree.replace,Tree.pure]
  split <;> simp [Tree.pure,hr]

lemma replace_eval (F r : Tree) (u : ℕ) (x y : ℕ→Bool) :
    (∀ i∈F.pins, x i = if i=u then r.eval y else y i) →
      F.eval x = (F.replace u r).eval y := by
  induction F with
  | pin i =>
    intro h
    have hh := h i (by simp [Tree.pins])
    by_cases he : i=u <;> simpa [Tree.replace,Tree.eval,he] using hh
  | con => simp [Tree.replace,Tree.eval]
  | both a b ha hb =>
    intro h
    simp only [Tree.eval,Tree.replace]
    rw [ha (fun i hi => h i (List.mem_append_left _ hi)),
      hb (fun i hi => h i (List.mem_append_right _ hi))]
  | either a b ha hb =>
    intro h
    simp only [Tree.eval,Tree.replace]
    rw [ha (fun i hi => h i (List.mem_append_left _ hi)),
      hb (fun i hi => h i (List.mem_append_right _ hi))]

lemma eval_congr (F : Tree) (x y : ℕ→Bool) (h : ∀ i∈F.pins, x i=y i) :
    F.eval x = F.eval y := by
  induction F <;> simp_all [Tree.pins,Tree.eval,List.mem_append]

def body (g : Gate) : Tree :=
  match g.inputs with
  | [] => .con (g.op.eval [])
  | [i] => .pin i
  | i::j::_ => if g.op=GateOp.and then .both (.pin i) (.pin j) else .either (.pin i) (.pin j)

lemma body_eval (g : Gate) (x : ℕ→Bool)
    (ho : g.op=.and ∨ g.op=.or) (hl : g.inputs.length ≤ 2) :
    (body g).eval x = g.op.eval (g.inputs.map x) := by
  rcases g with ⟨op,i⟩
  rcases ho with h | h <;> change op = _ at h <;> subst op
  all_goals rcases i with _ | ⟨a,_|⟨b,_|⟨c,d⟩⟩⟩ <;> try simp_all [body,Tree.eval,GateOp.eval]

lemma body_pins (g : Gate) (i : ℕ) (hi : i∈(body g).pins) : i∈g.inputs := by
  rcases e : g.inputs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [body,e,Tree.pins] at hi
  · simpa [body,e,Tree.pins] using hi
  · by_cases h : g.op=.and <;> simp [body,e,h,Tree.pins] at hi ⊢ <;> tauto

lemma body_small (g : Gate) : (body g).pins.length ≤ 2 := by
  rcases e : g.inputs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [body,e,Tree.pins]
  · simp [body,e,Tree.pins]
  · by_cases h : g.op=.and <;> simp [body,e,h,Tree.pins]

lemma body_pure (g : Gate) (h : (body g).pins.length=2) : (body g).pure := by
  rcases e : g.inputs with _ | ⟨a,_|⟨b,bs⟩⟩
  · simp [body,e,Tree.pins] at h
  · simp [body,e,Tree.pins] at h
  · by_cases he : g.op=.and <;> simp [body,e,he,Tree.pure]

def pinList {k : ℕ} (F : Fin k → Tree) : List ℕ := (List.ofFn F).flatMap Tree.pins
def support {k : ℕ} (F : Fin k → Tree) : Finset ℕ := (pinList F).toFinset

lemma mem_pinList {k : ℕ} {F : Fin k→Tree} {i : ℕ} :
    i∈pinList F ↔ ∃ a : Fin k, i∈(F a).pins := by
  simp [pinList,List.mem_flatMap,List.mem_ofFn]

lemma mem_support {k : ℕ} {F : Fin k→Tree} {i : ℕ} :
    i∈support F ↔ ∃ a : Fin k, i∈(F a).pins := by
  simp [support,mem_pinList]

lemma replaced_list {k : ℕ} (F : Fin k→Tree) (u : ℕ) (r : Tree) :
    pinList (fun a => (F a).replace u r) =
      (pinList F).flatMap (fun j => if j=u then r.pins else [j]) := by
  unfold pinList
  change List.flatMap Tree.pins (List.ofFn ((fun z => z.replace u r) ∘ F)) = _
  rw [←List.map_ofFn,List.flatMap_map,List.flatMap_assoc]
  simp only [Function.comp_def,replace_pins]

lemma replaced_support {k : ℕ} (F : Fin k→Tree) (u : ℕ) (r : Tree) :
    support (fun a => (F a).replace u r) =
      if u ∈ support F then (support F).erase u ∪ r.pins.toFinset else support F := by
  classical
  unfold support
  rw [replaced_list]
  ext i
  simp only [List.mem_toFinset,List.mem_flatMap]
  by_cases h : u∈pinList F
  · rw [if_pos h,mem_union,mem_erase,List.mem_toFinset,List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,hi⟩
      by_cases e : j=u
      · exact Or.inr (by simpa [e] using hi)
      · have e' : i=j := by simpa [e] using hi
        exact Or.inl (e' ▸ ⟨e,hj⟩)
    · rintro (⟨hne,hi⟩ | hr)
      · exact ⟨i,hi,by simp [hne]⟩
      · exact ⟨u,h,by simpa using hr⟩
  · simp only [if_neg h]
    constructor
    · rintro ⟨j,hj,hi⟩
      have hne : j≠u := fun e => h (e ▸ hj)
      have e : i=j := by simpa [hne] using hi
      exact List.mem_toFinset.mpr (e.symm ▸ hj)
    · intro hi
      have hh := List.mem_toFinset.mp hi
      exact ⟨i,hh,by simp [show i≠u from fun e => h (e ▸ hh)]⟩

lemma replaced_len (L : List ℕ) (hL : L.Nodup) (u : ℕ) (r : List ℕ)
    (hi : u∈L) :
    (L.flatMap (fun j => if j=u then r else [j])).length =
      L.length-1+r.length := by
  induction L with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hL
    by_cases e : a=u
    · subst a
      have hmap : l.flatMap (fun j => if j=u then r else [j])=l := by
        calc
          _ = l.flatMap (fun j => [j]) := by
            apply List.flatMap_congr
            intro j hj
            have hne : j≠u := fun e => hL.1 (e ▸ hj)
            simp [hne]
          _ = l := by simp
      simp [hmap,Nat.add_comm]
    · have hl : u∈l := (List.mem_cons.mp hi).resolve_left (Ne.symm e)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,if_neg e,ih hL.2 hl]
      have hp := List.length_pos_of_mem hl
      omega

lemma replace_size {k : ℕ} (F : Fin k → Tree) (u : ℕ) (r : Tree) (hr : r.pins.length≤2) :
    (support (fun a => (F a).replace u r)).card ≤ (support F).card+1 ∧
    ((support (fun a => (F a).replace u r)).card = (support F).card+1 →
      (pinList F).Nodup → (pinList (fun a => (F a).replace u r)).Nodup ∧ r.pins.length=2) := by
  classical
  have hf := replaced_support F u r
  let S := support F
  let R := support (fun a => (F a).replace u r)
  change R = (if u∈S then S.erase u ∪ r.pins.toFinset else S) at hf
  change R.card ≤ S.card+1 ∧
    (R.card=S.card+1 → (pinList F).Nodup → (pinList (fun a => (F a).replace u r)).Nodup ∧ r.pins.length=2)
  have hn : r.pins.toFinset.card ≤ r.pins.length := List.toFinset_card_le _
  by_cases hu : u∈S
  · rw [if_pos hu] at hf
    have hs : 1 ≤ S.card := (card_pos.mpr ⟨u,hu⟩)
    have hle : R.card ≤ S.card-1+r.pins.length := by
      rw [hf]
      exact (card_union_le _ _).trans (by rw [card_erase_of_mem hu]; omega)
    refine ⟨by omega,fun eq nd => ⟨?_, by omega⟩⟩
    have aux := @Multiset.toFinset_card_eq_card_iff_nodup ℕ _ (pinList (fun a => (F a).replace u r) : Multiset ℕ)
    exact aux.mp (show R.card = (pinList (fun a => (F a).replace u r)).length from by
      have hn' : S.card = (pinList F).length := List.toFinset_card_of_nodup nd
      have hm : u∈pinList F := List.mem_toFinset.mp hu
      rw [replaced_list,replaced_len _ nd _ _ hm,←hn']
      omega)
  · rw [if_neg hu] at hf
    rw [hf]
    exact ⟨by omega,fun h => by omega⟩

def circ (gs : List Gate) : Circuit := ⟨gs,0⟩
def wire (gs : List Gate) (x : List Bool) (i : ℕ) : Bool := ((circ gs).wires x).getD i false

lemma wires_len (gs : List Gate) (x : List Bool) :
    ((circ gs).wires x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [circ,Circuit.wires]
  | cons g gs ih =>
    change ((circ gs).wires (x++[g.op.eval (g.inputs.map (fun i => x.getD i false))])).length =
      x.length+(g::gs).length
    rw [ih]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma wire_push (gs : List Gate) (g : Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length+gs.length+1) :
    wire (gs++[g]) x i =
      if i=x.length+gs.length then g.op.eval (g.inputs.map (wire gs x)) else wire gs x i := by
  unfold wire
  have ee : (circ (gs++[g])).wires x =
      (circ gs).wires x ++ [g.op.eval (g.inputs.map (wire gs x))] := by
    unfold wire circ Circuit.wires
    rw [List.foldl_append]
    rfl
  rw [ee]
  by_cases h : i=x.length+gs.length
  · rw [if_pos h,List.getD_append_right]
    · simp [h,wires_len] <;> rfl
    · rw [wires_len,h]
  · rw [if_neg h,List.getD_append]
    rw [wires_len]
    omega

lemma fresh_compile {r k : ℕ} (gs : List Gate)
    (hg : ReadsBack r (circ gs))
    (hw : ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (F : Fin k→Tree) (hb : ∀ i j, j∈(F i).pins → j<r+gs.length) :
    ∃ U : Fin k → Tree,
      (∀ x : List Bool, x.length=r → ∀ i, (U i).eval (fun j => x.getD j false) = (F i).eval (wire gs x)) ∧
      (∀ i j, j∈(U i).pins → j<r) ∧ (support U).card ≤ (support F).card+gs.length ∧
      ((support U).card=(support F).card+gs.length → (pinList F).Nodup →
        (∀ i, (F i).pure) → (pinList U).Nodup ∧ ∀ i, (U i).pure) := by
  induction gs using List.reverseRecOn generalizing F with
  | nil =>
    exact ⟨F,fun _ _ _ => rfl,by simpa using hb,by simp,fun _ h hp => ⟨h,hp⟩⟩
  | append_singleton gs g ih =>
    let a := r+gs.length
    let E (i : Fin k) := (F i).replace a (body g)
    have skip : ReadsBack r (circ gs) := by
      intro j hj z hz
      apply hg j (by simp [circ] at hj ⊢; omega) z
      have e : gateAt (circ (gs++[g])) j=gateAt (circ gs) j := by
        unfold gateAt
        exact List.getD_append _ _ _ _ hj
      rwa [e]
    have hold (g' : Gate) (h : g'∈gs) : (g'.op=.and ∨ g'.op=.or) ∧ g'.inputs.length≤2 :=
      hw g' (List.mem_append_left _ h)
    have good := hw g (List.mem_append_right _ (by simp))
    have past : ∀ j∈(body g).pins,j<a := by
      intro j hj
      have h := hg gs.length (by simp [circ]) j
      apply h
      have H := body_pins _ _ hj
      have e : gateAt (circ (gs++[g])) gs.length=g := by
        unfold gateAt circ
        rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
        rfl
      rwa [e]
    have near (i : Fin k) (j : ℕ) (hj : j∈(E i).pins) : j<r+gs.length := by
      simp only [E,replace_pins,List.mem_flatMap] at hj
      obtain ⟨z,hz,hj⟩ := hj
      by_cases he : z=a
      · exact past j (by simpa [he] using hj)
      · have eq : j=z := by simpa [he] using hj
        have h := hb i z hz
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at h
        omega
    obtain ⟨U,hv,hu,hs,hn⟩ := ih skip hold E near
    obtain ⟨bound,strict⟩ := replace_size F a (body g) (body_small g)
    change (support E).card ≤ (support F).card+1 at bound
    refine ⟨U,?_,hu,?_,?_⟩
    · intro x hx i
      rw [hv x hx i]
      symm
      apply replace_eval
      intro j hj
      have hh : j<x.length+gs.length+1 := by simpa [hx,Nat.add_assoc] using hb i j hj
      simpa [hx,a,body_eval _ _ good.1 good.2] using wire_push gs g x j hh
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      omega
    · intro he nd hp
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at he
      have eq : (support E).card=(support F).card+1 := by omega
      obtain ⟨nd',bin⟩ := strict eq nd
      exact hn (by omega) nd' (fun i => replace_pure _ _ _ (body_pure _ bin) (hp i))

def singleBit (i : ℕ) (q : ℕ) : Bool := decide (q=i)
def twoBits (i j : ℕ) (q : ℕ) : Bool := decide (q=i ∨ q=j)

lemma congr_decide {p q : Prop} [Decidable p] [Decidable q] (h : p↔q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp,h.mp hp]
  · have nq : ¬q := fun hq => hp (h.mpr hq)
    simp [hp,nq]

lemma bits_swap (i j : ℕ) : twoBits i j = twoBits j i := by ext q; simp [twoBits,or_comm]

lemma zero_eval (F : Tree) (hp : F.pure) : F.eval (fun _ => false)=false := by
  induction F <;> simp_all [Tree.eval,Tree.pure]

lemma pure_has_pin (F : Tree) (hp : F.pure) : ∃ i, i∈F.pins := by
  induction F with
  | pin i => exact ⟨i,by simp [Tree.pins]⟩
  | con => exact False.elim hp
  | both A B ha hb =>
    obtain ⟨i,hi⟩ := ha hp.1
    exact ⟨i,List.mem_append_left _ hi⟩
  | either A B ha hb =>
    obtain ⟨i,hi⟩ := ha hp.1
    exact ⟨i,List.mem_append_left _ hi⟩

lemma mono_eval (F : Tree) {x y : ℕ→Bool}
    (h : ∀ q, x q=true → y q=true) :
    F.eval x=true → F.eval y=true := by
  induction F <;> simp_all [Tree.eval,Bool.and_eq_true,Bool.or_eq_true] <;> tauto

lemma eval_monoL (F : Tree) {i j : ℕ} :
    F.eval (singleBit i)=true → F.eval (twoBits i j)=true := by
  apply mono_eval
  intro q
  simp [singleBit,twoBits]
  tauto

lemma eval_monoR (F : Tree) {i j : ℕ} :
    F.eval (singleBit j)=true → F.eval (twoBits i j)=true := by
  rw [bits_swap]
  exact eval_monoL _

lemma dropL (F : Tree) {i j : ℕ} (h : i∉F.pins) :
    F.eval (twoBits i j) = F.eval (singleBit j) := by
  apply eval_congr
  intro q hq
  have hn : q≠i := fun e => h (e ▸ hq)
  simp [twoBits,singleBit,hn]

lemma dropR (F : Tree) {i j : ℕ} (h : j∉F.pins) :
    F.eval (twoBits i j) = F.eval (singleBit i) := by
  rw [bits_swap]
  exact dropL _ h

lemma has_single (F : Tree) (hp : F.pure) {j : ℕ} (h : F.eval (singleBit j)=true) :
    j∈F.pins := by
  by_contra hn
  have e : F.eval (singleBit j) = F.eval (fun _ => false) := by
    apply eval_congr
    intro a ha
    have en : a≠j := fun e => hn (e ▸ ha)
    simp [singleBit,en]
  rw [zero_eval F hp,h] at e
  cases e

lemma has_pair (F : Tree) {i j : ℕ}
    (h₁ : F.eval (singleBit i)=false) (h₂ : F.eval (singleBit j)=false)
    (h : F.eval (twoBits i j)=true) : i∈F.pins ∧ j∈F.pins := by
  constructor
  · by_contra hn
    rw [dropL F hn,h₂] at h
    cases h
  · by_contra hn
    rw [dropR F hn,h₁] at h
    cases h

lemma switch_pair (F : Tree) (hp : F.pure) (hd : F.pins.Nodup) (i j j' : ℕ) :
    F.eval (singleBit i)=false →
    F.eval (singleBit j)=false →
    F.eval (singleBit j')=false →
    F.eval (twoBits i j)=true →
    F.eval (twoBits i j')=true →
    ∀ r, F.eval (twoBits r j)=F.eval (twoBits r j') := by
  induction F with
  | pin a =>
    simp [Tree.eval,singleBit,twoBits]
    tauto
  | con => exact hp.elim
  | both A B aIH bIH =>
    intro _ _ _ h h' r
    obtain ⟨_,_,disj⟩ := List.nodup_append'.mp hd
    obtain ⟨a,b⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
    obtain ⟨a',b'⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h'
    by_cases hi : i∈A.pins
    · have hB : i∉B.pins := fun h => List.disjoint_left.mp disj hi h
      have s : B.eval (singleBit j)=true := (dropL B hB).symm.trans b
      have s' : B.eval (singleBit j')=true := (dropL B hB).symm.trans b'
      have e : j∉A.pins := fun h => List.disjoint_left.mp disj h (has_single B hp.2 s)
      have e' : j'∉A.pins := fun h => List.disjoint_left.mp disj h (has_single B hp.2 s')
      simp only [Tree.eval,dropR A e,dropR A e',eval_monoR B s,eval_monoR B s']
    · have s : A.eval (singleBit j)=true := (dropL A hi).symm.trans a
      have s' : A.eval (singleBit j')=true := (dropL A hi).symm.trans a'
      have e : j∉B.pins := List.disjoint_left.mp disj (has_single A hp.1 s)
      have e' : j'∉B.pins := List.disjoint_left.mp disj (has_single A hp.1 s')
      simp only [Tree.eval,dropR B e,dropR B e',eval_monoR A s,eval_monoR A s']
  | either A B aIH bIH =>
    intro hi hj hj' h h' r
    obtain ⟨ad,bd,disj⟩ := List.nodup_append'.mp hd
    obtain ⟨ai,bi⟩ := Bool.or_eq_false_iff.mp hi
    obtain ⟨aj,bj⟩ := Bool.or_eq_false_iff.mp hj
    obtain ⟨aj',bj'⟩ := Bool.or_eq_false_iff.mp hj'
    have orient {v : ℕ} (a : A.eval (singleBit v)=false) (b : B.eval (singleBit v)=false)
        (e : (A.eval (twoBits i v) || B.eval (twoBits i v)) = true) :
        if i∈A.pins then A.eval (twoBits i v)=true else B.eval (twoBits i v)=true := by
      by_cases he : i∈A.pins
      · have ee : i∉B.pins := List.disjoint_left.mp disj he
        rw [dropL B ee,b,Bool.or_false] at e
        simpa only [he,if_true] using e
      · rw [dropL A he,a,Bool.false_or] at e
        simpa only [he,if_false] using e
    have s := orient aj bj h
    have s' := orient aj' bj' h'
    by_cases ha : i∈A.pins
    · simp only [ha,if_true] at s s'
      have e : j∉B.pins := List.disjoint_left.mp disj (has_pair A ai aj s).2
      have e' : j'∉B.pins := List.disjoint_left.mp disj (has_pair A ai aj' s').2
      simp only [Tree.eval,dropR B e,dropR B e',aIH hp.1 ad ai aj aj' s s' r]
    · simp only [ha,if_false] at s s'
      have e : j∉A.pins := fun e => List.disjoint_left.mp disj e (has_pair B bi bj s).2
      have e' : j'∉A.pins := fun e => List.disjoint_left.mp disj e (has_pair B bi bj' s').2
      simp only [Tree.eval,dropR A e,dropR A e',bIH hp.2 bd bi bj bj' s s' r]

lemma forest_nodup {k : ℕ} (F : Fin k→Tree) (h : (pinList F).Nodup) (i : Fin k) :
    (F i).pins.Nodup := by
  exact (List.nodup_flatMap.mp h).1 (F i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

lemma forest_disjoint {k : ℕ} {F : Fin k→Tree} (h : (pinList F).Nodup)
    {i j : Fin k} (hne : i≠j) : List.Disjoint (F i).pins (F j).pins := by
  have q := List.pairwise_ofFn.mp (List.nodup_flatMap.mp h).2
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact q hij
  · exact (q hji).symm

def rowLabel {n : ℕ} (i : Fin n) : ℕ := i.val
def colLabel (n : ℕ) {m : ℕ} (j : Fin m) : ℕ := n+j.val

lemma oneEach_len {n m : ℕ} (i : Fin n) (j : Fin m) :
    (PEqualNP.Represents.oneEach i j).length=n+m := by simp [PEqualNP.Represents.oneEach]

lemma oneEach_bits {n m : ℕ} (i : Fin n) (j : Fin m) (w : ℕ) (hw : w<n+m) :
    (PEqualNP.Represents.oneEach i j).getD w false = twoBits (rowLabel i) (colLabel n j) w := by
  unfold PEqualNP.Represents.oneEach
  let a := List.ofFn (fun x : Fin n => decide (x=i))
  let b := List.ofFn (fun x : Fin m => decide (x=j))
  change (a++b).getD w false = _
  have ha : a.length=n := List.length_ofFn
  have hb : b.length=m := List.length_ofFn
  by_cases h : w<n
  · rw [List.getD_append _ _ _ _ (by rwa [ha]),List.getD_eq_getElem a false (by rwa [ha])]
    change (List.ofFn (fun x : Fin n => decide (x=i)))[w] = _
    rw [List.getElem_ofFn]
    have hNe : w≠n+j.val := by omega
    apply congr_decide
    simp [Fin.ext_iff,twoBits,rowLabel,colLabel,hNe]
  · rw [List.getD_append_right _ _ _ _ (by rw [ha]; omega),List.getD_eq_getElem b false (by rw [ha,hb]; omega)]
    change (List.ofFn (fun x : Fin m => decide (x=j)))[w-a.length] = _
    rw [List.getElem_ofFn]
    apply congr_decide
    simp only [Fin.ext_iff,ha,twoBits,rowLabel,colLabel]
    have hn : w≠i.val := by have hi := i.isLt; omega
    simp only [hn,false_or]
    omega

def rowsUsed (n : ℕ) (S : Finset ℕ) := (univ : Finset (Fin n)).filter (fun i => rowLabel i∈S)
def colsUsed (n m : ℕ) (S : Finset ℕ) := (univ : Finset (Fin m)).filter (fun j => colLabel n j∈S)
def rowsMissing (n : ℕ) (S : Finset ℕ) := (univ : Finset (Fin n)).filter (fun i => rowLabel i∉S)
def colsMissing (n m : ℕ) (S : Finset ℕ) := (univ : Finset (Fin m)).filter (fun j => colLabel n j∉S)

lemma catalog {n m : ℕ} (S : Finset ℕ) (h : ∀i∈S,i<n+m) :
    S.card=(rowsUsed n S).card+(colsUsed n m S).card := by
  let R := (rowsUsed n S).image rowLabel
  let C := (colsUsed n m S).image (colLabel n)
  have eq : R∪C=S := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with hr | hc <;> obtain ⟨j,hj,rfl⟩ := mem_image.mp (by assumption)
      · exact (mem_filter.mp hj).2
      · exact (mem_filter.mp hj).2
    · intro hw
      by_cases h₁ : w<n
      · exact mem_union_left _ (mem_image.mpr ⟨⟨w,h₁⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩)
      · let j : Fin m := ⟨w-n,by have := h w hw; omega⟩
        have e : colLabel n j=w := by change n+(w-n)=w; omega
        have hx : colLabel n j∈S := by rwa [e]
        exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩,e⟩)
  have disj : Disjoint R C := by
    apply Finset.disjoint_left.mpr
    intro i hr hc
    obtain ⟨a,_,ha⟩ := mem_image.mp hr
    obtain ⟨b,_,hb⟩ := mem_image.mp hc
    have h := a.isLt
    change a.val=i at ha
    change n+b.val=i at hb
    omega
  calc
    S.card = (R∪C).card := congrArg Finset.card eq.symm
    _ = R.card+C.card := card_union_of_disjoint disj
    _ = _ := by
      congr 1
      · exact card_image_of_injective _ (fun _ _ h => Fin.ext h)
      · apply card_image_of_injective
        intro i j h
        apply Fin.ext
        change n+i.val=n+j.val at h
        omega

lemma original_pins {k : ℕ} (tap : Fin k → ℕ) :
    pinList (fun i => .pin (tap i)) = List.ofFn tap := by
  unfold pinList
  change List.flatMap Tree.pins (List.ofFn (Tree.pin ∘ tap)) = _
  rw [←List.map_ofFn,List.flatMap_map]
  simp [Function.comp_def,Tree.pins]

def Fits {n m : ℕ} (A : Fin n→Fin m→Bool) (k g : ℕ) : Prop :=
  ∃ (C : Circuit) (tap : Fin k → ℕ) (lookup : (Fin k → Bool) → Bool),
    C.size ≤ g ∧ ReadsBack (n+m) C ∧
    (∀ gate∈C.gates, (gate.op=.and ∨ gate.op=.or) ∧ gate.inputs.length≤2) ∧
    (∀ h, tap h<n+m+C.size) ∧
    ∀ i j, lookup (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false)=A i j


def alike {n m : ℕ} (A : Fin n → Fin m → Bool) (i j : Fin n) : Prop :=
  ∀ c, A i c = A j c

def rowClass {n m : ℕ} (A : Fin n → Fin m → Bool) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun r => alike A r i)

def budget {n m : ℕ} (A : Fin n → Fin m → Bool) : ℕ :=
  (n - univ.sup (fun i => (rowClass A i).card)) +
    (m - univ.sup (fun j => (rowClass (fun j i => A i j) j).card))

def Models {n m k : ℕ} (A : Fin n → Fin m → Bool)
    (F : Fin k → Tree) (lookup : (Fin k → Bool) → Bool) : Prop :=
  ∀ i j, lookup (fun s => (F s).eval (twoBits (rowLabel i) (colLabel n j))) = A i j

lemma missing_rows {n m k : ℕ} {A : Fin n → Fin m → Bool} {F : Fin k → Tree}
    {f : (Fin k → Bool) → Bool} (h : Models A F f)
    {i j : Fin n} (hi : rowLabel i ∉ support F) (hj : rowLabel j ∉ support F) :
    alike A i j := by
  intro c
  rw [←h i c, ←h j c]
  congr 1
  funext s
  rw [dropL _ (fun e => hi (mem_support.mpr ⟨s,e⟩)),
    dropL _ (fun e => hj (mem_support.mpr ⟨s,e⟩))]

lemma missing_cols {n m k : ℕ} {A : Fin n → Fin m → Bool} {F : Fin k → Tree}
    {f : (Fin k → Bool) → Bool} (h : Models A F f)
    {i j : Fin m} (hi : colLabel n i ∉ support F) (hj : colLabel n j ∉ support F) :
    alike (fun j i => A i j) i j := by
  intro c
  change A c i = A c j
  rw [←h c i, ←h c j]
  congr 1
  funext s
  rw [dropR _ (fun e => hi (mem_support.mpr ⟨s,e⟩)),
    dropR _ (fun e => hj (mem_support.mpr ⟨s,e⟩))]

lemma missing_le_class {n m : ℕ} (A : Fin n → Fin m → Bool) (S : Finset (Fin n))
    (h : ∀ i ∈ S, ∀ j ∈ S, alike A i j) :
    S.card ≤ univ.sup (fun i => (rowClass A i).card) := by
  by_cases he : S.Nonempty
  · obtain ⟨j,hj⟩ := he
    apply (card_le_card (t := rowClass A j) ?_).trans (le_sup (f := fun i => (rowClass A i).card) (mem_univ j))
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi j hj⟩
  · simp [not_nonempty_iff_eq_empty.mp he]

lemma forest_lower {n m k : ℕ} {A : Fin n → Fin m → Bool} {F : Fin k → Tree}
    {f : (Fin k → Bool) → Bool} (he : Models A F f)
    (hs : ∀ a ∈ support F, a < n+m) : budget A ≤ (support F).card := by
  let R := rowsMissing n (support F)
  let C := colsMissing n m (support F)
  have hR : R.card ≤ univ.sup (fun i => (rowClass A i).card) :=
    missing_le_class A R (fun _ hi _ hj => missing_rows he (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hC : C.card ≤ univ.sup (fun j => (rowClass (fun j i => A i j) j).card) :=
    missing_le_class _ C (fun _ hi _ hj => missing_cols he (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have lr : (rowsUsed n (support F)).card+R.card=n := by
    unfold rowsUsed R rowsMissing
    rw [card_filter_add_card_filter_not]
    simp
  have lc : (colsUsed n m (support F)).card+C.card=m := by
    unfold colsUsed C colsMissing
    rw [card_filter_add_card_filter_not]
    simp
  have hc := catalog (support F) hs
  unfold budget
  omega

lemma fitted {n m k g : ℕ} {A : Fin n → Fin m → Bool} (fe : Fits A k g) :
    budget A ≤ g+k ∧
    (g+k=budget A → ∃ (F : Fin k → Tree) (f : (Fin k → Bool) → Bool),
      Models A F f ∧ (∀ w ∈ support F, w<n+m) ∧ (support F).card=budget A ∧
      (pinList F).Nodup ∧ ∀ s, (F s).pure) := by
  obtain ⟨C,tap,f,hc,hb,hgate,htap,heval⟩ := fe
  let E (i : Fin k) := Tree.pin (tap i)
  have hb0 (i : Fin k) (j : ℕ) (hj : j∈(E i).pins) : j<n+m+C.gates.length := by
    have h : j=tap i := by simpa [E,Tree.pins] using hj
    simpa [h,Circuit.size] using htap i
  obtain ⟨F,hF,lf,sf,nf⟩ := fresh_compile C.gates hb hgate E hb0
  have eval : Models A F f := by
    intro i j
    rw [←heval i j]
    congr 1
    funext s
    have horig := hF (PEqualNP.Represents.oneEach i j) (oneEach_len i j) s
    change (F s).eval (fun w => (PEqualNP.Represents.oneEach i j).getD w false) =
      (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap s) false at horig
    rw [←horig]
    apply eval_congr
    intro w hw
    exact (oneEach_bits i j w (lf s w hw)).symm
  have sup : ∀ w∈support F,w<n+m := by
    intro w hw
    obtain ⟨s,hs⟩ := mem_support.mp hw
    exact lf s w hs
  have hlow := forest_lower eval sup
  have ePin : pinList E=List.ofFn tap := original_pins tap
  have lc : (pinList E).length=k := by simp [ePin]
  have se := List.toFinset_card_le (pinList E)
  change (support E).card≤(pinList E).length at se
  change C.gates.length≤g at hc
  refine ⟨by omega,fun ht => ?_⟩
  have eqF : (support F).card=budget A := by omega
  have eqE : (support E).card=(pinList E).length := by omega
  have nod : (pinList E).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp eqE
  obtain ⟨nd,pure⟩ := nf (by omega) nod (fun _ => trivial)
  exact ⟨F,f,eval,sup,eqF,nd,pure⟩

def value (S : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ S)

lemma value_single (i : ℕ) : value {i} = singleBit i := by
  funext q
  apply congr_decide
  simp

lemma value_pair (i j : ℕ) : value {i,j} = twoBits i j := by
  funext q
  apply congr_decide
  simp

lemma restrict_value (T : Tree) (S : Finset ℕ) :
    T.eval (value S) = T.eval (value (S ∩ T.pins.toFinset)) := by
  apply eval_congr
  intro i hi
  apply congr_decide
  simp [hi]

def lanes : Tree → List (Sum ℕ (Finset ℕ × Finset ℕ))
  | .pin i => [.inl i]
  | .con _ => []
  | .either T U => lanes T ++ lanes U
  | .both T U =>
    let S := T.pins.toFinset.filter (fun i => T.eval (singleBit i) = true)
    let V := U.pins.toFinset.filter (fun i => U.eval (singleBit i) = true)
    if S.Nonempty ∧ V.Nonempty then [.inr (S,V)] else []

def block : Sum ℕ (Finset ℕ × Finset ℕ) → Finset ℕ
  | .inl i => {i}
  | .inr (S,T) => S ∪ T

def active (S : Finset ℕ) : Sum ℕ (Finset ℕ × Finset ℕ) → Prop
  | .inl i => i ∈ S
  | .inr (U,V) => (S ∩ U).Nonempty ∧ (S ∩ V).Nonempty

lemma lanes_sub (T : Tree) (p : Sum ℕ (Finset ℕ × Finset ℕ)) (hp : p ∈ lanes T) :
    block p ⊆ T.pins.toFinset := by
  induction T with
  | pin i =>
    have he : p = Sum.inl i := by simpa [lanes] using hp
    simp [he,block,Tree.pins]
  | con b => simp [lanes] at hp
  | either T U ih₁ ih₂ =>
    simp only [lanes, List.mem_append] at hp
    rcases hp with h | h
    · exact (ih₁ h).trans (by simp [Tree.pins])
    · exact (ih₂ h).trans (by simp [Tree.pins])
  | both T U ih₁ ih₂ =>
    simp only [lanes] at hp
    split_ifs at hp with h
    · obtain rfl := List.mem_singleton.mp hp
      intro i hi
      simp only [block, mem_union, mem_filter] at hi
      simp only [Tree.pins, List.toFinset_append, mem_union]
      exact hi.imp And.left And.left
    · simp at hp

def validLane : Sum ℕ (Finset ℕ × Finset ℕ) → Prop
  | .inl _ => True
  | .inr (S,U) => S.Nonempty ∧ U.Nonempty ∧ Disjoint S U

lemma lanes_valid (T : Tree) (nd : T.pins.Nodup) (p : Sum ℕ (Finset ℕ × Finset ℕ))
    (hp : p ∈ lanes T) : validLane p := by
  induction T with
  | pin i =>
    have he : p = Sum.inl i := by simpa [lanes] using hp
    simp [he,validLane]
  | con b => simp [lanes] at hp
  | either T U ih₁ ih₂ =>
    obtain ⟨hT,hU,_⟩ := List.nodup_append'.mp nd
    rcases List.mem_append.mp hp with h | h
    · exact ih₁ hT h
    · exact ih₂ hU h
  | both T U ih₁ ih₂ =>
    obtain ⟨_,_,hdis⟩ := List.nodup_append'.mp nd
    simp only [lanes] at hp
    split_ifs at hp with h
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨h.1,h.2, Finset.disjoint_left.mpr (fun _ ha hb =>
        List.disjoint_left.mp hdis (by simpa using (mem_filter.mp ha).1)
          (by simpa using (mem_filter.mp hb).1))⟩
    · simp at hp

lemma active_block {S : Finset ℕ} {p : Sum ℕ (Finset ℕ × Finset ℕ)} (hp : active S p) :
    ∃ i ∈ S, i ∈ block p := by
  rcases p with i | ⟨A,B⟩
  · exact ⟨i,hp,by simp [block]⟩
  · obtain ⟨i,hi⟩ := hp.1
    exact ⟨i,(mem_inter.mp hi).1,mem_union_left _ (mem_inter.mp hi).2⟩

lemma small_one (T : Tree) (pure : T.pure) (S U : Finset ℕ)
    (h : (S ∩ U).card ≤ 1) (hs : T.pins.toFinset = U)
    (he : T.eval (value S) = true) :
    ∃ i ∈ S ∩ U, T.eval (singleBit i)=true := by
  rw [restrict_value, hs] at he
  by_cases hn : (S ∩ U).Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hEq : S ∩ U = {i} := Subset.antisymm
      (fun j hj => mem_singleton.mpr (card_le_one.mp h _ hj _ hi)) (singleton_subset_iff.mpr hi)
    rw [hEq,value_single] at he
    exact ⟨i,hi,he⟩
  · have hEq : S ∩ U = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [hEq,show value ∅ = (fun _ => false) by funext q; simp [value],zero_eval T pure] at he
    contradiction

lemma eval_lanes (T : Tree) (nd : T.pins.Nodup) (hp : T.pure)
    (S : Finset ℕ) (hs : S.card ≤ 2) :
    T.eval (value S)=true ↔ ∃ p ∈ lanes T, active S p := by
  induction T with
  | pin i => simp [Tree.eval,value,lanes,active]
  | con b => exact hp.elim
  | either T U ih₁ ih₂ =>
    obtain ⟨hT,hU,_⟩ := List.nodup_append'.mp nd
    change (T.eval (value S) || U.eval (value S)) = true ↔ _
    rw [Bool.or_eq_true,ih₁ hT hp.1,ih₂ hU hp.2]
    simp only [lanes,List.mem_append]
    constructor
    · rintro (⟨p,hp,h⟩ | ⟨p,hp,h⟩)
      · exact ⟨p,Or.inl hp,h⟩
      · exact ⟨p,Or.inr hp,h⟩
    · rintro ⟨p,hp,h⟩
      exact hp.elim (fun hm => Or.inl ⟨p,hm,h⟩) (fun hm => Or.inr ⟨p,hm,h⟩)
  | both T U ih₁ ih₂ =>
    obtain ⟨_,_,hdis⟩ := List.nodup_append'.mp nd
    let TS := T.pins.toFinset.filter (fun i => T.eval (singleBit i) = true)
    let US := U.pins.toFinset.filter (fun i => U.eval (singleBit i) = true)
    change (T.eval (value S) && U.eval (value S)) = true ↔
      ∃ p ∈ (if TS.Nonempty ∧ US.Nonempty then [Sum.inr (TS,US)] else []), active S p
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨hT,hU⟩
      have exists_mem (T : Tree) (hp : T.pure) (hT : T.eval (value S)=true) :
          (S ∩ T.pins.toFinset).Nonempty := by
        by_contra hh
        have he := not_nonempty_iff_eq_empty.mp hh
        rw [restrict_value,he,show value ∅ = (fun _ => false) by funext i; simp [value],
          zero_eval _ hp] at hT
        contradiction
      have hTs := exists_mem T hp.1 hT
      have hUs := exists_mem U hp.2 hU
      have hdis' : Disjoint (S ∩ T.pins.toFinset) (S ∩ U.pins.toFinset) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact List.disjoint_left.mp hdis (by simpa using (mem_inter.mp hi).2)
          (by simpa using (mem_inter.mp hj).2)
      have hsum : (S ∩ T.pins.toFinset).card + (S ∩ U.pins.toFinset).card ≤ 2 := by
        rw [← card_union_of_disjoint hdis']
        exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans hs
      obtain ⟨i,hi,he⟩ := small_one T hp.1 S T.pins.toFinset
        (by have := card_pos.mpr hUs; omega) rfl hT
      obtain ⟨j,hj,hf⟩ := small_one U hp.2 S U.pins.toFinset
        (by have := card_pos.mpr hTs; omega) rfl hU
      have hi' : i ∈ TS := mem_filter.mpr ⟨(mem_inter.mp hi).2,he⟩
      have hj' : j ∈ US := mem_filter.mpr ⟨(mem_inter.mp hj).2,hf⟩
      exact ⟨.inr (TS,US),by simp [show TS.Nonempty ∧ US.Nonempty from ⟨⟨i,hi'⟩,⟨j,hj'⟩⟩],
        ⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).1,hi'⟩⟩,⟨j,mem_inter.mpr ⟨(mem_inter.mp hj).1,hj'⟩⟩⟩
    · rintro ⟨p,hp',he⟩
      split_ifs at hp'
      swap
      · simp at hp'
      obtain rfl := List.mem_singleton.mp hp'
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := he
      have hi' := (mem_filter.mp (mem_inter.mp hi).2).2
      have hj' := (mem_filter.mp (mem_inter.mp hj).2).2
      constructor
      · apply mono_eval T (x := singleBit i) _ hi'
        intro a ha
        have e : a=i := of_decide_eq_true ha
        exact decide_eq_true (e.symm ▸ (mem_inter.mp hi).1)
      · apply mono_eval U (x := singleBit j) _ hj'
        intro a ha
        have e : a=j := of_decide_eq_true ha
        exact decide_eq_true (e.symm ▸ (mem_inter.mp hj).1)

lemma lanes_disjoint (T : Tree) (nd : T.pins.Nodup) :
    (lanes T).Pairwise (fun p q => Disjoint (block p) (block q)) := by
  induction T with
  | pin i => simp [lanes]
  | con b => simp [lanes]
  | both T U ih₁ ih₂ =>
    simp only [lanes]
    split_ifs <;> simp
  | either T U ih₁ ih₂ =>
    obtain ⟨hT,hU,hdis⟩ := List.nodup_append'.mp nd
    simp only [lanes,List.pairwise_append]
    refine ⟨ih₁ hT,ih₂ hU,?_⟩
    intro p hp q hq
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact List.disjoint_left.mp hdis (by simpa using lanes_sub T p hp hi)
      (by simpa using lanes_sub U q hq hj)

lemma lanes_empty_value (T : Tree) (hp : T.pure) (nd : T.pins.Nodup)
    (h : lanes T = []) (S : Finset ℕ) (hs : S.card ≤ 2) :
    T.eval (value S) = false := by
  cases he : T.eval (value S)
  · rfl
  · obtain ⟨i,hi,_⟩ := (eval_lanes T nd hp S hs).mp he
    simp [h] at hi

lemma lane_pair_of_mem (T : Tree) (nd : T.pins.Nodup) (hp : T.pure)
    (p : Finset ℕ × Finset ℕ) (h : Sum.inr p ∈ lanes T) :
    p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 := lanes_valid T nd (.inr p) h

def atom {n m : ℕ} (a : Fin n ⊕ Fin m) : ℕ :=
  a.elim rowLabel (colLabel n)

lemma atom_inj {n m : ℕ} : Function.Injective (atom : Fin n ⊕ Fin m → ℕ) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Fin.ext h)
  · change a.val = n+b.val at h
    omega
  · change n+a.val = b.val at h
    omega
  · change n+a.val = n+b.val at h
    exact congrArg Sum.inr (Fin.ext (by omega))

lemma atom_bound {n m : ℕ} (a : Fin n ⊕ Fin m) : atom a < n+m := by
  rcases a with a | a
  · change a.val < n+m
    omega
  · change n+a.val < n+m
    omega

lemma atom_surj {n m : ℕ} {p : ℕ} (hp : p < n+m) :
    ∃ a : Fin n ⊕ Fin m, atom a = p := by
  by_cases h : p < n
  · exact ⟨.inl ⟨p,h⟩,rfl⟩
  · refine ⟨.inr ⟨p-n,by omega⟩,?_⟩
    change n+(p-n)=p
    omega

lemma block_nonempty (T : Tree) (nd : T.pins.Nodup) (p : Sum ℕ (Finset ℕ × Finset ℕ))
    (hp : p ∈ lanes T) : (block p).Nonempty := by
  rcases p with i | p
  · exact ⟨i,by simp [block]⟩
  · obtain ⟨i,hi⟩ := (lanes_valid T nd (.inr p) hp).1
    exact ⟨i,mem_union_left _ hi⟩

lemma block_unique (T : Tree) (nd : T.pins.Nodup) {a : ℕ} {p q : Sum ℕ (Finset ℕ × Finset ℕ)}
    (hp : p ∈ lanes T) (hq : q ∈ lanes T) (ha : a ∈ block p) (hb : a ∈ block q) :
    p=q := by
  have h (xs : List (Sum ℕ (Finset ℕ × Finset ℕ))) (hh : xs.Pairwise (fun p q => Disjoint (block p) (block q)))
      (hp : p ∈ xs) (hq : q ∈ xs) : p=q := by
    induction xs with
    | nil => simp at hp
    | cons x xs ih =>
      obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hh
      rcases List.mem_cons.mp hp with he | hp'
      · rcases List.mem_cons.mp hq with he' | hq'
        · exact he.trans he'.symm
        · exact (Finset.disjoint_left.mp (hd q hq') (he ▸ ha) hb).elim
      · rcases List.mem_cons.mp hq with he' | hq'
        · exact (Finset.disjoint_left.mp (hd p hp') (he' ▸ hb) ha).elim
        · exact ih ht hp' hq'
  exact h _ (lanes_disjoint T nd) hp hq

lemma eval_pair_from_lanes (T : Tree) (nd : T.pins.Nodup) (pure : T.pure) (a b : ℕ) (hab : a ≠ b) :
    T.eval (twoBits a b) = true ↔
      (Sum.inl a ∈ lanes T) ∨ (Sum.inl b ∈ lanes T) ∨
      ∃ U V, Sum.inr (U,V) ∈ lanes T ∧ (a ∈ U ∧ b ∈ V ∨ a ∈ V ∧ b ∈ U) := by
  rw [← value_pair,eval_lanes T nd pure _ (by simp [hab])]
  constructor
  · rintro ⟨p,hp,h⟩
    rcases p with j | ⟨U,V⟩
    · change j ∈ ({a,b} : Finset ℕ) at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
    · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
      have hdis := (lanes_valid T nd (.inr (U,V)) hp).2.2
      obtain ⟨hi₁,hi₂⟩ := mem_inter.mp hi
      obtain ⟨hj₁,hj₂⟩ := mem_inter.mp hj
      simp only [mem_insert,mem_singleton] at hi₁ hj₁
      refine Or.inr (Or.inr ⟨U,V,hp,?_⟩)
      rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
      · exact (Finset.disjoint_left.mp hdis hi₂ hj₂).elim
      · exact Or.inl ⟨hi₂,hj₂⟩
      · exact Or.inr ⟨hj₂,hi₂⟩
      · exact (Finset.disjoint_left.mp hdis hi₂ hj₂).elim
  · rintro (h | h | ⟨U,V,h,hmem⟩)
    · exact ⟨.inl a,h,by simp [active]⟩
    · exact ⟨.inl b,h,by simp [active]⟩
    · refine ⟨.inr (U,V),h,?_⟩
      rcases hmem with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact ⟨⟨a,by simp [ha]⟩,⟨b,by simp [hb]⟩⟩
      · exact ⟨⟨b,by simp [hb]⟩,⟨a,by simp [ha]⟩⟩

lemma walks_block {k : ℕ} (F : Fin k → Tree) (nd : (pinList F).Nodup)
    {a : ℕ} {h h' : Fin k} {p p' : Sum ℕ (Finset ℕ × Finset ℕ)}
    (hp : p ∈ lanes (F h)) (hp' : p' ∈ lanes (F h')) (ha : a ∈ block p) (ha' : a ∈ block p') :
    h=h' ∧ p=p' := by
  have h₁ : a ∈ (F h).pins := by simpa using lanes_sub _ _ hp ha
  have h₂ : a ∈ (F h').pins := by simpa using lanes_sub _ _ hp' ha'
  have he : h=h' := by
    by_contra hne
    exact List.disjoint_left.mp (forest_disjoint nd hne) h₁ h₂
  subst h'
  exact ⟨rfl,block_unique _ (forest_nodup _ nd _) hp hp' ha ha'⟩

lemma lanes_live {n m k : ℕ} {A : Fin n → Fin m → Bool} {F : Fin k → Tree}
    {f : (Fin k → Bool) → Bool} (hk : 0 < k) (hf : Models A F f)
    (nd : (pinList F).Nodup) (hp : ∀ h, (F h).pure)
    (hs : ∀ w ∈ support F, w<n+m) (hm : (support F).card=budget A) :
    (∀ h, ∃ p, p ∈ lanes (F h)) ∧
    (∀ a ∈ support F, ∃ h p, p ∈ lanes (F h) ∧ a ∈ block p) := by
  have hn (h : Fin k) : lanes (F h) ≠ [] := by
    intro he
    let G := fun d : Fin k => if d=h then Tree.con false else F d
    have hmod : Models A G f := by
      intro i j
      rw [←hf i j]
      congr 1
      funext d
      by_cases hd : d=h
      · subst d
        simp only [G,ite_true,Tree.eval]
        symm
        rw [←value_pair]
        exact lanes_empty_value _ (hp _) (forest_nodup _ nd _) he _ (by
          rcases eq_or_ne (rowLabel i) (colLabel n j) with hh | hh <;> simp [hh])
      · simp [G,hd]
    have hsub : support G ⊆ support F := by
      intro a ha
      obtain ⟨d,hd⟩ := mem_support.mp ha
      by_cases hd' : d=h
      · simp [G,hd',Tree.pins] at hd
      · exact mem_support.mpr ⟨d,by simpa [G,hd'] using hd⟩
    obtain ⟨a,ha⟩ := pure_has_pin (F h) (hp h)
    have hnot : a ∉ support G := by
      intro he
      obtain ⟨d,hd⟩ := mem_support.mp he
      by_cases hd' : d=h
      · simp [G,hd',Tree.pins] at hd
      · exact List.disjoint_left.mp (forest_disjoint nd hd') (by simpa [G,hd'] using hd) ha
    have he' := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun hEq => hnot (hEq.symm ▸ mem_support.mpr ⟨h,ha⟩)⟩)
    have hl := forest_lower hmod (fun a ha => hs a (hsub ha))
    omega
  refine ⟨fun h => List.exists_mem_of_ne_nil _ (hn h),?_⟩
  intro a ha
  by_contra he
  let G : Fin k → Tree := fun h => (F h).replace a (.con false)
  have eq (h : Fin k) (i j : ℕ) : (G h).eval (twoBits i j) = (F h).eval (twoBits i j) := by
    have heval : (G h).eval (twoBits i j) = (F h).eval (value ({i,j} \ {a})) := by
      symm
      apply replace_eval
      intro p hp'
      by_cases hh : p=a
      · subst p
        simp [Tree.eval,value]
      · rw [←value_pair]
        simp only [ite_eq_right hh]
        apply congr_decide
        simp [hh]
    rw [heval,←value_pair]
    have hb (p : Sum ℕ (Finset ℕ × Finset ℕ)) (h : p ∈ lanes (F h)) : a ∉ block p :=
      fun ha' => he ⟨_,p,h,ha'⟩
    apply Bool.eq_iff_iff.mpr
    have hCard : ({i,j} : Finset ℕ).card ≤ 2 := by
      rcases eq_or_ne i j with hh | hh <;> simp [hh]
    have hCut : ({i,j} \ {a} : Finset ℕ).card ≤ 2 :=
      (card_le_card (sdiff_subset : ({i,j} \ {a} : Finset ℕ) ⊆ {i,j})).trans hCard
    rw [eval_lanes _ (forest_nodup _ nd _) (hp _) _
      hCut, eval_lanes _ (forest_nodup _ nd _) (hp _) _ hCard]
    constructor
    · rintro ⟨p,hp',hact⟩
      refine ⟨p,hp',?_⟩
      cases p with
      | inl q => exact (mem_sdiff.mp hact).1
      | inr w =>
        obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hact
        exact ⟨⟨x,mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩⟩,
          ⟨y,mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hy).1).1,(mem_inter.mp hy).2⟩⟩⟩
    · rintro ⟨p,hp',hact⟩
      refine ⟨p,hp',?_⟩
      have hn := hb p hp'
      cases p with
      | inl q =>
        exact mem_sdiff.mpr ⟨hact,fun h₁ => hn (by simpa [block,mem_singleton.mp h₁])⟩
      | inr w =>
        obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hact
        refine ⟨⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).1,?_⟩,(mem_inter.mp hx).2⟩⟩,
          ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hy).1,?_⟩,(mem_inter.mp hy).2⟩⟩⟩
        · intro he'
          have e := mem_singleton.mp he'
          exact hn (mem_union_left _ (e ▸ (mem_inter.mp hx).2))
        · intro he'
          have e := mem_singleton.mp he'
          exact hn (mem_union_right _ (e ▸ (mem_inter.mp hy).2))
  have hmod : Models A G f := by
    intro i j
    rw [←hf i j]
    congr 1
    funext h
    exact eq h _ _
  have hsub : support G ⊆ support F := by
    intro x hx
    obtain ⟨h,hh⟩ := mem_support.mp hx
    simp only [G,replace_pins,List.mem_flatMap] at hh
    obtain ⟨p,hp,hh⟩ := hh
    by_cases hpa : p=a
    · simp [hpa,Tree.pins] at hh
    · have e : x=p := by simpa [hpa] using hh
      exact mem_support.mpr ⟨h,e.symm ▸ hp⟩
  have hnot : a ∉ support G := by
    intro hx
    obtain ⟨h,hh⟩ := mem_support.mp hx
    simp only [G,replace_pins,List.mem_flatMap] at hh
    obtain ⟨p,hp,hh⟩ := hh
    by_cases hpa : p=a
    · simp [hpa,Tree.pins] at hh
    · exact hpa ((by simpa [hpa] using hh : a=p).symm)
  have he' := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun hEq => hnot (hEq.symm ▸ ha)⟩)
  have hl := forest_lower hmod (fun w hw => hs w (hsub hw))
  omega

def allGroups {k : ℕ} (F : Fin k → Tree) : Finset (Finset ℕ × Finset ℕ) :=
  univ.biUnion (fun h => ((lanes (F h)).toFinset.filter (fun p => p.isRight)).image
    (fun p => p.elim (fun _ => (∅,∅)) id))

lemma group_mem {k : ℕ} (F : Fin k → Tree) (p : Finset ℕ × Finset ℕ) :
    p ∈ allGroups F ↔ ∃ h, Sum.inr p ∈ lanes (F h) := by
  simp only [allGroups,mem_biUnion,mem_univ,true_and,mem_image,mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨h,g,⟨hg,hr⟩,he⟩
    cases g with
    | inl i => simp at hr
    | inr q => exact ⟨h,he ▸ hg⟩
  · rintro ⟨h,hp⟩
    exact ⟨h,.inr p,⟨hp,rfl⟩,rfl⟩

lemma group_number {n m k : ℕ} {F : Fin k → Tree} (nd : (pinList F).Nodup)
    (hs : ∀ w ∈ support F, w<n+m) : (allGroups F).card ≤ n+m := by
  have hn (p : allGroups F) : p.val.1.Nonempty := by
    obtain ⟨h,hh⟩ := (group_mem F p.val).mp p.property
    exact (lanes_valid _ (forest_nodup _ nd _) _ hh).1
  let a := fun p : allGroups F => Classical.choose (hn p)
  have ha (p : allGroups F) : a p ∈ p.val.1 := Classical.choose_spec (hn p)
  have ha' (p : allGroups F) : a p < n+m := by
    obtain ⟨h,hh⟩ := (group_mem F p.val).mp p.property
    exact hs _ (mem_support.mpr ⟨h,by
      simpa using lanes_sub _ _ hh (mem_union_left _ (ha p))⟩)
  have hi : Function.Injective (fun p : allGroups F => (⟨a p,ha' p⟩ : Fin (n+m))) := by
    intro p q he
    have e : a p=a q := congrArg Fin.val he
    obtain ⟨h,hp⟩ := (group_mem F p.val).mp p.property
    obtain ⟨h',hq⟩ := (group_mem F q.val).mp q.property
    have ee := walks_block F nd hp hq (mem_union_left _ (ha p))
      (by rw [e]; exact mem_union_left _ (ha q))
    apply Subtype.ext
    exact Sum.inr.inj ee.2
  simpa using Fintype.card_le_of_injective _ hi

def Structured {n m k : ℕ} (A : Fin n → Fin m → Bool) (B : ℕ) : Prop :=
  ∃ (pin : Fin n ⊕ Fin m → Option (Fin k)) (piece : Fin n ⊕ Fin m → Option (Fin (n+m) × Bool)),
    (univ.filter fun a => (pin a).isSome).card = B ∧
    (∀ h, ∃ a, pin a = some h) ∧
    (∀ a h z s, pin a = some h → piece a = some (z,s) →
      ∃ a', pin a' = some h ∧ piece a' = some (z,!s)) ∧
    let on := fun (h : Fin k) (i : Fin n) (j : Fin m) =>
      (pin (.inl i) = some h ∧ piece (.inl i) = none) ∨
      (pin (.inr j) = some h ∧ piece (.inr j) = none) ∨
      (pin (.inl i) = some h ∧ pin (.inr j) = some h ∧
        ∃ z s, piece (.inl i) = some (z,s) ∧ piece (.inr j) = some (z,!s))
    ∀ i j i' j', (∀ h, on h i j ↔ on h i' j') → A i j = A i' j'

lemma forest_structure {n m k : ℕ} {A : Fin n → Fin m → Bool} {F : Fin k → Tree}
    (f : (Fin k → Bool) → Bool) (hk : 0 < k) (he : Models A F f)
    (hs : ∀ w ∈ support F, w<n+m) (hm : (support F).card=budget A)
    (nd : (pinList F).Nodup) (hp : ∀ h, (F h).pure) : Structured (k := k) A (budget A) := by
  let D := Sum ℕ (Finset ℕ × Finset ℕ)
  let good := fun (x : ℕ) (h : Fin k) (p : D) => p ∈ lanes (F h) ∧ x ∈ block p
  let X := Fin n ⊕ Fin m
  let G := allGroups F
  let E : G ↪ Fin (n+m) :=
    ((Fintype.equivFin G).toEmbedding).trans (Fin.castLEEmb (by simpa using group_number nd hs))
  let groupTag (p : Finset ℕ × Finset ℕ) (h : p ∈ G) : Fin (n+m) := E ⟨p,h⟩
  let tag : ℕ → Fin k → D → Option (Fin (n+m) × Bool) := fun x h p =>
    match p with
    | .inl _ => none
    | .inr q =>
      if hq : q ∈ G then some (groupTag q hq, decide (x ∈ q.2)) else none
  let descriptor (x : ℕ) : Option (Fin k × D) :=
    if hx : ∃ h p, good x h p then some ⟨Classical.choose hx, Classical.choose (Classical.choose_spec hx)⟩ else none
  have hdesc (x : ℕ) (h : Fin k) (p : D) :
      descriptor x = some (h,p) ↔ good x h p := by
    unfold descriptor
    split_ifs with hx
    · obtain ⟨hm, hx'⟩ := Classical.choose_spec (Classical.choose_spec hx)
      constructor
      · intro he
        injection he with he
        cases he
        exact ⟨hm,hx'⟩
      · intro hh
        obtain ⟨ha,hb⟩ := walks_block F nd hm hh.1 hx' hh.2
        exact congrArg some (Prod.ext ha hb)
    · exact ⟨fun h => by contradiction,fun h => (hx ⟨_,_,h⟩).elim⟩
  let pin : X → Option (Fin k) := fun a => (descriptor (atom a)).map Prod.fst
  let piece : X → Option (Fin (n+m) × Bool) := fun a =>
    (descriptor (atom a)).bind (fun t => tag (atom a) t.1 t.2)
  have hpind (a : X) (h : Fin k) : pin a = some h ↔ ∃ p, good (atom a) h p := by
    unfold pin
    cases hh : descriptor (atom a) with
    | none =>
      simp only [hh,Option.map_none,reduceCtorEq,false_iff]
      rintro ⟨p,hp⟩
      have he := hh.symm.trans ((hdesc _ _ _).mpr hp)
      contradiction
    | some g =>
      rcases g with ⟨j,p⟩
      simp only [hh,Option.map_some,Option.some.injEq,Prod.fst]
      constructor
      · rintro rfl
        exact ⟨p,(hdesc _ _ _).mp hh⟩
      · rintro ⟨q,hq⟩
        exact (walks_block _ nd ((hdesc _ _ _).mp hh).1 hq.1
          ((hdesc _ _ _).mp hh).2 hq.2).1
  have htag_pair (a : X) (h : Fin k) (p : Finset ℕ × Finset ℕ)
      (hg : good (atom a) h (.inr p)) :
      piece a = some (groupTag p ((group_mem F p).mpr ⟨h,hg.1⟩), decide (atom a ∈ p.2)) := by
    unfold piece
    rw [(hdesc _ _ _).mpr hg]
    have ht : p ∈ G := (group_mem F p).mpr ⟨h,hg.1⟩
    simp only [Option.bind_some,tag,dite_eq_left ht]
  have htag_single (a : X) (h : Fin k) (w : ℕ) (hg : good (atom a) h (.inl w)) :
      piece a = none := by
    unfold piece
    rw [(hdesc _ _ _).mpr hg]
    rfl
  have hstart := lanes_live hk he nd hp hs hm
  have hActive (a : X) : (pin a).isSome ↔ atom a ∈ support F := by
    constructor
    · intro hx
      obtain ⟨h,hh⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨p,hp⟩ := (hpind _ _).mp hh
      exact mem_support.mpr ⟨h,by simpa using lanes_sub _ _ hp.1 hp.2⟩
    · intro hh
      obtain ⟨h,p,hp,hq⟩ := hstart.2 _ hh
      exact Option.isSome_iff_exists.mpr ⟨h,(hpind _ _).mpr ⟨p,hp,hq⟩⟩
  let S := univ.filter (fun a : X => (pin a).isSome)
  have hS : S.image atom = support F := by
    ext a
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (hActive x).mp (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,rfl⟩ := atom_surj (hs _ h)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(hActive _).mpr h⟩,rfl⟩
  have hchoose (h : Fin k) : ∃ a : X, pin a = some h := by
    obtain ⟨p,hp'⟩ := hstart.1 h
    obtain ⟨a,ha⟩ := block_nonempty _ (forest_nodup _ nd _) _ hp'
    have hb := hs a (mem_support.mpr ⟨h,by simpa using lanes_sub _ _ hp' ha⟩)
    obtain ⟨c,rfl⟩ := atom_surj hb
    exact ⟨c,(hpind _ _).mpr ⟨p,hp',ha⟩⟩
  have hlinks (a : X) (h : Fin k) (z : Fin (n+m)) (s : Bool)
      (hh : pin a = some h) (ht : piece a = some (z,s)) :
      ∃ p : Finset ℕ × Finset ℕ, ∃ hg : good (atom a) h (.inr p),
        groupTag p ((group_mem F p).mpr ⟨h,hg.1⟩) = z ∧ decide (atom a ∈ p.2) = s := by
    obtain ⟨p,hp⟩ := (hpind _ _).mp hh
    rcases p with p | p
    · rw [htag_single _ _ _ hp] at ht
      contradiction
    · rw [htag_pair _ _ _ hp] at ht
      exact ⟨p,hp,congrArg Prod.fst (Option.some.inj ht),congrArg Prod.snd (Option.some.inj ht)⟩
  refine ⟨pin,piece,?_,hchoose,?_,?_⟩
  · change S.card=budget A
    rw [←card_image_of_injective S atom_inj,hS,hm]
  · intro a h z s hh ht
    obtain ⟨p,hp,hz,hsgn⟩ := hlinks a h z s hh ht
    have hv := lanes_valid _ (forest_nodup _ nd _) _ hp.1
    have hab := hp.2
    have hp₁ : p.1.Nonempty := hv.1
    have hp₂ : p.2.Nonempty := hv.2.1
    obtain ⟨b,hb,hq⟩ : ∃ b, b ∈ block (.inr p) ∧ decide (b ∈ p.2) = !s := by
      cases s with
      | false =>
        obtain ⟨b,hb⟩ := hp₂
        exact ⟨b,mem_union_right _ hb,by simp [hb]⟩
      | true =>
        obtain ⟨b,hb⟩ := hp₁
        have hn := Finset.disjoint_left.mp hv.2.2 hb
        exact ⟨b,mem_union_left _ hb,by simp [hn]⟩
    have hh' := hs b (mem_support.mpr ⟨h,by simpa using lanes_sub _ _ hp.1 hb⟩)
    obtain ⟨b',rfl⟩ := atom_surj hh'
    have hgood : good (atom b') h (.inr p) := ⟨hp.1,hb⟩
    exact ⟨b',(hpind _ _).mpr ⟨_,hgood⟩,by rw [htag_pair _ _ _ hgood,hz,hq]⟩
  · intro on i j i' j' hiff
    have hbit (h : Fin k) (i : Fin n) (j : Fin m) :
        (F h).eval (twoBits (rowLabel i) (colLabel n j)) = true ↔
        (pin (.inl i) = some h ∧ piece (.inl i) = none) ∨
        (pin (.inr j) = some h ∧ piece (.inr j) = none) ∨
        (pin (.inl i) = some h ∧ pin (.inr j) = some h ∧
          ∃ z s, piece (.inl i) = some (z,s) ∧ piece (.inr j) = some (z,!s)) := by
      rw [eval_pair_from_lanes _ (forest_nodup _ nd _) (hp _) _ _ (by
        change i.val ≠ n+j.val; omega)]
      have single (a : X) :
          Sum.inl (atom a) ∈ lanes (F h) ↔ pin a = some h ∧ piece a = none := by
        constructor
        · intro hs
          have hg : good (atom a) h (.inl (atom a)) := ⟨hs,by simp [block]⟩
          exact ⟨(hpind _ _).mpr ⟨_,hg⟩,htag_single _ _ _ hg⟩
        · rintro ⟨hp,hq⟩
          obtain ⟨p,hg⟩ := (hpind _ _).mp hp
          rcases p with x | p
          · have he : atom a=x := by simpa [block] using hg.2
            rw [he]
            exact hg.1
          · rw [htag_pair _ _ _ hg] at hq
            contradiction
      rw [show rowLabel i = atom (.inl i : X) by rfl, show colLabel n j = atom (.inr j : X) by rfl,
        single, single]
      apply or_congr Iff.rfl
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨U,V,hp,hpair⟩
        have ha : good (atom (.inl i : X)) h (.inr (U,V)) := ⟨hp,hpair.elim
          (fun hh => mem_union_left _ hh.1) (fun hh => mem_union_right _ hh.1)⟩
        have hb : good (atom (.inr j : X)) h (.inr (U,V)) := ⟨hp,hpair.elim
          (fun hh => mem_union_right _ hh.2) (fun hh => mem_union_left _ hh.2)⟩
        have hDis := (lanes_valid _ (forest_nodup _ nd _) _ hp).2.2
        refine ⟨(hpind _ _).mpr ⟨_,ha⟩,(hpind _ _).mpr ⟨_,hb⟩,_,_,htag_pair _ _ _ ha,?_⟩
        rw [htag_pair _ _ _ hb]
        rcases hpair with ⟨hi,hj⟩ | ⟨hi,hj⟩
        · simp [hj,Finset.disjoint_left.mp hDis hi]
        · simp [hi,Finset.disjoint_left.mp hDis hj]
      · rintro ⟨hi,hj,z,s,he,hf⟩
        obtain ⟨p,hp,hpZ,hpS⟩ := hlinks _ _ _ _ hi he
        obtain ⟨q,hq,hqZ,hqS⟩ := hlinks _ _ _ _ hj hf
        have hpg : p ∈ G := (group_mem F p).mpr ⟨_,hp.1⟩
        have hqg : q ∈ G := (group_mem F q).mpr ⟨_,hq.1⟩
        have ht : E (⟨p,hpg⟩ : G) = E (⟨q,hqg⟩ : G) := hpZ.trans hqZ.symm
        have hEq : p=q := congrArg (fun t : G => t.val) (E.injective ht)
        subst q
        refine ⟨p.1,p.2,hp.1,?_⟩
        cases s with
        | false =>
          have h₁ := of_decide_eq_false hpS
          have h₂ := of_decide_eq_true hqS
          exact Or.inl ⟨(mem_union.mp hp.2).resolve_right h₁,h₂⟩
        | true =>
          have h₁ := of_decide_eq_true hpS
          have h₂ := of_decide_eq_false hqS
          exact Or.inr ⟨h₁,(mem_union.mp hq.2).resolve_right h₂⟩
    rw [←he i j,←he i' j']
    congr 1
    funext h
    exact Bool.eq_iff_iff.mpr ((hbit _ _ _).trans ((hiff h).trans (hbit _ _ _).symm))

def joinTree (op : Tree → Tree → Tree) (a : Tree) (l : List Tree) : Tree :=
  l.foldl op a

lemma join_or_len (a : Tree) (l : List Tree) :
    (joinTree .either a l).pins.length = a.pins.length + (l.map (fun t => t.pins.length)).sum := by
  induction l generalizing a with
  | nil => simp [joinTree]
  | cons x xs ih =>
    change (joinTree .either (.either a x) xs).pins.length = _
    rw [ih]
    simp [Tree.pins,Nat.add_assoc]

lemma join_or_eval (a : Tree) (l : List Tree) (x : ℕ → Bool) :
    (joinTree .either a l).eval x = true ↔ a.eval x = true ∨ ∃ t ∈ l, t.eval x = true := by
  induction l generalizing a with
  | nil => simp [joinTree]
  | cons b l ih =>
    change (joinTree .either (.either a b) l).eval x = true ↔ _
    rw [ih]
    simp only [Tree.eval,Bool.or_eq_true,List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨t,ht,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b,Or.inl rfl,h⟩
      · exact Or.inr ⟨t,Or.inr ht,h⟩
    · rintro (h | ⟨t,rfl | ht,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨t,ht,h⟩

lemma join_or_pure (a : Tree) (l : List Tree) (ha : a.pure) (hl : ∀ t ∈ l,t.pure) :
    (joinTree .either a l).pure := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    apply ih (.either a b) ⟨ha,hl _ (by simp)⟩
    exact fun t ht => hl t (List.mem_cons_of_mem _ ht)

lemma join_or_pins (a : Tree) (l : List Tree) (j : ℕ) :
    j ∈ (joinTree .either a l).pins ↔ j ∈ a.pins ∨ ∃ t ∈ l, j ∈ t.pins := by
  induction l generalizing a with
  | nil => simp [joinTree]
  | cons b l ih =>
    change j ∈ (joinTree .either (.either a b) l).pins ↔ _
    rw [ih]
    simp only [Tree.pins,List.mem_append,List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨t,ht,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b,Or.inl rfl,h⟩
      · exact Or.inr ⟨t,Or.inr ht,h⟩
    · rintro (h | ⟨t,rfl | ht,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨t,ht,h⟩

def listTree : List Tree → Tree
  | [] => .con false
  | a::l => joinTree .either a l

lemma list_pure (l : List Tree) (hne : l ≠ []) (h : ∀ t ∈ l,t.pure) :
    (listTree l).pure := by
  rcases l with _ | ⟨a,l⟩
  · exact (hne rfl).elim
  · exact join_or_pure a l (h _ (by simp)) (fun t ht => h t (List.mem_cons_of_mem _ ht))

lemma list_eval (l : List Tree) (x : ℕ → Bool) :
    (listTree l).eval x = true ↔ ∃ t ∈ l,t.eval x = true := by
  rcases l with _ | ⟨a,l⟩
  · simp [listTree,Tree.eval]
  · rw [listTree,join_or_eval]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨t,ht,h⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨t,Or.inr ht,h⟩
    · rintro ⟨t,rfl | ht,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t,ht,h⟩

lemma list_pins (l : List Tree) (i : ℕ) :
    i ∈ (listTree l).pins ↔ ∃ t ∈ l,i ∈ t.pins := by
  rcases l with _ | ⟨a,l⟩
  · simp [listTree,Tree.pins]
  · rw [listTree,join_or_pins]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨t,ht,h⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨t,Or.inr ht,h⟩
    · rintro ⟨t,rfl | ht,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t,ht,h⟩

lemma list_len (l : List Tree) :
    (listTree l).pins.length = (l.map (fun t => t.pins.length)).sum := by
  cases l with
  | nil => rfl
  | cons a l => exact join_or_len a l

def orSet {X : Type} (S : Finset X) (f : X → Tree) : Tree := listTree (S.toList.map f)

lemma orSet_pure {X : Type} {S : Finset X} (hne : S.Nonempty) (f : X → Tree)
    (h : ∀ a ∈ S, (f a).pure) : (orSet S f).pure := by
  apply list_pure
  · obtain ⟨x,hx⟩ := hne
    intro he
    have hm : f x ∈ S.toList.map f := List.mem_map.mpr ⟨x,by simpa using hx,rfl⟩
    rw [he] at hm
    contradiction
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact h x (by simpa using hx)

lemma orSet_eval {X : Type} (S : Finset X) (f : X → Tree) (v : ℕ → Bool) :
    (orSet S f).eval v = true ↔ ∃ a ∈ S,(f a).eval v = true := by
  rw [orSet,list_eval]
  simp only [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨t,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨f a,⟨a,ha,rfl⟩,h⟩

lemma orSet_pins {X : Type} (S : Finset X) (f : X → Tree) (i : ℕ) :
    i ∈ (orSet S f).pins ↔ ∃ a ∈ S,i ∈ (f a).pins := by
  rw [orSet,list_pins]
  simp only [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨t,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨f a,⟨a,ha,rfl⟩,h⟩

lemma orSet_len {X : Type} (S : Finset X) (f : X → Tree) :
    (orSet S f).pins.length = ∑ x ∈ S, (f x).pins.length := by
  rw [orSet,list_len,List.map_map]
  exact Finset.sum_map_toList S (fun t => (f t).pins.length)

def partTree {n m : ℕ} (S : Finset (Fin n ⊕ Fin m))
    (piece : Fin n ⊕ Fin m → Option (Fin (n+m) × Bool)) (key : Option (Fin (n+m))) : Tree :=
  match key with
  | none => orSet (S.filter fun a => piece a = none) (Tree.pin ∘ atom)
  | some z => .both
      (orSet (S.filter fun a => piece a = some (z,false)) (Tree.pin ∘ atom))
      (orSet (S.filter fun a => piece a = some (z,true)) (Tree.pin ∘ atom))

def partKey {n m : ℕ} (p : Option (Fin (n+m) × Bool)) : Option (Fin (n+m)) := p.map Prod.fst

lemma part_members {n m : ℕ} (S : Finset (Fin n ⊕ Fin m))
    (piece : Fin n ⊕ Fin m → Option (Fin (n+m) × Bool)) :
    ∀ key ∈ S.image (fun a => partKey (piece a)),
      (∀ a ∈ S, ∀ z s, piece a = some (z,s) → ∃ b ∈ S,piece b = some (z,!s)) →
      (partTree S piece key).pure := by
  intro key hk hpair
  obtain ⟨a,ha,he⟩ := mem_image.mp hk
  rcases key with _ | z
  · apply orSet_pure
    · use a
      exact mem_filter.mpr ⟨ha,by simpa [partKey] using he⟩
    · exact fun _ _ => trivial
  · cases hp : piece a with
    | none => simp [partKey,hp] at he
    | some p =>
      rcases p with ⟨z',s⟩
      have hz : z'=z := by simpa [partKey,hp] using he
      subst z'
      obtain ⟨b,hb,hq⟩ := hpair a ha z s hp
      change (orSet _ (Tree.pin ∘ atom)).pure ∧ (orSet _ (Tree.pin ∘ atom)).pure
      have ht : ∀ s : Bool, (S.filter fun a => piece a = some (z,s)).Nonempty := by
        intro s'
        cases s <;> cases s'
        · exact ⟨a,mem_filter.mpr ⟨ha,hp⟩⟩
        · exact ⟨b,mem_filter.mpr ⟨hb,hq⟩⟩
        · exact ⟨b,mem_filter.mpr ⟨hb,hq⟩⟩
        · exact ⟨a,mem_filter.mpr ⟨ha,hp⟩⟩
      exact ⟨orSet_pure (ht false) _ (fun _ _ => trivial),orSet_pure (ht true) _ (fun _ _ => trivial)⟩

lemma part_pins {n m : ℕ} (S : Finset (Fin n ⊕ Fin m))
    (piece : Fin n ⊕ Fin m → Option (Fin (n+m) × Bool)) (key : Option (Fin (n+m)))
    (i : ℕ) :
    i ∈ (partTree S piece key).pins ↔ ∃ a ∈ S, partKey (piece a) = key ∧ i=atom a := by
  cases key with
  | none =>
    simp only [partTree,orSet_pins,mem_filter,Function.comp_def,Tree.pins,List.mem_singleton]
    simp [partKey,and_assoc]
  | some z =>
    simp only [partTree,Tree.pins,List.mem_append,orSet_pins,mem_filter,Function.comp_def,List.mem_singleton]
    constructor
    · rintro (⟨a,⟨ha,hp⟩,he⟩ | ⟨a,⟨ha,hp⟩,he⟩) <;> exact ⟨a,ha,by simp [partKey,hp],he⟩
    · rintro ⟨a,ha,hk,he⟩
      cases hp : piece a with
      | none => simp [partKey,hp] at hk
      | some p =>
        rcases p with ⟨z',s⟩
        have hz : z'=z := by simpa [partKey,hp] using hk
        subst z'
        cases s
        · exact Or.inl ⟨a,⟨ha,hp⟩,he⟩
        · exact Or.inr ⟨a,⟨ha,hp⟩,he⟩

lemma part_len {n m : ℕ} (S : Finset (Fin n ⊕ Fin m))
    (piece : Fin n ⊕ Fin m → Option (Fin (n+m) × Bool)) (key : Option (Fin (n+m))) :
    (partTree S piece key).pins.length = (S.filter fun a => partKey (piece a) = key).card := by
  cases key with
  | none => simp [partTree,orSet_len,partKey,Tree.pins]
  | some z =>
    simp only [partTree,Tree.pins,List.length_append,orSet_len,Function.comp_def,List.length_singleton]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    change (S.filter fun a => piece a = some (z,false)).card +
      (S.filter fun a => piece a = some (z,true)).card = _
    have dis : Disjoint (S.filter fun a => piece a = some (z,false))
        (S.filter fun a => piece a = some (z,true)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have h := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
      simp at h
    rw [←card_union_of_disjoint dis]
    congr 1
    ext a
    simp only [mem_union,mem_filter]
    cases hp : piece a with
    | none => simp [hp,partKey]
    | some p =>
      rcases p with ⟨q,s⟩
      cases s <;> simp [hp,partKey]

lemma good_append {r : ℕ} {G : List Gate} (h : ReadsBack r (circ G))
    (q : Gate) (hq : ∀ i∈q.inputs,i < r+G.length) :
    ReadsBack r (circ (G++[q])) := by
  intro i hi u hu
  change i < (G++[q]).length at hi
  by_cases he : i < G.length
  · apply h i he u
    simpa only [gateAt,circ,List.getD_append _ _ _ _ he] using hu
  · have he' : i=G.length := by simp at hi; omega
    subst i
    apply hq
    simpa [gateAt,circ,List.getD_append_right, Nat.sub_self] using hu

lemma monotone_append {G : List Gate} {q : Gate}
    (hG : ∀ a ∈ G, (a.op=.and ∨ a.op=.or) ∧ a.inputs.length ≤ 2)
    (h : (q.op=.and ∨ q.op=.or) ∧ q.inputs.length ≤ 2) :
    ∀ a ∈ G++[q], (a.op=.and ∨ a.op=.or) ∧ a.inputs.length ≤ 2 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hG a ha
  · obtain rfl := List.mem_singleton.mp ha
    exact h

lemma keep_wire (G H : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length+G.length) :
    wire (G++H) x i = wire G x i := by
  induction H using List.reverseRecOn with
  | nil => simp
  | append_singleton H a ih =>
    rw [←List.append_assoc,wire_push _ _ _ _ (by simp; omega),if_neg (by simp; omega),ih]

lemma pure_step {r : ℕ} (T : Tree) (hp : T.pure)
    (hP : ∀ i ∈ T.pins,i<r) (G : List Gate)
    (hb : ReadsBack r (circ G))
    (hg : ∀ a ∈ G, (a.op=.and ∨ a.op=.or) ∧ a.inputs.length ≤ 2) :
    ∃ (H : List Gate) (o : ℕ),
      ReadsBack r (circ (G++H)) ∧
      (∀ a ∈ G++H, (a.op=.and ∨ a.op=.or) ∧ a.inputs.length ≤ 2) ∧
      H.length+1 = T.pins.length ∧ o<r+(G++H).length ∧
      ∀ x : List Bool, x.length=r →
        wire (G++H) x o = T.eval (fun i => x.getD i false) := by
  induction T generalizing G with
  | pin i =>
    have hi := hP i (by simp [Tree.pins])
    refine ⟨[],i,by simpa using hb,by simpa using hg,by simp [Tree.pins],by simp;omega,?_⟩
    intro x hx
    change wire (G++[]) x i = x.getD i false
    rw [List.append_nil]
    have hh := keep_wire [] G x i (by simp [hx,hi])
    rw [List.nil_append] at hh
    rw [hh]
    rfl
  | con b => exact hp.elim
  | both T U ih₁ ih₂ =>
    let op : GateOp := .and
    have he (f : ℕ → Bool) : (T.both U).eval f = op.eval [T.eval f,U.eval f] := by
      simp [op,Tree.eval,GateOp.eval]
    have hg' : op=.and ∨ op=.or := Or.inl rfl
    have ha : (T.both U).pins.length = T.pins.length + U.pins.length := by simp [Tree.pins]
    obtain ⟨H₁,o₁,hr₁,hG₁,hl₁,ho₁,hs₁⟩ := ih₁ hp.1
      (fun i hi => hP i (List.mem_append_left _ hi)) G hb hg
    obtain ⟨H₂,o₂,hr₂,hG₂,hl₂,ho₂,hs₂⟩ := ih₂ hp.2
      (fun i hi => hP i (List.mem_append_right _ hi)) (G++H₁) hr₁ hG₁
    let J := (G++H₁)++H₂
    let q : Gate := ⟨op,[o₁,o₂]⟩
    have hread : ∀ i ∈ q.inputs,i < r+J.length := by
      intro i hi
      simp [q] at hi
      rcases hi with rfl | rfl
      · simp [J] at ho₁ ⊢
        omega
      · exact ho₂
    refine ⟨H₁++H₂++[q],r+J.length,?_,?_,?_,?_,?_⟩
    · simpa [J,List.append_assoc] using good_append hr₂ q hread
    · simpa [J,List.append_assoc] using monotone_append hG₂ (q := q) ⟨hg',by simp [q]⟩
    · simp [ha]; omega
    · simp [J]
    · intro x hx
      have hJ : G ++ (H₁ ++ H₂ ++ [q]) = J ++ [q] := by simp [J,List.append_assoc]
      rw [hJ,wire_push _ _ _ _ (by omega),if_pos (by omega),he]
      have h₁ : wire J x o₁ = T.eval (fun i => x.getD i false) := by
        rw [show J=(G++H₁)++H₂ from rfl,keep_wire _ _ _ _ (by omega),hs₁ x hx]
      have h₂ : wire J x o₂ = U.eval (fun i => x.getD i false) := hs₂ x hx
      simp only [q,List.map_cons,List.map_nil,h₁,h₂]
  | either T U ih₁ ih₂ =>
    let op : GateOp := .or
    have he (f : ℕ → Bool) : (T.either U).eval f = op.eval [T.eval f,U.eval f] := by
      simp [op,Tree.eval,GateOp.eval]
    have hg' : op=.and ∨ op=.or := Or.inr rfl
    have ha : (T.either U).pins.length = T.pins.length + U.pins.length := by simp [Tree.pins]
    obtain ⟨H₁,o₁,hr₁,hG₁,hl₁,ho₁,hs₁⟩ := ih₁ hp.1
      (fun i hi => hP i (List.mem_append_left _ hi)) G hb hg
    obtain ⟨H₂,o₂,hr₂,hG₂,hl₂,ho₂,hs₂⟩ := ih₂ hp.2
      (fun i hi => hP i (List.mem_append_right _ hi)) (G++H₁) hr₁ hG₁
    let J := (G++H₁)++H₂
    let q : Gate := ⟨op,[o₁,o₂]⟩
    have hread : ∀ i ∈ q.inputs,i < r+J.length := by
      intro i hi
      simp [q] at hi
      rcases hi with rfl | rfl
      · simp [J] at ho₁ ⊢
        omega
      · exact ho₂
    refine ⟨H₁++H₂++[q],r+J.length,?_,?_,?_,?_,?_⟩
    · simpa [J,List.append_assoc] using good_append hr₂ q hread
    · simpa [J,List.append_assoc] using monotone_append hG₂ (q := q) ⟨hg',by simp [q]⟩
    · simp [ha]; omega
    · simp [J]
    · intro x hx
      have hJ : G ++ (H₁ ++ H₂ ++ [q]) = J ++ [q] := by simp [J,List.append_assoc]
      rw [hJ,wire_push _ _ _ _ (by omega),if_pos (by omega),he]
      have h₁ : wire J x o₁ = T.eval (fun i => x.getD i false) := by
        rw [show J=(G++H₁)++H₂ from rfl,keep_wire _ _ _ _ (by omega),hs₁ x hx]
      have h₂ : wire J x o₂ = U.eval (fun i => x.getD i false) := hs₂ x hx
      simp only [q,List.map_cons,List.map_nil,h₁,h₂]

lemma compile_forest {r k : ℕ} (F : Fin k → Tree)
    (hp : ∀ i, (F i).pure) (hl : ∀ i x, x ∈ (F i).pins → x<r)
    (G : List Gate) (hG : ReadsBack r (circ G))
    (hg : ∀ a ∈ G, (a.op=.and ∨ a.op=.or) ∧ a.inputs.length ≤ 2) :
    ∃ (H : List Gate) (o : Fin k → ℕ),
      ReadsBack r (circ (G++H)) ∧
      (∀ a ∈ G++H, (a.op=.and ∨ a.op=.or) ∧ a.inputs.length ≤ 2) ∧
      H.length+k = ∑ i, (F i).pins.length ∧
      (∀ i, o i < r+(G++H).length) ∧
      ∀ x : List Bool, x.length=r → ∀ i,
        wire (G++H) x (o i) = (F i).eval (fun j => x.getD j false) := by
  induction k generalizing G with
  | zero =>
    exact ⟨[],Fin.elim0,by simpa using hG,by simpa using hg,by simp,fun i => i.elim0,
      fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨H,o,hb,hq,hcost,hob,he⟩ := pure_step (F 0) (hp 0) (hl 0) G hG hg
    obtain ⟨J,p,hb',hq',hc',ho',he'⟩ := ih (fun i => F i.succ) (fun i => hp i.succ)
      (fun i => hl i.succ) (G++H) hb hq
    refine ⟨H++J,Fin.cons o p,?_,?_,?_,?_,?_⟩
    · simpa [List.append_assoc] using hb'
    · simpa [List.append_assoc] using hq'
    · rw [List.length_append,Fin.sum_univ_succ]
      omega
    · intro i
      cases i using Fin.cases
      · simp [List.length_append,Fin.cons_zero] at hob ⊢
        omega
      · simpa [List.append_assoc] using ho' _
    · intro x hx i
      cases i using Fin.cases
      · rw [Fin.cons_zero,←List.append_assoc,keep_wire _ _ _ _ (by omega),he x hx]
      · simpa [List.append_assoc] using he' x hx _

lemma realize {n m k g : ℕ} (A : Fin n → Fin m → Bool)
    (hbudget : g+k = budget A) (hs : Structured (k := k) A (budget A)) : Fits A k g := by
  obtain ⟨pin,piece,hpins,hall,hpair,hdisc⟩ := hs
  let X := Fin n ⊕ Fin m
  let sets (h : Fin k) : Finset X := univ.filter (fun a => pin a = some h)
  let pts (h : Fin k) := (sets h).image (fun a => partKey (piece a))
  let F (h : Fin k) : Tree := orSet (pts h) (partTree (sets h) piece)
  have hset (a : X) (h : Fin k) : a ∈ sets h ↔ pin a = some h := by simp [sets]
  have hpure (h : Fin k) : (F h).pure := by
    obtain ⟨a,ha⟩ := hall h
    apply orSet_pure
    · exact ⟨_,mem_image.mpr ⟨a,(hset _ _).mpr ha,rfl⟩⟩
    · intro p hp
      apply part_members (sets h) piece p hp
      intro a ha z s hp'
      obtain ⟨b,hb,hb'⟩ := hpair a h z s ((hset _ _).mp ha) hp'
      exact ⟨b,(hset _ _).mpr hb,hb'⟩
  have hbound (h : Fin k) (w : ℕ) (hw : w ∈ (F h).pins) : w < n+m := by
    obtain ⟨p,_,hp⟩ := (orSet_pins (pts h) _ w).mp hw
    obtain ⟨a,_,_,rfl⟩ := (part_pins (sets h) piece p w).mp hp
    exact atom_bound a
  have hsum (h : Fin k) : (F h).pins.length = (sets h).card := by
    change (orSet (pts h) (partTree (sets h) piece)).pins.length = _
    rw [orSet_len]
    simp only [part_len]
    trans ((pts h).biUnion (fun p => (sets h).filter fun a => partKey (piece a)=p)).card
    · symm
      apply card_biUnion
      intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    · congr 1
      ext a
      constructor
      · intro ha
        obtain ⟨p,_,hp⟩ := mem_biUnion.mp ha
        exact (mem_filter.mp hp).1
      · intro ha
        exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hsums : (∑ h, (F h).pins.length) = budget A := by
    simp only [hsum]
    have he : (univ : Finset (Fin k)).biUnion sets = univ.filter (fun a => (pin a).isSome) := by
      ext a
      simp [sets, Option.isSome_iff_exists]
    rw [←hpins,←he,card_biUnion]
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hne (Option.some.inj (((hset _ _).mp ha).symm.trans ((hset _ _).mp hb)))
  let B := fun h (i : Fin n) (j : Fin m) =>
    (pin (.inl i) = some h ∧ piece (.inl i) = none) ∨
    (pin (.inr j) = some h ∧ piece (.inr j) = none) ∨
    (pin (.inl i) = some h ∧ pin (.inr j) = some h ∧
      ∃ z s, piece (.inl i) = some (z,s) ∧ piece (.inr j) = some (z,!s))
  have hb (h : Fin k) (i : Fin n) (j : Fin m) :
      (F h).eval (twoBits (rowLabel i) (colLabel n j)) = true ↔ B h i j := by
    let u : X := .inl i
    let v : X := .inr j
    let x := twoBits (rowLabel i) (colLabel n j)
    have hX (a : X) : x (atom a)=true ↔ a=u ∨ a=v := by
      unfold x twoBits
      rw [decide_eq_true_eq]
      exact or_congr ⟨fun h => atom_inj (show atom a = atom u from h),fun h => congrArg atom h⟩
        ⟨fun h => atom_inj (show atom a = atom v from h),fun h => congrArg atom h⟩
    have hleaf (S : Finset X) :
        (orSet S (Tree.pin ∘ atom)).eval x = true ↔ u∈S ∨ v∈S := by
      rw [orSet_eval]
      simp only [Function.comp_def,Tree.eval,hX]
      constructor
      · rintro ⟨a,ha,rfl | rfl⟩
        · exact Or.inl ha
        · exact Or.inr ha
      · rintro (hu | hv)
        · exact ⟨u,hu,Or.inl rfl⟩
        · exact ⟨v,hv,Or.inr rfl⟩
    change (orSet (pts h) (partTree (sets h) piece)).eval x = true ↔ _
    rw [orSet_eval]
    change (∃ p ∈ pts h, (partTree (sets h) piece p).eval x = true) ↔
      (pin u = some h ∧ piece u = none) ∨ (pin v = some h ∧ piece v = none) ∨
        (pin u = some h ∧ pin v = some h ∧ ∃ z s, piece u = some (z,s) ∧ piece v = some (z,!s))
    constructor
    · rintro ⟨p,hp,ha⟩
      rcases p with _ | z
      · simp only [partTree,hleaf,mem_filter,hset] at ha
        exact ha.elim Or.inl (fun h => Or.inr (Or.inl h))
      · simp only [partTree,Tree.eval,Bool.and_eq_true,hleaf,mem_filter,hset] at ha
        obtain ⟨ha,hb⟩ := ha
        rcases ha with ⟨hu,hU⟩ | ⟨hv,hV⟩ <;> rcases hb with ⟨hu',hU'⟩ | ⟨hv',hV'⟩
        · rw [hU] at hU'
          simp at hU'
        · exact Or.inr (Or.inr ⟨hu,hv',z,false,hU,hV'⟩)
        · exact Or.inr (Or.inr ⟨hu',hv,z,true,hU',hV⟩)
        · rw [hV] at hV'
          simp at hV'
    · rintro (⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq,z,s,hu,hv⟩)
      · refine ⟨none,mem_image.mpr ⟨u,(hset _ _).mpr hp,by simp [partKey,hq]⟩,?_⟩
        exact (hleaf _).mpr (Or.inl (mem_filter.mpr ⟨(hset _ _).mpr hp,hq⟩))
      · refine ⟨none,mem_image.mpr ⟨v,(hset _ _).mpr hp,by simp [partKey,hq]⟩,?_⟩
        exact (hleaf _).mpr (Or.inr (mem_filter.mpr ⟨(hset _ _).mpr hp,hq⟩))
      · refine ⟨some z,mem_image.mpr ⟨u,(hset _ _).mpr hp,by simp [partKey,hu]⟩,?_⟩
        simp only [partTree,Tree.eval,Bool.and_eq_true,hleaf,mem_filter,hset]
        cases s
        · exact ⟨Or.inl ⟨hp,hu⟩,Or.inr ⟨hq,hv⟩⟩
        · exact ⟨Or.inr ⟨hq,hv⟩,Or.inl ⟨hp,hu⟩⟩
  let bits := fun (i : Fin n) (j : Fin m) (h : Fin k) =>
    (F h).eval (twoBits (rowLabel i) (colLabel n j))
  let out := fun v : Fin k → Bool =>
    if ∃ i j, bits i j=v ∧ A i j=true then true else false
  have hmod : Models A F out := by
    intro i j
    change out (bits i j)=A i j
    cases he : A i j
    · have hn : ¬∃ i' j', bits i' j'=bits i j ∧ A i' j'=true := by
        rintro ⟨i',j',hbits,ha⟩
        have hh := hdisc i' j' i j (fun h => by
          change B h i' j' ↔ B h i j
          rw [←hb,←hb]
          exact Iff.of_eq (congrArg (fun b : Bool => b = true) (congrFun hbits h)))
        rw [ha,he] at hh
        contradiction
      simp [out,hn]
    · simp [out,show ∃ i' j', bits i' j'=bits i j ∧ A i' j'=true from ⟨i,j,rfl,he⟩]
  obtain ⟨H,o,hr,hg,hcost,ho,he⟩ := compile_forest F hpure hbound [] (by
    intro i hi
    simp [circ] at hi) (by simp)
  rw [hsums] at hcost
  have hlen : H.length=g := by omega
  refine ⟨circ H,o,out,by simp [circ,Circuit.size,hlen],by simpa using hr,
    by simpa [circ] using hg,by simpa [circ,Circuit.size] using ho,?_⟩
  intro i j
  rw [←hmod i j]
  congr 1
  funext h
  have hh := he (PEqualNP.Represents.oneEach i j) (oneEach_len i j) h
  simp only [List.nil_append] at hh
  change wire H _ _ = _
  rw [hh]
  apply eval_congr
  intro w hw
  exact oneEach_bits i j w (hbound _ _ hw)

end

end PEqualNP.Outside.L_lib_2158_aux

theorem PEqualNP.Outside.L_lib_2158 :
    ∀ (n m k g : ℕ) (A : Fin n → Fin m → Bool),
  0 < n → 0 < m → 0 < k →
  let fits : Prop := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
      (lookup : (Fin k → Bool) → Bool),
    C.size ≤ g ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) C ∧
    (∀ gate ∈ C.gates, (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2) ∧
    (∀ h, tap h < n + m + C.size) ∧
    ∀ i j, lookup (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false) = A i j
  let tr := fun i : Fin n => (Finset.univ.filter fun r => ∀ c, A r c = A i c).card
  let tc := fun j : Fin m => (Finset.univ.filter fun c => ∀ r, A r c = A r j).card
  let B := (n - Finset.univ.sup tr) + (m - Finset.univ.sup tc)
  let Atom := Fin n ⊕ Fin m
  (fits → B ≤ g + k) ∧
  (g + k = B → (fits ↔
    ∃ (pin : Atom → Option (Fin k)) (piece : Atom → Option (Fin (n + m) × Bool)),
      (Finset.univ.filter fun a => (pin a).isSome).card = B ∧
      (∀ h, ∃ a, pin a = some h) ∧
      (∀ a h z s, pin a = some h → piece a = some (z, s) →
        ∃ a', pin a' = some h ∧ piece a' = some (z, !s)) ∧
      let on := fun (h : Fin k) (i : Fin n) (j : Fin m) =>
        (pin (.inl i) = some h ∧ piece (.inl i) = none) ∨
        (pin (.inr j) = some h ∧ piece (.inr j) = none) ∨
        (pin (.inl i) = some h ∧ pin (.inr j) = some h ∧
          ∃ z s, piece (.inl i) = some (z, s) ∧ piece (.inr j) = some (z, !s))
      ∀ i j i' j', (∀ h, on h i j ↔ on h i' j') → A i j = A i' j')) := by
  open PEqualNP.Outside.L_lib_2158_aux in
  intro n m k g A hn hm hk fits tr tc B Atom
  have hB : B = budget A := by
    have hr (i : Fin n) : tr i = (rowClass A i).card := by
      unfold tr rowClass alike
      congr 1
      ext x
      simp only [@Finset.mem_filter]
    have hc (j : Fin m) : tc j = (rowClass (fun j i => A i j) j).card := by
      unfold tc rowClass alike
      congr 1
      ext x
      simp only [@Finset.mem_filter]
    have hre := funext hr
    have hce := funext hc
    change n-Finset.univ.sup tr + (m-Finset.univ.sup tc) = budget A
    unfold budget
    rw [hre,hce]
  have hfit : fits ↔ Fits A k g := Iff.rfl
  constructor
  · intro h
    rw [hB]
    exact (fitted (hfit.mp h)).1
  · intro h
    constructor
    · intro he
      obtain ⟨F,f,hF,hb,hc,hd,hp⟩ := (fitted (hfit.mp he)).2 (h.trans hB)
      rw [hB]
      exact forest_structure f hk hF hb hc hd hp
    · intro he
      apply hfit.mpr
      apply realize A (h.trans hB)
      rw [←hB]
      exact he
