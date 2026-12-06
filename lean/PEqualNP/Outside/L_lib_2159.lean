import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2159_aux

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

def Separate {n m : ℕ} (A : Fin n→Fin m→Bool) : Prop :=
  ∀ i j, i≠j → ∃ a b, a≠b ∧ A i a ≠ A j a ∧ A i b ≠ A j b

lemma separate_of_card {n m : ℕ} (A : Fin n→Fin m→Bool)
    (h : ∀ i j, i≠j → 2 ≤ (univ.filter fun b => A i b ≠ A j b).card) :
    Separate A := by
  intro i j hne
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (h i j hne)
  exact ⟨a,b,hab,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

def Models {n m k : ℕ} (A : Fin n→Fin m→Bool) (row : Fin n→ℕ) (col : Fin m→ℕ)
    (F : Fin k→Tree) (lookup : (Fin k→Bool)→Bool) : Prop :=
  ∀ i j, lookup (fun s => (F s).eval (twoBits (row i) (col j))) = A i j

lemma model_swap {n m k : ℕ} {A : Fin n→Fin m→Bool} {row : Fin n→ℕ} {col : Fin m→ℕ}
    {F : Fin k→Tree} {f : (Fin k→Bool)→Bool} (h : Models A row col F f) :
    Models (fun j i => A i j) col row F f := by
  intro j i
  simpa only [bits_swap (col j) (row i)] using h i j

lemma missing_unique {n m k : ℕ} {A : Fin n→Fin m→Bool} {row : Fin n→ℕ} {col : Fin m→ℕ}
    {F : Fin k→Tree} {f : (Fin k→Bool)→Bool} (h : Models A row col F f) (sep : Separate A)
    {i j : Fin n} (hi : row i∉support F) (hj : row j∉support F) : i=j := by
  by_contra hne
  obtain ⟨a,b,hab,ha,hb⟩ := sep _ _ hne
  apply ha
  rw [←h i a,←h j a]
  congr 1
  funext s
  rw [dropL _ (fun e => hi (mem_support.mpr ⟨s,e⟩)),
    dropL _ (fun e => hj (mem_support.mpr ⟨s,e⟩))]

lemma all_single {n m k : ℕ} {A : Fin n→Fin m→Bool} {row : Fin n→ℕ} {col : Fin m→ℕ}
    {F : Fin k→Tree} {f : (Fin k→Bool)→Bool} (h : Models A row col F f)
    (sepR : Separate A) (sepC : Separate (fun j i => A i j))
    (proper : (pinList F).Nodup) (pure : ∀ s, (F s).pure)
    {u : Fin n} (hu : row u∉support F) {s : Fin k} {i : Fin n} (hi : row i∈(F s).pins) :
    (F s).eval (singleBit (row i))=true := by
  by_contra! bad
  have bs : (F s).eval (singleBit (row i))=false := Bool.eq_false_of_not_eq_true bad
  have hne : i≠u := fun e => hu (mem_support.mpr ⟨s,e ▸ hi⟩)
  obtain ⟨a,b,hab,ha,hb⟩ := sepR i u hne
  have outside (p : Fin k) (hp : p≠s) : row i∉(F p).pins :=
    List.disjoint_left.mp (forest_disjoint proper hp.symm) hi
  have force (j : Fin m) (hj : A i j≠A u j) :
      (F s).eval (twoBits (row i) (col j))=true ∧ (F s).eval (singleBit (col j))=false := by
    have hf : (F s).eval (twoBits (row i) (col j))≠(F s).eval (singleBit (col j)) := by
      intro he
      apply hj
      rw [←h i j,←h u j]
      congr 1
      funext p
      rw [dropL _ (fun e => hu (mem_support.mpr ⟨p,e⟩))]
      by_cases hp : p=s
      · simpa only [hp] using he
      · exact dropL _ (outside p hp)
    have hm := eval_monoR (F s) (i := row i) (j := col j)
    cases e₁ : (F s).eval (twoBits (row i) (col j)) <;>
      cases e₂ : (F s).eval (singleBit (col j)) <;> simp_all
  obtain ⟨ha₁,ha₂⟩ := force a ha
  obtain ⟨hb₁,hb₂⟩ := force b hb
  have sa := (has_pair _ bs ha₂ ha₁).2
  have sb := (has_pair _ bs hb₂ hb₁).2
  have hc := switch_pair (F s) (pure s) (forest_nodup F proper s)
    (row i) (col a) (col b) bs ha₂ hb₂ ha₁ hb₁
  obtain ⟨j,j',_,e,_⟩ := sepC a b hab
  apply e
  change A j a = A j b
  rw [←h j a,←h j b]
  congr 1
  funext p
  by_cases hp : p=s
  · simpa only [hp] using hc (row j)
  · have hd := List.disjoint_left.mp (forest_disjoint proper (Ne.symm hp))
    rw [dropR _ (hd sa),dropR _ (hd sb)]

lemma singleton_eval {k : ℕ} (F : Fin k→Tree) (pure : ∀ s, (F s).pure)
    (sat : ∀ s i, i∈(F s).pins → (F s).eval (singleBit i)=true) (s : Fin k) (i j : ℕ) :
    (F s).eval (twoBits i j) = decide (i∈(F s).pins ∨ j∈(F s).pins) := by
  by_cases h : i∈(F s).pins ∨ j∈(F s).pins
  · rw [decide_eq_true h]
    exact h.elim (fun e => eval_monoL _ (sat s i e)) (fun e => eval_monoR _ (sat s j e))
  · rw [decide_eq_false h]
    have hi : i∉(F s).pins := fun e => h (Or.inl e)
    have hj : j∉(F s).pins := fun e => h (Or.inr e)
    rw [dropR _ hj]
    cases e : (F s).eval (singleBit i)
    · rfl
    · exact (hi (has_single _ (pure s) e)).elim

lemma distinct_active_rows {n m k : ℕ} {A : Fin n→Fin m→Bool} {row : Fin n→ℕ} {col : Fin m→ℕ}
    {F : Fin k→Tree} {f : (Fin k→Bool)→Bool} (h : Models A row col F f) (sep : Separate A)
    (proper : (pinList F).Nodup) (pure : ∀ s, (F s).pure)
    (sat : ∀ s i, i∈(F s).pins → (F s).eval (singleBit i)=true) {s : Fin k} {i j : Fin n}
    (hi : row i∈(F s).pins) (hj : row j∈(F s).pins) : i=j := by
  by_contra he
  obtain ⟨a,b,_,ha,_⟩ := sep i j he
  apply ha
  rw [←h i a,←h j a]
  congr 1
  funext q
  rw [singleton_eval F pure sat,singleton_eval F pure sat]
  by_cases hq : q=s
  · simp [hq,hi,hj]
  · have hd := List.disjoint_left.mp (forest_disjoint proper (Ne.symm hq))
    simp [hd hi,hd hj]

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

lemma omissions {n m k : ℕ} {A : Fin n→Fin m→Bool} {F : Fin k→Tree}
    {f : (Fin k→Bool)→Bool} (hf : Models A rowLabel (colLabel n) F f)
    (spR : Separate A) (spC : Separate (fun j i => A i j))
    (hb : ∀ i ∈ support F,i<n+m) :
    (support F).card+2≥n+m ∧
      ((support F).card+2=n+m → ∃ u : Fin n, ∃ v : Fin m,
        rowLabel u∉support F ∧ colLabel n v∉support F) := by
  let S := support F
  let R := rowsMissing n S
  let C := colsMissing n m S
  have cr : R.card≤1 := by
    apply le_of_not_gt
    intro hh
    obtain ⟨i,j,hi,hj,he⟩ := one_lt_card_iff.mp hh
    exact he (missing_unique hf spR (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have cc : C.card≤1 := by
    apply le_of_not_gt
    intro hh
    obtain ⟨i,j,hi,hj,he⟩ := one_lt_card_iff.mp hh
    exact he (missing_unique (model_swap hf) spC (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have M := catalog S hb
  have lr : (rowsUsed n S).card+R.card=n := by
    unfold rowsUsed R rowsMissing
    rw [card_filter_add_card_filter_not]
    simp
  have lc : (colsUsed n m S).card+C.card=m := by
    unfold colsUsed C colsMissing
    rw [card_filter_add_card_filter_not]
    simp
  change S.card+2 ≥ n+m ∧ (S.card+2=n+m → _)
  refine ⟨by omega,fun e => ?_⟩
  obtain ⟨u,hu⟩ : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv⟩ : C.Nonempty := card_pos.mp (by omega)
  exact ⟨u,v,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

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

lemma fitted_forest {n m k g : ℕ} {A : Fin n→Fin m→Bool}
    (fe : Fits A k g) (ht : g+k+2=n+m)
    (sr : Separate A) (sc : Separate (fun j i => A i j)) :
    ∃ (F : Fin k→Tree) (f : (Fin k→Bool)→Bool) (u : Fin n) (v : Fin m),
      Models A rowLabel (colLabel n) F f ∧
      (∀ w∈support F,w<n+m) ∧ (support F).card=g+k ∧
      (pinList F).Nodup ∧ (∀ s, (F s).pure) ∧ rowLabel u∉support F ∧ colLabel n v∉support F := by
  obtain ⟨C,tap,f,hc,hb,hgate,htap,heval⟩ := fe
  let E (i : Fin k) := Tree.pin (tap i)
  have hb0 (i : Fin k) (j : ℕ) (hj : j∈(E i).pins) : j<n+m+C.gates.length := by
    have h : j=tap i := by simpa [E,Tree.pins] using hj
    simpa [h,Circuit.size] using htap i
  obtain ⟨F,hF,lf,sf,nf⟩ := fresh_compile C.gates hb hgate E hb0
  have eval : Models A rowLabel (colLabel n) F f := by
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
  obtain ⟨le,missing⟩ := omissions eval sr sc sup
  have ePin : pinList E=List.ofFn tap := original_pins tap
  have lc : (pinList E).length=k := by simp [ePin]
  have se := List.toFinset_card_le (pinList E)
  change (support E).card≤(pinList E).length at se
  change C.gates.length≤g at hc
  have eqF : (support F).card=g+k := by omega
  have eqE : (support E).card=(pinList E).length := by omega
  have nod : (pinList E).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp eqE
  obtain ⟨nd,pure⟩ := nf (by omega) nod (fun _ => trivial)
  obtain ⟨u,v,hu,hv⟩ := missing (by omega)
  exact ⟨F,f,u,v,eval,sup,eqF,nd,pure,hu,hv⟩

def Match {n m : ℕ} (A : Fin n→Fin m→Bool) (g : ℕ) : Prop :=
  ∃ (u : Fin n) (v : Fin m) (r : Fin g ↪ Fin n) (c : Fin g ↪ Fin m),
    (∀ a, r a≠u ∧ c a≠v) ∧
    (∀ a, A (r a) (c a)=A (r a) v ∧ A (r a) v=A u (c a)) ∧
    ∀ a b, A (r a) (c b)=A (r b) (c a)

lemma forest_match {n m k g : ℕ} {A : Fin n→Fin m→Bool}
    (sr : Separate A) (sc : Separate (fun j i => A i j))
    (fe : Fits A k g) (hg : g+k+2=n+m) : Match A g := by
  obtain ⟨F,f,u,v,eval,sup,eqF,nd,pure,hu,hv⟩ := fitted_forest fe hg sr sc
  have sat (s : Fin k) (w : ℕ) (hw : w∈(F s).pins) :
      (F s).eval (singleBit w)=true := by
    have lt := sup w (mem_support.mpr ⟨s,hw⟩)
    by_cases hl : w<n
    · exact all_single eval sr sc nd pure hu (show rowLabel ⟨w,hl⟩ ∈ (F s).pins from hw)
    · let j : Fin m := ⟨w-n,by omega⟩
      have e : colLabel n j=w := by change n+(w-n)=w; omega
      rw [←e] at hw ⊢
      exact all_single (model_swap eval) sc sr nd pure hv hw
  have singles := singleton_eval F pure sat
  let SF (s : Fin k) := (F s).pins.toFinset
  let RR (s : Fin k) := rowsUsed n (SF s)
  let CC (s : Fin k) := colsUsed n m (SF s)
  have Rle (s : Fin k) : (RR s).card≤1 := by
    apply le_of_not_gt
    intro he
    obtain ⟨i,j,hi,hj,hn⟩ := one_lt_card_iff.mp he
    exact hn (distinct_active_rows eval sr nd pure sat
      (List.mem_toFinset.mp (mem_filter.mp hi).2) (List.mem_toFinset.mp (mem_filter.mp hj).2))
  have Cle (s : Fin k) : (CC s).card≤1 := by
    apply le_of_not_gt
    intro he
    obtain ⟨i,j,hi,hj,hn⟩ := one_lt_card_iff.mp he
    exact hn (distinct_active_rows (model_swap eval) sc nd pure sat
      (List.mem_toFinset.mp (mem_filter.mp hi).2) (List.mem_toFinset.mp (mem_filter.mp hj).2))
  have cat (s : Fin k) : (SF s).card=(RR s).card+(CC s).card :=
    catalog _ (fun w hw => sup w (mem_support.mpr ⟨s,List.mem_toFinset.mp hw⟩))
  have hpos (s : Fin k) : 0 < (SF s).card := by
    obtain ⟨w,hw⟩ := pure_has_pin _ (pure s)
    exact card_pos.mpr ⟨w,List.mem_toFinset.mpr hw⟩
  let D := univ.filter (fun s : Fin k => (RR s).card=1 ∧ (CC s).card=1)
  have sz (s : Fin k) : (SF s).card=1 + if s∈D then 1 else 0 := by
    have C := cat s
    have R := Rle s
    have L := Cle s
    have H := hpos s
    by_cases he : (RR s).card=1 ∧ (CC s).card=1
    · have e : s∈D := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [if_pos e]
      omega
    · have e : s∉D := fun h => he (mem_filter.mp h).2
      rw [if_neg e]
      omega
  have bs : support F=(univ : Finset (Fin k)).biUnion SF := by
    ext w
    simp [mem_support,SF,mem_biUnion]
  have pairwise : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint SF := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact List.disjoint_left.mp (forest_disjoint nd hne) (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have area : (support F).card=k+D.card := by
    rw [bs,card_biUnion pairwise]
    simp_rw [sz,sum_add_distrib]
    have h : (∑ s : Fin k, if s∈D then 1 else (0:ℕ))=D.card := by
      rw [←sum_filter]
      simp
    simp [h]
  have dCard : D.card=g := by omega
  let E : Fin g ≃ D := Fintype.equivOfCardEq (by simp [dCard])
  have rr (a : Fin g) : ∃ z : Fin n, rowLabel z∈(F (E a)).pins := by
    have h := ((mem_filter.mp (E a).prop).2).1
    obtain ⟨z,hz⟩ : (RR (E a)).Nonempty := card_pos.mp (by omega)
    exact ⟨z,List.mem_toFinset.mp (mem_filter.mp hz).2⟩
  have cc (a : Fin g) : ∃ z : Fin m, colLabel n z∈(F (E a)).pins := by
    have h := ((mem_filter.mp (E a).prop).2).2
    obtain ⟨z,hz⟩ : (CC (E a)).Nonempty := card_pos.mp (by omega)
    exact ⟨z,List.mem_toFinset.mp (mem_filter.mp hz).2⟩
  choose R hR using rr
  choose C hC using cc
  have atR (a : Fin g) (s : Fin k) : rowLabel (R a)∈(F s).pins ↔ s=(E a).val := by
    constructor
    · intro h
      by_contra hne
      exact List.disjoint_left.mp (forest_disjoint nd hne) h (hR a)
    · rintro rfl
      exact hR a
  have atC (a : Fin g) (s : Fin k) : colLabel n (C a)∈(F s).pins ↔ s=(E a).val := by
    constructor
    · intro h
      by_contra hne
      exact List.disjoint_left.mp (forest_disjoint nd hne) h (hC a)
    · rintro rfl
      exact hC a
  have Rin : Function.Injective R := by
    intro a b h
    exact E.injective (Subtype.ext ((atR b _).mp (h ▸ hR a)))
  have Cin : Function.Injective C := by
    intro a b h
    exact E.injective (Subtype.ext ((atC b _).mp (h ▸ hC a)))
  refine ⟨u,v,⟨R,Rin⟩,⟨C,Cin⟩,fun a => ⟨?_,?_⟩,?_,?_⟩
  · intro h
    change R a=u at h
    exact hu (mem_support.mpr ⟨(E a).val,h ▸ hR a⟩)
  · intro h
    change C a=v at h
    exact hv (mem_support.mpr ⟨(E a).val,h ▸ hC a⟩)
  · intro a
    constructor
    · change A (R a) (C a)=A (R a) v
      rw [←eval (R a) (C a),←eval (R a) v]
      congr 1
      funext s
      rw [singles,singles]
      have hn : colLabel n v∉(F s).pins := fun h => hv (mem_support.mpr ⟨s,h⟩)
      simp [atR,atC,hn]
    · change A (R a) v=A u (C a)
      rw [←eval (R a) v,←eval u (C a)]
      congr 1
      funext s
      rw [singles,singles]
      have hr : rowLabel u∉(F s).pins := fun h => hu (mem_support.mpr ⟨s,h⟩)
      have hc : colLabel n v∉(F s).pins := fun h => hv (mem_support.mpr ⟨s,h⟩)
      simp [atR,atC,hr,hc]
  · intro a b
    change A (R a) (C b)=A (R b) (C a)
    rw [←eval (R a) (C b),←eval (R b) (C a)]
    congr 1
    funext s
    rw [singles,singles]
    simp only [atR,atC,or_comm]

def leavesL {n g : ℕ} (u : Fin n) (r : Fin g ↪ Fin n) : Finset (Fin n) :=
  (univ.erase u) \ univ.image r

lemma leaves_count {n g : ℕ} (u : Fin n) (r : Fin g ↪ Fin n) (h : ∀ a,r a≠u) :
    (leavesL u r).card + g + 1 = n := by
  unfold leavesL
  have hs : univ.image r⊆univ.erase u := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨h a,mem_univ _⟩
  have hc := card_le_card hs
  have eq : (univ.image r : Finset (Fin n)).card=g := by
    rw [card_image_of_injective _ r.injective,card_univ,Fintype.card_fin]
  rw [card_sdiff_of_subset hs,eq,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
  rw [eq,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin] at hc
  have hn := u.isLt
  omega

def inputGate {n m g : ℕ} (r : Fin g ↪ Fin n) (c : Fin g ↪ Fin m) (i : Fin g) : Gate :=
  ⟨.or,[rowLabel (r i),colLabel n (c i)]⟩

lemma read_prefix {n m : ℕ} (gs : List Gate) (a : List Bool) (ha : a.length=n+m)
    (i : ℕ) (hi : i<n+m) : wire gs a i=a.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs b ih =>
    rw [wire_push _ _ _ _ (by omega),if_neg (by omega),ih]

lemma read_gate {n m : ℕ} (gs : List Gate) (a : List Bool) (ha : a.length=n+m)
    (hg : ∀ s∈gs, ∀ i∈s.inputs, i<n+m)
    (j : ℕ) (hj : j<gs.length) :
    wire gs a (n+m+j) = gs[j].op.eval (gs[j].inputs.map (fun i => a.getD i false)) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs s ih =>
    have hgs : ∀ p∈gs, ∀ i∈p.inputs, i<n+m :=
      fun p hp => hg p (List.mem_append_left _ hp)
    have hS : ∀ i∈s.inputs, i<n+m := hg s (List.mem_append_right _ (by simp))
    have ht : j≤gs.length := by simp at hj; omega
    rw [wire_push _ _ _ _ (by omega)]
    by_cases he : j=gs.length
    · subst j
      have eq : (gs++[s])[gs.length] = s := by simp
      rw [eq,if_pos (by omega)]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact read_prefix _ _ ha i (hS i hi)
    · have hs : j<gs.length := by omega
      rw [if_neg (by omega),List.getElem_append_left hs,ih hgs hs]

inductive State (g : ℕ) where
  | null
  | pair (a : Fin g)
  | single (a : ℕ)
deriving DecidableEq

def code {g : ℕ} (a b : State g) (z : State g) : Bool :=
  decide (z=a ∨ z=b)

def rState {n g : ℕ} (u : Fin n) (r : Fin g ↪ Fin n) (i : Fin n) : State g :=
  if i=u then .null
  else if h : ∃ a, r a=i then .pair (Classical.choose h)
  else .single (rowLabel i)

def cState {m g : ℕ} (n : ℕ) (v : Fin m) (c : Fin g ↪ Fin m) (j : Fin m) : State g :=
  if j=v then .null
  else if h : ∃ a, c a=j then .pair (Classical.choose h)
  else .single (colLabel n j)

lemma rState_eq {n g : ℕ} {u : Fin n} {r : Fin g ↪ Fin n} (hr : ∀ a,r a≠u)
    (i : Fin n) (a : Fin g) : rState u r i=.pair a ↔ i=r a := by
  unfold rState
  by_cases h : i=u
  · simp only [if_pos h,reduceCtorEq,false_iff]
    exact fun e => hr a (e.symm.trans h)
  · rw [if_neg h]
    split
    · rename_i h'
      have e := Classical.choose_spec h'
      simp only [State.pair.injEq]
      constructor
      · exact fun t => e.symm.trans (congrArg r t)
      · exact fun t => r.injective (e.trans t)
    · rename_i h'
      constructor
      · intro e
        cases e
      · intro e
        exact (h' ⟨a,e.symm⟩).elim

lemma cState_eq {n m g : ℕ} {v : Fin m} {c : Fin g ↪ Fin m} (hc : ∀ a,c a≠v)
    (j : Fin m) (a : Fin g) : cState n v c j=.pair a ↔ j=c a := by
  unfold cState
  by_cases h : j=v
  · simp only [if_pos h,reduceCtorEq,false_iff]
    exact fun e => hc a (e.symm.trans h)
  · rw [if_neg h]
    split
    · rename_i h'
      have e := Classical.choose_spec h'
      simp only [State.pair.injEq]
      constructor
      · exact fun t => e.symm.trans (congrArg c t)
      · exact fun t => c.injective (e.trans t)
    · rename_i h'
      constructor
      · intro e
        cases e
      · intro e
        exact (h' ⟨a,e.symm⟩).elim

lemma rState_single {n g : ℕ} {u i a : Fin n} {r : Fin g ↪ Fin n} (ha : a∈leavesL u r) :
    rState u r i = .single (rowLabel a) ↔ i=a := by
  have hau : a≠u := (mem_erase.mp (mem_sdiff.mp ha).1).1
  have ha' : ¬∃ z,r z=a := fun ⟨z,e⟩ => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨z,mem_univ _,e⟩)
  unfold rState
  by_cases h : i=u
  · simp only [if_pos h,reduceCtorEq,false_iff]
    exact fun e => hau (e.symm.trans h)
  · rw [if_neg h]
    split
    · rename_i h'
      constructor
      · intro e
        cases e
      · intro e
        exact (ha' (e ▸ h')).elim
    · exact ⟨fun e => Fin.ext (State.single.inj e),fun e => congrArg (fun j => State.single (g:=g) (rowLabel j)) e⟩

lemma cState_single {n m g : ℕ} {v j a : Fin m} {c : Fin g ↪ Fin m} (ha : a∈leavesL v c) :
    cState n v c j = .single (colLabel n a) ↔ j=a := by
  have hav : a≠v := (mem_erase.mp (mem_sdiff.mp ha).1).1
  have ha' : ¬∃ z,c z=a := fun ⟨z,e⟩ => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨z,mem_univ _,e⟩)
  unfold cState
  by_cases h : j=v
  · simp only [if_pos h,reduceCtorEq,false_iff]
    exact fun e => hav (e.symm.trans h)
  · rw [if_neg h]
    split
    · rename_i h'
      constructor
      · intro e
        cases e
      · intro e
        exact (ha' (e ▸ h')).elim
    · constructor
      · intro e
        apply Fin.ext
        have h := State.single.inj e
        unfold colLabel at h
        omega
      · rintro rfl
        rfl

lemma rState_no_right {n m g : ℕ} (u : Fin n) (r : Fin g ↪ Fin n) (i : Fin n) (j : Fin m) :
    rState u r i≠.single (colLabel n j) := by
  unfold rState
  split
  · exact fun e => by cases e
  · split
    · exact fun e => by cases e
    · intro e
      have h := State.single.inj e
      unfold rowLabel colLabel at h
      have hi := i.isLt
      omega

lemma cState_no_left {n m g : ℕ} (v : Fin m) (c : Fin g ↪ Fin m) (i : Fin n) (j : Fin m) :
    cState n v c j≠.single (rowLabel i) := by
  unfold cState
  split
  · exact fun e => by cases e
  · split
    · exact fun e => by cases e
    · intro e
      have h := State.single.inj e
      unfold rowLabel colLabel at h
      have hi := i.isLt
      omega

lemma rState_inj {n g : ℕ} {u : Fin n} {r : Fin g ↪ Fin n} (hr : ∀ a,r a≠u) :
    Function.Injective (rState u r) := by
  intro i j e
  by_cases hi : i=u
  · have h : rState u r i = .null := by simp [rState,hi]
    rw [e] at h
    unfold rState at h
    split at h
    · rename_i hh
      exact hi.trans hh.symm
    · split at h <;> contradiction
  · by_cases hp : ∃ a,r a=i
    · obtain ⟨a,ha⟩ := hp
      exact ha.symm.trans ((rState_eq hr j a).mp (e.symm.trans ((rState_eq hr i a).mpr ha.symm))).symm
    · have mem : i∈leavesL u r := by
        simp [leavesL,hi,mem_image,hp]
      exact ((rState_single mem).mp (e.symm.trans ((rState_single mem).mpr rfl))).symm

lemma cState_inj {n m g : ℕ} {v : Fin m} {c : Fin g ↪ Fin m} (hc : ∀ a,c a≠v) :
    Function.Injective (cState n v c) := by
  intro i j e
  by_cases hi : i=v
  · have h : cState n v c i = .null := by simp [cState,hi]
    rw [e] at h
    unfold cState at h
    split at h
    · rename_i hh
      exact hi.trans hh.symm
    · split at h <;> contradiction
  · by_cases hp : ∃ a,c a=i
    · obtain ⟨a,ha⟩ := hp
      exact ha.symm.trans ((cState_eq hc j a).mp (e.symm.trans ((cState_eq hc i a).mpr ha.symm))).symm
    · have mem : i∈leavesL v c := by
        simp [leavesL,hi,mem_image,hp]
      exact ((cState_single mem).mp (e.symm.trans ((cState_single mem).mpr rfl))).symm

def labels {n m g : ℕ} (u : Fin n) (v : Fin m) (r : Fin g ↪ Fin n) (c : Fin g ↪ Fin m) :=
  (Fin g ⊕ ((leavesL u r) ⊕ (leavesL v c)))

def labelState {n m g : ℕ} {u : Fin n} {v : Fin m} {r : Fin g ↪ Fin n} {c : Fin g ↪ Fin m} :
    labels u v r c → State g
  | .inl a => .pair a
  | .inr (.inl i) => .single (rowLabel i.val)
  | .inr (.inr j) => .single (colLabel n j.val)

lemma has_label_row {n m g : ℕ} {u : Fin n} {v : Fin m} {r : Fin g ↪ Fin n} {c : Fin g ↪ Fin m}
    (i : Fin n) (h : rState u r i≠.null) :
    ∃ q : labels u v r c, labelState q = rState u r i := by
  by_cases hu : i=u
  · exact (h (by simp [rState,hu])).elim
  · unfold rState
    rw [if_neg hu]
    split
    · exact ⟨Sum.inl (Classical.choose ‹∃ a,r a=i›),rfl⟩
    · rename_i hn
      have hi : i∈leavesL u r := by simpa [leavesL,hu,mem_image] using hn
      exact ⟨Sum.inr (Sum.inl ⟨i,hi⟩),rfl⟩

lemma has_label_col {n m g : ℕ} {u : Fin n} {v : Fin m} {r : Fin g ↪ Fin n} {c : Fin g ↪ Fin m}
    (j : Fin m) (h : cState n v c j≠.null) :
    ∃ q : labels u v r c, labelState q = cState n v c j := by
  by_cases hv : j=v
  · exact (h (by simp [cState,hv])).elim
  · unfold cState
    rw [if_neg hv]
    split
    · exact ⟨Sum.inl (Classical.choose ‹∃ a,c a=j›),rfl⟩
    · rename_i hn
      have hj : j∈leavesL v c := by simpa [leavesL,hv,mem_image] using hn
      exact ⟨Sum.inr (Sum.inr ⟨j,hj⟩),rfl⟩

def tapFor {n m g : ℕ} {u : Fin n} {v : Fin m} {r : Fin g ↪ Fin n} {c : Fin g ↪ Fin m} :
    labels u v r c → ℕ
  | .inl a => n+m+a.val
  | .inr (.inl i) => rowLabel i.val
  | .inr (.inr j) => colLabel n j.val

lemma rSingle_label {n g : ℕ} (u : Fin n) (r : Fin g ↪ Fin n) (i : Fin n) (x : ℕ)
    (h : rState u r i=.single x) : x=rowLabel i := by
  unfold rState at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact (State.single.inj h).symm

lemma cSingle_label {n m g : ℕ} (v : Fin m) (c : Fin g ↪ Fin m) (j : Fin m) (x : ℕ)
    (h : cState n v c j=.single x) : x=colLabel n j := by
  unfold cState at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact (State.single.inj h).symm

lemma singles_disjoint {n m g : ℕ} {u : Fin n} {v : Fin m} {r : Fin g ↪ Fin n} {c : Fin g ↪ Fin m}
    (i : Fin n) (j : Fin m) {x : ℕ} (hr : rState u r i=.single x) (hc : cState n v c j=.single x) :
    False := by
  have h := (rSingle_label u r i x hr).symm.trans (cSingle_label v c j x hc)
  unfold rowLabel colLabel at h
  have hi := i.isLt
  omega

lemma unordered_states {α : Type} (o a b a' b' : α)
    (h : ∀ z, z≠o → ((z=a ∨ z=b) ↔ (z=a' ∨ z=b'))) :
    (a=a' ∧ b=b') ∨ (a=b' ∧ b=a' ∧ a≠o ∧ b≠o) ∨
      ∃ s, s≠o ∧ (a=s ∨ b=s) ∧ (a'=s ∨ b'=s) ∧
        (a=s ∨ a=o) ∧ (b=s ∨ b=o) ∧ (a'=s ∨ a'=o) ∧ (b'=s ∨ b'=o) := by
  classical
  have single (s : α) (so : s≠o) (hs : a=s ∨ b=s)
      (as : a=s ∨ a=o) (bs : b=s ∨ b=o) :
      ∃ z, z≠o ∧ (a=z ∨ b=z) ∧ (a'=z ∨ b'=z) ∧
        (a=z ∨ a=o) ∧ (b=z ∨ b=o) ∧ (a'=z ∨ a'=o) ∧ (b'=z ∨ b'=o) := by
    have hs' : a'=s ∨ b'=s := (h s so).mp (hs.imp Eq.symm Eq.symm) |>.imp Eq.symm Eq.symm
    have other (z : α) (hz : z=a' ∨ z=b') : z=s ∨ z=o := by
      by_cases e : z=o
      · exact Or.inr e
      · have ho := (h z e).mpr hz
        exact Or.inl (by rcases ho with rfl | rfl <;> tauto)
    exact ⟨s,so,hs,hs',as,bs,other _ (Or.inl rfl),other _ (Or.inr rfl)⟩
  by_cases an : a=o
  · by_cases bn : b=o
    · have h' (z : α) (hz : z=a' ∨ z=b') : z=o := by
        by_contra hn
        rcases (h z hn).mpr hz with e | e
        · exact hn (e.trans an)
        · exact hn (e.trans bn)
      exact Or.inl ⟨an.trans (h' _ (Or.inl rfl)).symm,bn.trans (h' _ (Or.inr rfl)).symm⟩
    · exact Or.inr (Or.inr (single b bn (Or.inr rfl) (Or.inr an) (Or.inl rfl)))
  · by_cases bn : b=o
    · exact Or.inr (Or.inr (single a an (Or.inl rfl) (Or.inl rfl) (Or.inr bn)))
    · by_cases ab : a=b
      · exact Or.inr (Or.inr (single a an (Or.inl rfl) (Or.inl rfl) (Or.inl ab.symm)))
      · have aa := (h a an).mp (Or.inl rfl)
        have bb := (h b bn).mp (Or.inr rfl)
        rcases aa with ea | ea <;> rcases bb with eb | eb
        · exact (ab (ea.trans eb.symm)).elim
        · exact Or.inl ⟨ea,eb⟩
        · exact Or.inr (Or.inl ⟨ea,eb,an,bn⟩)
        · exact (ab (ea.trans eb.symm)).elim

lemma backward {n m k g : ℕ} {A : Fin n→Fin m→Bool} (ht : g+k+2=n+m) (fm : Match A g) :
    Fits A k g := by
  obtain ⟨u,v,r,c,hno,hdiag,hsym⟩ := fm
  let gs := List.ofFn (inputGate r c)
  have len : gs.length=g := by simp [gs]
  have valid (p : Gate) (hp : p∈gs) :
      p.op=.or ∧ p.inputs.length=2 ∧ ∀ q∈p.inputs,q<n+m := by
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hp
    have hr := (r a).isLt
    have hc := (c a).isLt
    simp only [inputGate,List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil,or_false,true_and]
    intro q hh
    change q=(r a).val ∨ q=n+(c a).val at hh
    rcases hh with rfl | rfl <;> omega
  have rb : ReadsBack (n+m) (circ gs) := by
    intro j hj i hi
    have hj' : j<gs.length := hj
    change i ∈ (gs.getD j _).inputs at hi
    rw [List.getD_eq_getElem gs _ hj'] at hi
    exact (valid _ (List.getElem_mem hj')).2.2 _ hi |>.trans_le (Nat.le_add_right _ _)
  let L := labels u v r c
  letI : Fintype L := by unfold L labels; infer_instance
  have hL : Fintype.card L=k := by
    have x := leaves_count u r (fun a => (hno a).1)
    have y := leaves_count v c (fun a => (hno a).2)
    simp only [L,labels,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  let e : Fin k ≃ L := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hL.symm)
  let tap := tapFor ∘ e
  let encode (i : Fin n) (j : Fin m) (s : Fin k) :=
    code (rState u r i) (cState n v c j) (labelState (e s))
  have encoding (i : Fin n) (j : Fin m) (s : Fin k) :
      wire gs (PEqualNP.Represents.oneEach i j) (tap s) = encode i j s := by
    generalize eq : e s = w
    simp only [tap,Function.comp_apply,encode,eq]
    rcases w with a | (b | b)
    · have h : a.val<gs.length := by simpa [len] using a.isLt
      simp only [tapFor,labelState]
      rw [read_gate gs _ (oneEach_len i j) (fun p hp => (valid p hp).2.2) _ h]
      have eq : gs[a.val] = inputGate r c a := by simp [gs,List.getElem_ofFn]
      rw [eq]
      simp only [inputGate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,Bool.or_false]
      have hr := (r a).isLt
      have hc := (c a).isLt
      have hi := i.isLt
      have hj := j.isLt
      rw [oneEach_bits i j _ (by unfold rowLabel; omega),oneEach_bits i j _ (by unfold colLabel; omega)]
      have left : rowLabel (r a) ≠ colLabel n j := by unfold rowLabel colLabel; omega
      have right : colLabel n (c a) ≠ rowLabel i := by unfold rowLabel colLabel; omega
      simp only [twoBits,left,right,or_false,false_or,code]
      have rI : rowLabel (r a)=rowLabel i ↔ i=r a := by simp [rowLabel,Fin.ext_iff,eq_comm]
      have cI : colLabel n (c a)=colLabel n j ↔ j=c a := by simp [colLabel,Fin.ext_iff,eq_comm]
      have rS := rState_eq (fun a => (hno a).1) i a
      have cS := cState_eq (n:=n) (fun a => (hno a).2) j a
      rw [congr_decide rI,congr_decide cI]
      have ee : ((State.pair a = rState u r i ∨ State.pair a = cState n v c j)) ↔ (i=r a ∨ j=c a) := by
        exact or_congr (eq_comm.trans rS) (eq_comm.trans cS)
      rw [congr_decide ee]
      by_cases ep : i=r a <;> by_cases ej : j=c a <;> simp [ep,ej]
    · have hb := b.val.isLt
      have hj := j.isLt
      simp only [tapFor,labelState]
      rw [read_prefix gs _ (oneEach_len i j) _ (by unfold rowLabel; omega),
        oneEach_bits i j _ (by unfold rowLabel; omega)]
      have he : rowLabel b.val ≠ colLabel n j := by unfold rowLabel colLabel; omega
      simp only [twoBits,he,or_false,code]
      apply congr_decide
      have hx : rState u r i=.single (rowLabel b.val) ↔ i=b.val := rState_single b.prop
      have hf : ¬State.single (rowLabel b.val)=cState n v c j := fun h => cState_no_left _ _ _ _ h.symm
      rw [or_iff_left hf]
      exact (by simp [rowLabel,Fin.ext_iff,eq_comm] : rowLabel b.val = rowLabel i ↔ i=b.val).trans
        (eq_comm.trans hx).symm
    · have hb := b.val.isLt
      have hi := i.isLt
      simp only [tapFor,labelState]
      rw [read_prefix gs _ (oneEach_len i j) _ (by unfold colLabel; omega),
        oneEach_bits i j _ (by unfold colLabel; omega)]
      have he : colLabel n b.val ≠ rowLabel i := by unfold rowLabel colLabel; omega
      simp only [twoBits,he,false_or,code]
      apply congr_decide
      have hx : cState n v c j=.single (colLabel n b.val) ↔ j=b.val := cState_single b.prop
      have hf : ¬State.single (colLabel n b.val)=rState u r i := fun h => rState_no_right _ _ _ _ h.symm
      rw [or_iff_right hf]
      exact (by simp [colLabel,Fin.ext_iff,eq_comm] : colLabel n b.val = colLabel n j ↔ j=b.val).trans
        (eq_comm.trans hx).symm
  have consistent (i i' : Fin n) (j j' : Fin m) (h : encode i j=encode i' j') :
      A i j=A i' j' := by
    let a := rState u r i
    let b := cState n v c j
    let a' := rState u r i'
    let b' := cState n v c j'
    have detect (z : State g) (hz : z≠.null) :
        (z=a ∨ z=b) ↔ (z=a' ∨ z=b') := by
      by_cases h₁ : z=a ∨ z=b
      · have existsL : ∃ q : L,labelState q=z := by
          rcases h₁ with h₁ | h₁
          · subst z; exact has_label_row i hz
          · subst z; exact has_label_col j hz
        obtain ⟨q,hq⟩ := existsL
        have eq := congrFun h (e.symm q)
        change code a b (labelState (e (e.symm q))) =
          code a' b' (labelState (e (e.symm q))) at eq
        rw [e.apply_symm_apply,hq] at eq
        exact (by unfold code at eq; exact of_decide_eq_true (eq.symm.trans (decide_eq_true h₁)) : z=a' ∨ z=b') |> fun h₂ => iff_of_true h₁ h₂
      · have hn : ¬ (z=a' ∨ z=b') := by
          intro h₂
          have existsL : ∃ q : L,labelState q=z := by
            rcases h₂ with h₂ | h₂
            · subst z; exact has_label_row i' hz
            · subst z; exact has_label_col j' hz
          obtain ⟨q,hq⟩ := existsL
          have eq := congrFun h (e.symm q)
          change code a b (labelState (e (e.symm q))) =
            code a' b' (labelState (e (e.symm q))) at eq
          rw [e.apply_symm_apply,hq] at eq
          unfold code at eq
          exact h₁ (of_decide_eq_true (eq.trans (decide_eq_true h₂)))
        exact iff_of_false h₁ hn
    have ri := rState_inj (fun z => (hno z).1)
    have ci := cState_inj (n:=n) (fun z => (hno z).2)
    have aNull : a=.null ↔ i=u := ⟨fun z => ri (z.trans (by simp [rState])),fun z => by simp [a,z,rState]⟩
    have bNull : b=.null ↔ j=v := ⟨fun z => ci (z.trans (by simp [cState])),fun z => by simp [b,z,cState]⟩
    have aNull' : a'=.null ↔ i'=u := ⟨fun z => ri (z.trans (by simp [rState])),fun z => by simp [a',z,rState]⟩
    have bNull' : b'=.null ↔ j'=v := ⟨fun z => ci (z.trans (by simp [cState])),fun z => by simp [b',z,cState]⟩
    have eq_same (ha : a=a') (hb : b=b') : A i j=A i' j' := by
      rw [ri ha,ci hb]
    have eq_flip {s t : Fin g} (h₁ : a=.pair s) (h₂ : b=.pair t)
        (h₃ : a'=.pair t) (h₄ : b'=.pair s) : A i j=A i' j' := by
      rw [(rState_eq (fun a => (hno a).1) i s).mp h₁,(rState_eq (fun a => (hno a).1) i' t).mp h₃,
        (cState_eq (n:=n) (fun a => (hno a).2) j t).mp h₂,(cState_eq (n:=n) (fun a => (hno a).2) j' s).mp h₄]
      exact hsym s t
    have singleton (s : Fin g) (hi : a=.pair s ∨ a=.null) (hj : b=.pair s ∨ b=.null)
        (he : a=.pair s ∨ b=.pair s) :
        A i j=A (r s) v := by
      have hc := cState_eq (n:=n) (fun a => (hno a).2) j s
      have hr := rState_eq (fun a => (hno a).1) i s
      rcases hi with h | h <;> rcases hj with h' | h'
      · rw [hr.mp h,hc.mp h']
        exact (hdiag s).1
      · rw [hr.mp h,bNull.mp h']
      · rw [aNull.mp h,hc.mp h']
        exact (hdiag s).2.symm
      · rw [h,h'] at he
        cases he <;> contradiction
    have singleton' (s : Fin g) (hi : a'=.pair s ∨ a'=.null) (hj : b'=.pair s ∨ b'=.null)
        (he : a'=.pair s ∨ b'=.pair s) :
        A i' j'=A (r s) v := by
      have hc := cState_eq (n:=n) (fun a => (hno a).2) j' s
      have hr := rState_eq (fun a => (hno a).1) i' s
      rcases hi with h | h <;> rcases hj with h' | h'
      · rw [hr.mp h,hc.mp h']
        exact (hdiag s).1
      · rw [hr.mp h,bNull'.mp h']
      · rw [aNull'.mp h,hc.mp h']
        exact (hdiag s).2.symm
      · rw [h,h'] at he
        cases he <;> contradiction
    have cross (i : Fin n) (j : Fin m) (e : rState u r i=cState n v c j)
        (nz : rState u r i≠.null) : ∃ s, rState u r i=.pair s ∧ cState n v c j=.pair s := by
      cases he : rState u r i with
      | null => exact (nz he).elim
      | pair s => exact ⟨s,rfl,e.symm.trans he⟩
      | single x => exact (singles_disjoint i j he (e.symm.trans he)).elim
    rcases unordered_states .null a b a' b' detect with h | h | h
    · exact eq_same h.1 h.2
    · obtain ⟨e₁,e₂,n₁,n₂⟩ := h
      obtain ⟨s,hs,hs'⟩ := cross i j' e₁ n₁
      obtain ⟨t,ht,ht'⟩ := cross i' j e₂.symm (fun h => n₂ (e₂.trans h))
      exact eq_flip hs ht' ht hs'
    · obtain ⟨s,so,had,had',as,bs,as',bs'⟩ := h
      cases s with
      | null => exact (so rfl).elim
      | pair z => exact (singleton z as bs had).trans (singleton' z as' bs' had').symm
      | single x =>
        have h₁ : ¬(a = .single x ∧ b = .single x) := fun ⟨ha,hb⟩ => singles_disjoint i j ha hb
        have h₂ : ¬(a = .single x ∧ b' = .single x) := fun ⟨ha,hb⟩ => singles_disjoint i j' ha hb
        have h₃ : ¬(a' = .single x ∧ b = .single x) := fun ⟨ha,hb⟩ => singles_disjoint i' j ha hb
        have h₄ : ¬(a' = .single x ∧ b' = .single x) := fun ⟨ha,hb⟩ => singles_disjoint i' j' ha hb
        rcases had with he | he <;> rcases had' with he' | he'
        · exact eq_same (he.trans he'.symm) ((bs.resolve_left (fun h => h₁ ⟨he,h⟩)).trans
            (bs'.resolve_left (fun h => h₄ ⟨he',h⟩)).symm)
        · exact (h₂ ⟨he,he'⟩).elim
        · exact (h₃ ⟨he',he⟩).elim
        · exact eq_same ((as.resolve_left (fun h => h₁ ⟨h,he⟩)).trans
            (as'.resolve_left (fun h => h₄ ⟨h,he'⟩)).symm) (he.trans he'.symm)
  let lookup (y : Fin k→Bool) :=
    decide (∃ i j, encode i j=y ∧ A i j=true)
  refine ⟨circ gs,tap,lookup,by simp [circ,Circuit.size,len],rb,?_,?_,?_⟩
  · intro p hp
    have h := valid p hp
    exact ⟨Or.inr h.1,h.2.1.le⟩
  · intro s
    change tapFor (e s)<n+m+gs.length
    rcases e s with a | (b | b)
    · simp only [tapFor,len]
      have := a.isLt
      omega
    · simp only [tapFor,rowLabel]
      have := b.val.isLt
      omega
    · simp only [tapFor,colLabel]
      have := b.val.isLt
      omega
  · intro i j
    have e : (fun s => ((circ gs).wires (PEqualNP.Represents.oneEach i j)).getD (tap s) false)=encode i j :=
      funext (encoding i j)
    rw [e]
    cases h' : A i j
    · apply decide_eq_false
      rintro ⟨i',j',he,ht⟩
      have eq := consistent _ _ _ _ he
      rw [h',ht] at eq
      contradiction
    · exact decide_eq_true ⟨i,j,rfl,h'⟩

end

end PEqualNP.Outside.L_lib_2159_aux

theorem PEqualNP.Outside.L_lib_2159 :
    ∀ (n m k g : ℕ) (A : Fin n → Fin m → Bool),
  0 < n → 0 < m → 0 < k →
  let fits : Prop := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
      (lookup : (Fin k → Bool) → Bool),
    C.size ≤ g ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + m) C ∧
    (∀ gate ∈ C.gates, (gate.op = .and ∨ gate.op = .or) ∧ gate.inputs.length ≤ 2) ∧
    (∀ h, tap h < n + m + C.size) ∧
    ∀ i j, lookup (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false) = A i j
  (∀ i i' : Fin n, i ≠ i' → 2 ≤ (Finset.univ.filter fun j => A i j ≠ A i' j).card) →
  (∀ j j' : Fin m, j ≠ j' → 2 ≤ (Finset.univ.filter fun i => A i j ≠ A i j').card) →
  g + k + 2 = n + m →
  (fits ↔ ∃ (u : Fin n) (v : Fin m) (r : Fin g ↪ Fin n) (c : Fin g ↪ Fin m),
    (∀ a, r a ≠ u ∧ c a ≠ v) ∧
    (∀ a, A (r a) (c a) = A (r a) v ∧ A (r a) v = A u (c a)) ∧
    ∀ a b, A (r a) (c b) = A (r b) (c a)) := by
  intro n m k g A hn hm hk fits sr sc ht
  have r := L_lib_2159_aux.separate_of_card A sr
  have c := L_lib_2159_aux.separate_of_card (fun j i => A i j) sc
  exact ⟨fun h => L_lib_2159_aux.forest_match r c h ht,L_lib_2159_aux.backward ht⟩
