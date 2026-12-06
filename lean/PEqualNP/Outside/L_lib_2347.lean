import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2347_aux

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

section Concentration

open Finset
open scoped Classical

noncomputable section

abbrev Coin := Bool × Bool
abbrev Flips (X : Type) := (X→Bool) × (X→Bool)

def avg4 (f : Coin→ℝ) : ℝ := (∑ x,f x)/4

lemma cardinal_coin : Fintype.card Coin=4 := by decide

set_option maxHeartbeats 1200000 in
lemma average_exp (f : Coin→ℝ) (h : ∀ a,0≤f a ∧ f a≤1) (slope : ℝ) :
    avg4 (fun a=>Real.exp (slope*(f a-avg4 f))) ≤ Real.exp (slope^2/2) := by
  let μ := avg4 f
  have h₁ (a : Coin) : Real.exp (-slope*μ)*(1-slope*(f a-μ))≤Real.exp (-slope*f a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-slope*(f a-μ)))
      (Real.exp_pos (-slope*μ)).le
    rw [←Real.exp_add,show -slope*μ + (-slope*(f a-μ))= -slope*f a by ring] at h
    convert h using 1 <;> ring
  have avg : Real.exp (-slope*μ) ≤ avg4 (fun a=>Real.exp (-slope*f a)) := by
    have e : (∑ a : Coin,(1-slope*(f a-μ)))=4 := by
      rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,cardinal_coin]
      simp only [nsmul_eq_mul]
      unfold μ avg4
      norm_num <;> ring <;> simp
    have h := sum_le_sum (fun a (_ : a∈(univ : Finset Coin))=>h₁ a)
    rw [←mul_sum,e] at h
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr h
  have prod : avg4 (fun a=>Real.exp (slope*(f a-μ)))≤
      avg4 (fun a=>Real.exp (slope*f a))*avg4 (fun a=>Real.exp (-slope*f a)) := by
    have e (a : Coin) : Real.exp (slope*(f a-μ))=Real.exp (-slope*μ)*Real.exp (slope*f a) := by
      rw [←Real.exp_add]
      congr 1
      ring
    have H : avg4 (fun a=>Real.exp (slope*(f a-μ))) =
          avg4 (fun a=>Real.exp (slope*f a))*Real.exp (-slope*μ) := by
      unfold avg4
      simp only [e,←mul_sum]
      ring
    have hNon : 0≤avg4 (fun a=>Real.exp (slope*f a)) := by
      unfold avg4
      exact div_nonneg (sum_nonneg (fun a _=> (Real.exp_pos (slope*f a)).le)) (by norm_num)
    rw [H]
    exact mul_le_mul_of_nonneg_left avg hNon
  let E (a b : Coin) := Real.exp (slope*(f a-f b))
  have pair : avg4 (fun a=>Real.exp (slope*f a))*avg4 (fun a=>Real.exp (-slope*f a)) =
      (∑ a : Coin,∑ b : Coin,E a b)/16 := by
    have H (a b : Coin) : Real.exp (slope*f a)*Real.exp (-slope*f b)=E a b := by
      unfold E
      rw [←Real.exp_add]
      congr 1
      ring
    unfold avg4
    rw [div_mul_div_comm,sum_mul]
    simp only [mul_sum,H]
    norm_num
  have eq : (∑ a : Coin,∑ b : Coin,E a b)/16 =
      (∑ a : Coin,∑ b : Coin,Real.cosh (slope*(f a-f b)))/16 := by
    have H (a b : Coin) : Real.cosh (slope*(f a-f b))=(E a b+E b a)/2 := by
      unfold E
      rw [Real.cosh_eq,show -(slope*(f a-f b))=slope*(f b-f a) by ring]
    simp_rw [H,←sum_div,sum_add_distrib]
    rw [sum_comm (f:=fun (a b : Coin)=>E b a)]
    ring
  have coshb (a b : Coin) : Real.cosh (slope*(f a-f b))≤Real.exp (slope^2/2) := by
    apply (Real.cosh_le_exp_half_sq _).trans
    apply Real.exp_le_exp.mpr
    have hb₀ := h b
    have ha₀ := h a
    have H : (f a-f b)^2 ≤ 1 := by
      have H : 0≤(1-(f a-f b))*(1+(f a-f b)) :=
        mul_nonneg (by linarith [ha₀.1,ha₀.2,hb₀.1,hb₀.2])
          (by linarith [ha₀.1,ha₀.2,hb₀.1,hb₀.2])
      nlinarith only [H]
    rw [mul_pow]
    have e := mul_le_mul_of_nonneg_left H (sq_nonneg slope)
    linarith
  apply prod.trans
  rw [pair,eq]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
  calc
    _ ≤ ∑ _a : Coin,∑ _b : Coin,Real.exp (slope^2/2) :=
      sum_le_sum (fun a _=>sum_le_sum (fun b _=>coshb a b))
    _ = _ := by simp [cardinal_coin,nsmul_eq_mul] <;> ring

lemma marg_one {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) (f : X→Bool→ℝ) :
    (∑ v : X→Bool,∏ x∈S,f x (v x)) =
      2^(Fintype.card X-S.card)*∏ x∈S,∑ b : Bool,f x b := by
  let G (x : X) (b : Bool) := if x∈S then f x b else 1
  have eq (v : X→Bool) : (∏ x,G x (v x))=∏ x∈S,f x (v x) := by
    rw [←prod_sdiff (f:=fun x=>G x (v x)) (subset_univ S)]
    have hL : (∏ x∈univ\S,G x (v x))=1 :=
      prod_eq_one (fun x hx=>if_neg (mem_sdiff.mp hx).2)
    rw [hL,one_mul]
    exact prod_congr rfl (fun x hx=>if_pos hx)
  calc
    _ = ∑ v : X→Bool,∏ x,G x (v x) := sum_congr rfl (fun v _=>(eq v).symm)
    _ = ∏ x,∑ b : Bool,G x b := (Fintype.prod_sum G).symm
    _ = _ := by
      rw [←prod_sdiff (f:=fun x=>∑ b : Bool,G x b) (subset_univ S)]
      congr 1
      · have H : (∏ x∈univ\S,∑ b : Bool,G x b)=∏ _x∈univ\S,(2:ℝ) := by
          apply prod_congr rfl
          intro x hx
          simp [G,(mem_sdiff.mp hx).2,nsmul_eq_mul]
        rw [H,prod_const,card_sdiff_of_subset (subset_univ S),card_univ]
      · apply prod_congr rfl
        intro x hx
        simp [G,hx]

lemma marg_embed {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    (e : J ↪ X) (f : J→Bool→ℝ) :
    (∑ v : X→Bool,∏ j,f j (v (e j))) =
      2^(Fintype.card X-Fintype.card J)*∏ j,∑ b : Bool,f j b := by
  let G : X→Bool→ℝ := Function.extend e f (fun _ _=>0)
  have eG (j : J) : G (e j)=f j := e.injective.extend_apply _ _ _
  let S := univ.image e
  convert marg_one S G using 1
  · apply sum_congr rfl
    intro v _
    unfold S
    rw [prod_image e.injective.injOn]
    simp only [eG]
  · unfold S
    rw [card_image_of_injective _ e.injective,card_univ,prod_image e.injective.injOn]
    try simp only [eG]

lemma card_flips {X : Type} [Fintype X] [DecidableEq X] :
    Fintype.card (Flips X)=2^(2*Fintype.card X) := by
  simp [Flips,Fintype.card_fun,Fintype.card_prod,pow_mul,pow_two,Nat.mul_comm] <;>
    rw [←pow_add,Nat.two_mul]

lemma marg_pair {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
    (r c : J ↪ X) (F : J → Coin → ℝ) :
    (∑ v : Flips X,∏ j,F j (v.1 (r j),v.2 (c j))) =
      (Fintype.card (Flips X):ℝ)*(∏ j,avg4 (F j)) := by
  let N := Fintype.card X
  let m := Fintype.card J
  have D : m≤N := Fintype.card_le_of_injective r r.injective
  rw [Fintype.sum_prod_type]
  have E (u : X→Bool) : (∑ v : X→Bool,∏ j,F j (u (r j),v (c j))) =
      2^(N-m)*∏ j,∑ a : Bool,F j (u (r j),a) := marg_embed c (fun j a=>F j (u (r j),a))
  simp_rw [E,←mul_sum]
  rw [marg_embed r (fun j a=>∑ b : Bool,F j (a,b))]
  unfold avg4
  simp_rw [←Fintype.sum_prod_type]
  rw [Finset.prod_div_distrib,prod_const,card_univ,card_flips,Nat.cast_pow,Nat.cast_ofNat]
  have hp : (2:ℝ)^(2*N) = (2:ℝ)^(N-m)*(2:ℝ)^(N-m)*(4:ℝ)^m := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_add,←pow_add]
    congr 1
    omega
  change _=(2:ℝ)^(2*N)*_
  rw [hp]
  field_simp <;> ring

def coinTotal {X J : Type} [Fintype J] (r c : J ↪ X) (F : J → Coin → ℝ) (v : Flips X) : ℝ :=
  ∑ j,F j (v.1 (r j),v.2 (c j))

def expectation {J : Type} [Fintype J] (F : J → Coin → ℝ) : ℝ := ∑ j,avg4 (F j)

lemma concentration {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] (r c : J ↪ X)
    (F : J → Coin → ℝ) (hF : ∀ j z,0≤F j z ∧ F j z≤1)
    (slope W s : ℝ) (hl : 0 ≤ slope) (hS : s=1 ∨ s=-1) :
    let E := (univ : Finset (Flips X)).filter (fun v=>W ≤ s*(coinTotal r c F v-expectation F))
    (E.card:ℝ) ≤ (Fintype.card (Flips X):ℝ)*
      Real.exp ((Fintype.card J:ℝ)*(slope^2/2)-slope*W) := by
  intro E
  let weight (v : Flips X) := Real.exp ((s*slope)*(coinTotal r c F v-expectation F))
  have H : (E.card:ℝ)*Real.exp (slope*W) ≤ ∑ v : Flips X,weight v := calc
    _ = ∑ _v∈E,Real.exp (slope*W) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v∈E,weight v := by
      apply sum_le_sum
      intro v hv
      apply Real.exp_le_exp.mpr
      have HH := mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 hl
      convert HH using 1 <;> ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>(Real.exp_pos _).le)
  let G (j : J) (z : Coin) := Real.exp ((s*slope)*(F j z-avg4 (F j)))
  have hg (v : Flips X) : weight v=∏ j,G j (v.1 (r j),v.2 (c j)) := by
    unfold weight coinTotal expectation G
    rw [←Real.exp_sum,←mul_sum,sum_sub_distrib]
  have hU : (∑ v : Flips X,weight v) ≤
      (Fintype.card (Flips X):ℝ)*Real.exp ((Fintype.card J:ℝ)*(slope^2/2)) := by
    simp_rw [hg]
    rw [marg_pair r c G]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have z : (s*slope)^2=slope^2 := by rcases hS with h|h <;> rw [h] <;> ring
    calc
      _ ≤ ∏ _j : J,Real.exp (slope^2/2) := by
        apply prod_le_prod₀
        · intro j _
          exact div_nonneg (sum_nonneg (fun _ _=>(Real.exp_pos _).le)) (by norm_num)
        · intro j _
          have h := average_exp (F j) (hF j) (s*slope)
          rwa [z] at h
      _ = _ := by rw [prod_const,card_univ,Real.exp_nat_mul]
  have e := (le_div_iff₀ (Real.exp_pos (slope*W))).mpr (H.trans hU)
  rw [mul_div_assoc,←Real.exp_sub] at e
  exact e

end

end Concentration

section BinaryForms

open Finset
open scoped Classical

noncomputable section

abbrev Key := ZMod 2
abbrev Addr (d : ℕ) := Fin (2^d)
abbrev Word (d : ℕ) := Fin d→Key
abbrev Space (d : ℕ) := Word d × Word d
abbrev Pack (d : ℕ) := Flips (Addr d)

def key (b : Bool) : Key := if b then 1 else 0
def color (z : Key) : Bool := decide (z=1)

lemma key_color : ∀ x : Key,key (color x)=x := by decide +kernel
lemma color_key : ∀ b : Bool,color (key b)=b := by decide +kernel
lemma key_mul : ∀ b c : Bool,key (b&&c)=key b*key c := by decide +kernel
lemma color_add : ∀ a b : Key,color (a+b)=(color a ^^ color b) := by decide +kernel
lemma cancel_key : ∀ a : Key,a+a=0 := by decide +kernel
lemma diff_key : ∀ a b : Key,(a≠b) ↔ a+b=1 := by decide +kernel
lemma color_inj : Function.Injective color := fun _ _ h=>(key_color _).symm.trans
  ((congrArg key h).trans (key_color _))
lemma key_inj : Function.Injective key := fun _ _ h=>(color_key _).symm.trans
  ((congrArg color h).trans (color_key _))

def vec {d : ℕ} (a : Addr d) : Word d := fun i=>key (a.val.testBit i.val)

lemma wordCard (d : ℕ) : Fintype.card (Word d)=2^d := by
  simp [Word,ZMod.card,Fintype.card_fun]

lemma vec_inj (d : ℕ) : Function.Injective (@vec d) := by
  intro a b e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<d
  · exact key_inj (congrFun e ⟨i,hi⟩)
  · have u : a.val<2^i := a.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt hi))
    have v : b.val<2^i := b.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt hi))
    rw [Nat.testBit_eq_false_of_lt u,Nat.testBit_eq_false_of_lt v]

def viewAddr (d : ℕ) : Addr d ≃ Word d :=
  Equiv.ofBijective vec ⟨vec_inj d,(Fintype.bijective_iff_injective_and_card _).mpr
    ⟨vec_inj d,by rw [Fintype.card_fin,wordCard]⟩ |>.surjective⟩

def dotK {d : ℕ} (x y : Word d) : Key := ∑ i,x i*y i

lemma dot_sym {d : ℕ} (x y : Word d) : dotK x y=dotK y x := by simp only [dotK,mul_comm]
lemma dot_z {d : ℕ} (x : Word d) : dotK x 0=0 := by simp [dotK]
lemma dot_zl {d : ℕ} (x : Word d) : dotK 0 x=0 := by rw [dot_sym,dot_z]
lemma dot_plus {d : ℕ} (x y z : Word d) : dotK (x+y) z=dotK x z+dotK y z := by
  simp only [dotK,Pi.add_apply,add_mul,sum_add_distrib]
lemma dot_plus_r {d : ℕ} (x y z : Word d) : dotK x (y+z)=dotK x y+dotK x z := by
  simp only [dotK,Pi.add_apply,mul_add,sum_add_distrib]
lemma dot_scale {d : ℕ} (a : Key) (x y : Word d) : dotK (a • x) y=a*dotK x y := by
  simp only [dotK,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
lemma dot_scale_r {d : ℕ} (a : Key) (x y : Word d) : dotK x (a • y)=a*dotK x y := by
  rw [dot_sym x,dot_scale,dot_sym y]

def basisWord {d : ℕ} (i : Fin d) : Word d := fun j=>if j=i then 1 else 0

lemma dot_basis {d : ℕ} (x : Word d) (i : Fin d) : dotK x (basisWord i)=x i := by
  simp [dotK,basisWord,mul_ite]

lemma count_bits (d : ℕ) (p : ℕ→Bool) :
    (∑ i : Fin d,(p i.val).toNat) = (List.range d).countP p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc,List.range_succ,List.countP_append,←ih]
    cases h : p d <;> simp [h]

lemma count_key (m : ℕ) : color (m:Key)=decide (m % 2=1) := by
  unfold color
  have h : (m:Key)=1 ↔ m % 2=1 := by
    rw [←Nat.cast_one,ZMod.natCast_eq_natCast_iff]
    rfl
  by_cases H : m % 2=1
  · simp [H,h.mpr H]
  · have G : (m:Key)≠1 := fun e=>H (h.mp e)
    simp [H,G]

lemma addr_dot {d : ℕ} (a b : Addr d) :
    color (dotK (vec a) (vec b)) =
      decide (((List.range d).countP (fun t=>a.val.testBit t && b.val.testBit t)) % 2=1) := by
  have keyNat (a : Bool) : key a=(a.toNat:Key) := by cases a <;> decide +kernel
  unfold dotK
  have h : (∑ i : Fin d,vec a i*vec b i) =
      ((∑ i : Fin d,(a.val.testBit i.val && b.val.testBit i.val).toNat:ℕ):Key) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [vec,vec,←key_mul,keyNat]
  rw [h,count_bits d (fun t=>a.val.testBit t && b.val.testBit t),count_key]

def delta {d : ℕ} (u r : Addr d) : Word d := vec u+vec r

lemma delta_inj {d : ℕ} (u : Addr d) : Function.Injective (delta u) :=
  fun r r' h=>vec_inj d (add_left_cancel h)

lemma word_cancel {d : ℕ} (x : Word d) : x+x=0 := funext (fun i=>cancel_key (x i))

def value {d : ℕ} (B : Pack d) (r c : Addr d) :=
  dotK (vec r) (vec c)+key (B.1 r)+key (B.2 c)

def flippedTable {d : ℕ} (B : Pack d) (r c : Addr d) := color (value B r c)

lemma cut_identity {d : ℕ} (B : Pack d) (u v r c : Addr d) :
    value B r c+value B r v+value B u c+value B u v=dotK (delta u r) (delta v c) := by
  unfold value delta
  rw [dot_plus,dot_plus_r,dot_plus_r]
  have E (x : Key) : 2*x=0 := by rw [two_mul,cancel_key]
  calc
    _ = (dotK (vec u) (vec v)+dotK (vec u) (vec c)+(dotK (vec r) (vec v)+dotK (vec r) (vec c)))+
        (2*key (B.1 r)+2*key (B.1 u)+2*key (B.2 c)+2*key (B.2 v)) := by ring
    _ = _ := by simp [E]

def symp {d : ℕ} : LinearMap.BilinForm Key (Space d) :=
  LinearMap.mk₂ Key (fun x y=>dotK x.1 y.2+dotK y.1 x.2)
    (fun _ _ _=>by simp only [Prod.fst_add,Prod.snd_add,dot_plus,dot_plus_r]; ring)
    (fun a x y=>by
      change dotK (a • x.1) y.2+dotK y.1 (a • x.2)=a*(dotK x.1 y.2+dotK y.1 x.2)
      rw [dot_scale,dot_scale_r,mul_add])
    (fun _ _ _=>by simp only [Prod.fst_add,Prod.snd_add,dot_plus,dot_plus_r]; ring)
    (fun a x y=>by
      change dotK x.1 (a • y.2)+dotK (a • y.1) x.2=a*(dotK x.1 y.2+dotK y.1 x.2)
      rw [dot_scale,dot_scale_r,mul_add])

lemma symp_def {d : ℕ} (x y : Space d) : symp x y=dotK x.1 y.2+dotK y.1 x.2 := rfl
lemma symp_comm {d : ℕ} (x y : Space d) : symp x y=symp y x := by rw [symp_def,symp_def,add_comm]

def Isotropic {d : ℕ} (L : Submodule Key (Space d)) := ∀ x∈L,∀ y∈L,symp x y=0

lemma symp_ker {d : ℕ} : LinearMap.ker (@symp d)=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  have h : ∀ y : Space d,symp x y=0 :=
    fun y=>congrArg (fun f : Space d→ₗ[Key] Key=>f y) (LinearMap.mem_ker.mp hx)
  apply Prod.ext <;> funext i
  · simpa [symp_def,dot_zl,dot_z,dot_basis] using h (0,basisWord i)
  · simpa [symp_def,dot_zl,dot_z,dot_sym (basisWord i),dot_basis] using h (basisWord i,0)

lemma iso_dim {d : ℕ} {L : Submodule Key (Space d)} (h : Isotropic L) :
    Module.finrank Key L≤d := by
  have e : L≤(@symp d).orthogonal L := by
    intro y hy
    exact fun x hx=>h x hx y hy
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=@symp d) L
  rw [symp_ker,inf_bot_eq,finrank_bot,add_zero] at hd
  have hdim : Module.finrank Key (Space d)=2*d := by simp [Space,Word,Module.finrank_prod, Nat.two_mul]
  have hc := Submodule.finrank_mono e
  omega

lemma span_iso {d : ℕ} {X : Type} (p : X→Space d) (h : ∀ x y,symp (p x) (p y)=0) :
    Isotropic (Submodule.span Key (Set.range p)) := by
  let L := Submodule.span Key (Set.range p)
  have base (x : X) : L≤LinearMap.ker (symp (p x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (h x y)
  intro a ha b hb
  have H : L≤LinearMap.ker (symp a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    exact LinearMap.mem_ker.mpr ((symp_comm a (p c)).trans (LinearMap.mem_ker.mp (base c ha)))
  exact LinearMap.mem_ker.mp (H hb)

lemma iso_span_tuple {d : ℕ} (L : Submodule Key (Space d)) (hi : Isotropic L) :
    ∃ f : Fin d→Space d,Submodule.span Key (Set.range f)=L := by
  let n := Module.finrank Key L
  let b := Module.finBasis Key L
  have hn : n≤d := iso_dim hi
  let f (i : Fin d) := if h : i.val<n then (b ⟨i.val,h⟩ : Space d) else 0
  have m (k : Fin n) : f ⟨k.val,k.isLt.trans_le hn⟩=(b k : Space d) := by
    unfold f
    rw [dif_pos k.isLt]
  refine ⟨f,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold f
    split
    · exact (b _).property
    · exact L.zero_mem
  · intro x hx
    let S := Submodule.span Key (Set.range f)
    have H : ⊤≤S.comap L.subtype := by
      rw [←b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change (b k : Space d)∈S
      rw [←m k]
      exact Submodule.subset_span ⟨_,rfl⟩
    exact H (Submodule.mem_top : (⟨x,hx⟩ : L) ∈ ⊤)

lemma row_diff {d : ℕ} (B : Pack d) (r r' c : Addr d) :
    value B r c+value B r' c=dotK (delta r r') (vec c)+key (B.1 r)+key (B.1 r') := by
  unfold value delta
  rw [dot_plus]
  calc
    _ = dotK (vec r) (vec c)+dotK (vec r') (vec c)+key (B.1 r)+key (B.1 r')+
      (key (B.2 c)+key (B.2 c)) := by ring
    _ = _ := by rw [cancel_key,add_zero]

lemma key_binary : ∀ z : Key,z=0 ∨ z=1 := by decide +kernel

lemma switch_level {d : ℕ} (hd : 0<d) (F : Addr d→Key) (T : Addr d→Addr d)
    (h : Function.Involutive T) (e : ∀ a,F (T a)=F a+1) :
    (univ.filter (fun a=>F a=1)).card=2^(d-1) := by
  let S := (univ : Finset (Addr d)).filter (fun a=>F a=1)
  let T₀ := (univ : Finset (Addr d)).filter (fun a=>F a≠1)
  have eq : S.image T=T₀ := by
    ext a
    rw [mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have E := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [e,E,cancel_key]; decide +kernel⟩
    · intro ha
      have H := (key_binary (F a)).resolve_right (mem_filter.mp ha).2
      exact ⟨T a,mem_filter.mpr ⟨mem_univ _,by rw [e,H,zero_add]⟩,h a⟩
  have M := card_filter_add_card_filter_not (s:=(univ : Finset (Addr d))) (fun a=>F a=1)
  change S.card+T₀.card=_ at M
  rw [←eq,card_image_of_injective _ h.injective,card_univ,Fintype.card_fin] at M
  have E : (2:ℕ)^d=2^(d-1)*2 := by nth_rw 1 [show d=d-1+1 by omega]; rw [pow_succ]
  change S.card=_
  omega

lemma sep_rows {d : ℕ} (hd : 2≤d) (B : Pack d) :
    ∀ r r' : Addr d,r≠r'→2≤(univ.filter (fun c=>flippedTable B r c≠flippedTable B r' c)).card := by
  intro r r' hn
  let z := delta r r'
  have zn : z≠0 := fun e=>hn ((vec_inj d (add_left_cancel (e.trans (word_cancel (vec r)).symm))).symm)
  obtain ⟨i,hi⟩ : ∃ i : Fin d,z i≠0 := by
    by_contra! h
    exact zn (funext h)
  have hi1 : z i=1 := (key_binary (z i)).resolve_left hi
  change delta r r' i=1 at hi1
  let T (a : Addr d) := (viewAddr d).symm (vec a+basisWord i)
  have vw (a : Addr d) : vec (T a)=vec a+basisWord i :=
    (viewAddr d).apply_symm_apply _
  have iv : Function.Involutive T := by
    intro a
    apply vec_inj d
    rw [vw,vw,add_assoc,word_cancel,add_zero]
  let F (a : Addr d) := value B r a+value B r' a
  have step (a : Addr d) : F (T a)=F a+1 := by
    unfold F
    rw [row_diff,row_diff,vw,dot_plus_r,dot_basis,hi1]
    ring
  have M := switch_level (by omega) F T iv step
  have E : univ.filter (fun c=>flippedTable B r c≠flippedTable B r' c) =
      univ.filter (fun c=>F c=1) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,flippedTable,ne_eq,color_inj.eq_iff,F]
    exact diff_key _ _
  rw [E,M]
  exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤d-1)

lemma sep_columns {d : ℕ} (hd : 2≤d) (B : Pack d) :
    ∀ c c' : Addr d,c≠c'→2≤(univ.filter (fun r=>flippedTable B r c≠flippedTable B r c')).card := by
  let B' : Pack d := (B.2,B.1)
  have E (r c : Addr d) : flippedTable B' c r=flippedTable B r c := by
    unfold flippedTable value B'
    rw [dot_sym (vec c)]
    congr 1
    ring
  intro c c' hn
  have H := sep_rows hd B' c c' hn
  have eq : (univ.filter (fun r=>flippedTable B' c r≠flippedTable B' c' r)) =
      univ.filter (fun r=>flippedTable B r c≠flippedTable B r c') := by
    ext a
    simp only [mem_filter,mem_univ,true_and,E]
  rwa [eq] at H

lemma diag_algebra : ∀ a b c o q : Key,a+b+c+o=q →
    (a=b ∧ b=c ↔ b=q+o ∧ c=q+o) := by decide +kernel

lemma cross_algebra : ∀ a b p q o x y : Key,
    a+p+q+o=x → b+q+p+o=y → (a=b ↔ x+y=0) := by decide +kernel

lemma diag_target {d : ℕ} (B : Pack d) (u v r c : Addr d) :
    (flippedTable B r c=flippedTable B r v ∧ flippedTable B r v=flippedTable B u c) ↔
      value B r v=dotK (delta u r) (delta v c)+value B u v ∧
      value B u c=dotK (delta u r) (delta v c)+value B u v := by
  simp only [flippedTable,color_inj.eq_iff]
  exact diag_algebra _ _ _ _ _ (cut_identity B u v r c)

lemma cross_target {d : ℕ} (B : Pack d) (u v r r' c c' : Addr d)
    (ha : flippedTable B r v=flippedTable B u c) (hb : flippedTable B r' v=flippedTable B u c') :
    flippedTable B r c'=flippedTable B r' c ↔ symp (delta u r,delta v c) (delta u r',delta v c')=0 := by
  have e₁ := cut_identity B u v r c'
  have e₂ := cut_identity B u v r' c
  rw [←color_inj hb] at e₁
  rw [←color_inj ha] at e₂
  simp only [flippedTable,color_inj.eq_iff,symp_def]
  exact cross_algebra _ _ _ _ _ _ _ e₁ e₂

lemma plus_key_zero : ∀ x y : Key,x+y=0 ↔ x=y := by decide +kernel

lemma fiber_dot_right {d : ℕ} {L : Submodule Key (Space d)} (h : Isotropic L) {x y z : Word d}
    (ha : (x,y)∈L) (hb : (x,z)∈L) : dotK x y=dotK x z := by
  have H : (0,y+z)∈L := by
    have H := L.add_mem ha hb
    change (x+x,y+z)∈L at H
    rwa [word_cancel] at H
  have E := h _ ha _ H
  rw [symp_def] at E
  change dotK x (y+z)+dotK 0 y=0 at E
  rw [dot_zl,add_zero,dot_plus_r] at E
  exact (plus_key_zero _ _).mp E

lemma fiber_dot_left {d : ℕ} {L : Submodule Key (Space d)} (h : Isotropic L) {x y z : Word d}
    (ha : (x,z)∈L) (hb : (y,z)∈L) : dotK x z=dotK y z := by
  have H : (x+y,0)∈L := by
    have H := L.add_mem ha hb
    change (x+y,z+z)∈L at H
    rwa [word_cancel] at H
  have E := h _ H _ ha
  rw [symp_def] at E
  change dotK (x+y) z+dotK x 0=0 at E
  rw [dot_z,add_zero,dot_plus] at E
  exact (plus_key_zero _ _).mp E

def projL {d : ℕ} (L : Submodule Key (Space d)) : L→ₗ[Key] Word d :=
  (LinearMap.fst Key _ _).comp L.subtype

def projR {d : ℕ} (L : Submodule Key (Space d)) : L→ₗ[Key] Word d :=
  (LinearMap.snd Key _ _).comp L.subtype

lemma few_range {d : ℕ} (L : Submodule Key (Space d)) (h : Isotropic L)
    (p : L→ₗ[Key] Word d) (hn : ¬Function.Injective p) :
    Module.finrank Key (LinearMap.range p)≤d-1 := by
  have k : LinearMap.ker p≠⊥ := fun e=>hn (LinearMap.ker_eq_bot.mp e)
  have hK : 0<Module.finrank Key (LinearMap.ker p) := by
    by_contra! he
    exact k (Submodule.finrank_eq_zero.mp (by omega))
  have e := LinearMap.finrank_range_add_finrank_ker p
  have hD := iso_dim h
  omega

def firstSet {d : ℕ} (L : Submodule Key (Space d)) (u : Addr d) : Finset (Addr d) :=
  univ.filter (fun r=>r≠u ∧ ∃ y : Word d,(delta u r,y)∈L)

def secondSet {d : ℕ} (L : Submodule Key (Space d)) (v : Addr d) : Finset (Addr d) :=
  univ.filter (fun c=>c≠v ∧ ∃ x : Word d,(x,delta v c)∈L)

lemma firstSet_mem {d : ℕ} {L : Submodule Key (Space d)} {u r : Addr d} :
    r∈firstSet L u ↔ r≠u ∧ ∃ y : Word d,(delta u r,y)∈L := by simp [firstSet]

lemma secondSet_mem {d : ℕ} {L : Submodule Key (Space d)} {v c : Addr d} :
    c∈secondSet L v ↔ c≠v ∧ ∃ x : Word d,(x,delta v c)∈L := by simp [secondSet]

lemma few_first {d : ℕ} (L : Submodule Key (Space d)) (h : Isotropic L) (u : Addr d)
    (hn : ¬Function.Injective (projL L)) : (firstSet L u).card≤2^(d-1) := by
  let R := LinearMap.range (projL L)
  letI : Fintype R := Fintype.ofFinite _
  have E (r : ↥(firstSet L u)) : delta u r.val∈R := by
    obtain ⟨y,hy⟩ := (firstSet_mem.mp r.property).2
    exact ⟨⟨(delta u r.val,y),hy⟩,rfl⟩
  let J (r : ↥(firstSet L u)) : R := ⟨delta u r.val,E r⟩
  have hinj : Function.Injective J := fun r s h=>Subtype.ext (delta_inj u (congrArg Subtype.val h))
  have hE := Fintype.card_le_of_injective J hinj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=Key),ZMod.card] at hE
  exact hE.trans (Nat.pow_le_pow_right (by decide : 0<2) (few_range L h _ hn))

lemma few_second {d : ℕ} (L : Submodule Key (Space d)) (h : Isotropic L) (u : Addr d)
    (hn : ¬Function.Injective (projR L)) : (secondSet L u).card≤2^(d-1) := by
  let R := LinearMap.range (projR L)
  letI : Fintype R := Fintype.ofFinite _
  have E (r : ↥(secondSet L u)) : delta u r.val∈R := by
    obtain ⟨y,hy⟩ := (secondSet_mem.mp r.property).2
    exact ⟨⟨(y,delta u r.val),hy⟩,rfl⟩
  let J (r : ↥(secondSet L u)) : R := ⟨delta u r.val,E r⟩
  have hinj : Function.Injective J := fun r s h=>Subtype.ext (delta_inj u (congrArg Subtype.val h))
  have hE := Fintype.card_le_of_injective J hinj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=Key),ZMod.card] at hE
  exact hE.trans (Nat.pow_le_pow_right (by decide : 0<2) (few_range L h _ hn))

end

end BinaryForms

section Trials

open Finset
open scoped Classical

noncomputable section

def width (d : ℕ) : ℕ := (3*d+3)*2^((d+1)/2)
def penalty (d : ℕ) : ℕ := 3*d*d+2*d+4

def markPair (a b : Bool) (x : Coin) : ℝ := if x.1=a ∧ x.2=b then 1 else 0
def markLeft (a : Bool) (x : Coin) : ℝ := if x.1=a then 1 else 0
def markRight (b : Bool) (x : Coin) : ℝ := if x.2=b then 1 else 0

lemma markPair_range (a b : Bool) (x : Coin) : 0 ≤ markPair a b x ∧ markPair a b x≤1 := by
  unfold markPair
  split <;> norm_num

lemma markLeft_range (a : Bool) (x : Coin) : 0 ≤ markLeft a x ∧ markLeft a x≤1 := by
  unfold markLeft
  split <;> norm_num

lemma markRight_range (b : Bool) (x : Coin) : 0 ≤ markRight b x ∧ markRight b x≤1 := by
  unfold markRight
  split <;> norm_num

lemma avg4_expand (f : Coin→ℝ) :
    avg4 f=(f (false,false)+f (false,true)+f (true,false)+f (true,true))/4 := by
  unfold avg4
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

lemma avg_pair (a b : Bool) : avg4 (markPair a b)=1/4 := by
  cases a <;> cases b <;> norm_num [avg4_expand,markPair]

lemma avg_left (a : Bool) : avg4 (markLeft a)=1/2 := by
  cases a <;> norm_num [avg4_expand,markLeft]

lemma avg_right (a : Bool) : avg4 (markRight a)=1/2 := by
  cases a <;> norm_num [avg4_expand,markRight]

structure Trial (d : ℕ) where
  Label : Type
  fi : Fintype Label
  rows : Label ↪ Addr d
  cols : Label ↪ Addr d
  test : Label → Coin → ℝ
  test_range : ∀ j z,0 ≤ test j z ∧ test j z≤1
  sign : ℝ
  unit_sign : sign=1 ∨ sign=-1

def attained {d : ℕ} (T : Trial d) (B : Pack d) : ℝ :=
  @coinTotal (Addr d) T.Label T.fi T.rows T.cols T.test B

def expected {d : ℕ} (T : Trial d) : ℝ := @expectation T.Label T.fi T.test

def trialFails {d : ℕ} (T : Trial d) (B : Pack d) : Prop :=
  (width d:ℝ)≤T.sign*(attained T B-expected T)

lemma trial_bound {d : ℕ} (T : Trial d) :
    (((univ : Finset (Pack d)).filter (trialFails T)).card:ℝ) ≤
      (Fintype.card (Pack d):ℝ)/(2:ℝ)^penalty d := by
  letI : Fintype T.Label := T.fi
  let n := Fintype.card T.Label
  let s : ℝ := 2^((d+1)/2)
  let a : ℝ := 3*(d:ℝ)+3
  let rate := a/s
  have s0 : 0<s := by unfold s; positivity
  have rr : 0≤rate := div_nonneg (by unfold a; positivity) s0.le
  have ns : (n:ℝ) ≤ s^2 := by
    have h : n≤2^d := by
      have E := Fintype.card_le_of_embedding T.rows
      rwa [Fintype.card_fin] at E
    have h' : n≤(2:ℕ)^((d+1)/2*2) := h.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    unfold s
    rw [←pow_mul]
    exact_mod_cast h'
  have Eq : (width d:ℝ)=a*s := by unfold width a s; push_cast; rfl
  have mulW : rate*(width d:ℝ)=a^2 := by rw [Eq]; unfold rate; field_simp <;> ring
  have sr : s^2*rate^2=a^2 := by unfold rate; field_simp <;> ring
  have e : (n:ℝ)*(rate^2/2) ≤ a^2/2 := by
    have h := mul_le_mul_of_nonneg_right ns (sq_nonneg rate)
    linarith only [h,sr]
  have p : (penalty d:ℝ)≤a^2/2 := by
    unfold penalty a
    push_cast
    nlinarith
  have Q : (2:ℝ)^penalty d≤Real.exp (penalty d:ℝ) := by
    have h : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (penalty d:ℝ)=((penalty d:ℝ)*1) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  have pb : Real.exp ((n:ℝ)*(rate^2/2)-rate*(width d:ℝ)) ≤ 1/(2:ℝ)^penalty d := by
    have h : (n:ℝ)*(rate^2/2)-rate*(width d:ℝ) ≤ -(penalty d:ℝ) := by
      rw [mulW]
      linarith only [e,p]
    apply (Real.exp_le_exp.mpr h).trans
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) Q
  have h := concentration T.rows T.cols T.test T.test_range rate (width d:ℝ) T.sign rr T.unit_sign
  have E : ((univ : Finset (Pack d)).filter (trialFails T)) =
      univ.filter (fun v=>(width d:ℝ)≤T.sign*(coinTotal T.rows T.cols T.test v-expectation T.test)) := by
    ext v
    simp only [mem_filter,trialFails,attained,expected]
  rw [E]
  apply h.trans
  calc
    _ ≤ (Fintype.card (Pack d):ℝ)*(1/(2:ℝ)^penalty d) :=
      mul_le_mul_of_nonneg_left pb (by positivity)
    _ = _ := by ring

def address0 (d : ℕ) : Addr d := ⟨0,by positivity⟩

def bothSet {d : ℕ} (L : Submodule Key (Space d)) (u v : Addr d) : Finset (Addr d×Addr d) :=
  univ.filter (fun a=>a.1≠u ∧ a.2≠v ∧ (delta u a.1,delta v a.2)∈L)

lemma bothSet_mem {d : ℕ} {L : Submodule Key (Space d)} {u v r c : Addr d} :
    (r,c)∈bothSet L u v ↔ r≠u ∧ c≠v ∧ (delta u r,delta v c)∈L := by simp [bothSet]

def node {d : ℕ} {L : Submodule Key (Space d)} {u v : Addr d}
    (x : ↥(bothSet L u v)) : L :=
  ⟨(delta u x.val.1,delta v x.val.2),(bothSet_mem.mp x.property).2.2⟩

def bothRows {d : ℕ} {L : Submodule Key (Space d)} {u v : Addr d}
    (h : Function.Injective (projL L)) : ↥(bothSet L u v) ↪ Addr d where
  toFun x := x.val.1
  inj' := by
    intro a b e
    change a.val.1=b.val.1 at e
    have H : node a=node b := h (by change delta u a.val.1=delta u b.val.1; rw [e])
    have F : delta v a.val.2=delta v b.val.2 := congrArg (fun p : L=>p.val.2) H
    exact Subtype.ext (Prod.ext e (delta_inj v F))

def bothCols {d : ℕ} {L : Submodule Key (Space d)} {u v : Addr d}
    (h : Function.Injective (projR L)) : ↥(bothSet L u v) ↪ Addr d where
  toFun x := x.val.2
  inj' := by
    intro a b e
    change a.val.2=b.val.2 at e
    have H : node a=node b := h (by change delta v a.val.2=delta v b.val.2; rw [e])
    have F : delta u a.val.1=delta u b.val.1 := congrArg (fun p : L=>p.val.1) H
    exact Subtype.ext (Prod.ext (delta_inj u F) e)

def anchor {d : ℕ} (u v : Addr d) (b : Coin) : Key :=
  dotK (vec u) (vec v)+key b.1+key b.2

def wantRow {d : ℕ} (v r : Addr d) (b : Coin) (q : Key) :=
  color (q+dotK (vec r) (vec v)+key b.2)

def wantCol {d : ℕ} (u c : Addr d) (b : Coin) (q : Key) :=
  color (q+dotK (vec u) (vec c)+key b.1)

lemma want_algebra : ∀ x y z q : Key,x=q+y+z ↔ y+x+z=q := by decide +kernel

lemma row_wanted {d : ℕ} (B : Pack d) (v r : Addr d) (b : Coin) (hb : B.2 v=b.2) (q : Key) :
    B.1 r=wantRow v r b q ↔ value B r v=q := by
  unfold wantRow value
  rw [←key_inj.eq_iff,key_color,hb]
  exact want_algebra _ _ _ _

lemma col_wanted {d : ℕ} (B : Pack d) (u c : Addr d) (b : Coin) (hb : B.1 u=b.1) (q : Key) :
    B.2 c=wantCol u c b q ↔ value B u c=q := by
  unfold wantCol value
  rw [←key_inj.eq_iff,key_color,hb,add_right_comm (dotK (vec u) (vec c))]
  exact want_algebra _ _ _ _

def rowReq {d : ℕ} (u v r c : Addr d) (b : Coin) :=
  wantRow v r b (dotK (delta u r) (delta v c)+anchor u v b)
def colReq {d : ℕ} (u v r c : Addr d) (b : Coin) :=
  wantCol u c b (dotK (delta u r) (delta v c)+anchor u v b)

def graphTrial {d : ℕ} (u v : Addr d) (b : Coin) (L : Submodule Key (Space d))
    (h₁ : Function.Injective (projL L)) (h₂ : Function.Injective (projR L)) : Trial d where
  Label := ↥(bothSet L u v)
  fi := inferInstance
  rows := bothRows h₁
  cols := bothCols h₂
  test := fun a=>markPair (rowReq u v a.val.1 a.val.2 b) (colReq u v a.val.1 a.val.2 b)
  test_range := fun _=>markPair_range _ _
  sign := 1
  unit_sign := Or.inl rfl

def leftWitness {d : ℕ} {L : Submodule Key (Space d)} {u : Addr d} (r : ↥(firstSet L u)) : Word d :=
  ((firstSet_mem.mp r.property).2).choose

def rightWitness {d : ℕ} {L : Submodule Key (Space d)} {v : Addr d} (r : ↥(secondSet L v)) : Word d :=
  ((secondSet_mem.mp r.property).2).choose

lemma leftWitness_mem {d : ℕ} {L : Submodule Key (Space d)} {u : Addr d} (r : ↥(firstSet L u)) :
    (delta u r.val,leftWitness r)∈L := ((firstSet_mem.mp r.property).2).choose_spec

lemma rightWitness_mem {d : ℕ} {L : Submodule Key (Space d)} {v : Addr d} (r : ↥(secondSet L v)) :
    (rightWitness r,delta v r.val)∈L := ((secondSet_mem.mp r.property).2).choose_spec

def rowTrial {d : ℕ} (u v : Addr d) (b : Coin) (L : Submodule Key (Space d)) : Trial d where
  Label := ↥(firstSet L u)
  fi := inferInstance
  rows := ⟨Subtype.val,Subtype.val_injective⟩
  cols := ⟨Subtype.val,Subtype.val_injective⟩
  test := fun r=>markLeft (wantRow v r.val b (dotK (delta u r.val) (leftWitness r)+anchor u v b))
  test_range := fun _=>markLeft_range _
  sign := 1
  unit_sign := Or.inl rfl

def colTrial {d : ℕ} (u v : Addr d) (b : Coin) (L : Submodule Key (Space d)) : Trial d where
  Label := ↥(secondSet L v)
  fi := inferInstance
  rows := ⟨Subtype.val,Subtype.val_injective⟩
  cols := ⟨Subtype.val,Subtype.val_injective⟩
  test := fun r=>markRight (wantCol u r.val b (dotK (rightWitness r) (delta v r.val)+anchor u v b))
  test_range := fun _=>markRight_range _
  sign := 1
  unit_sign := Or.inl rfl

def baseSet (d : ℕ) : Finset (Addr d) := univ.erase (address0 d)

def baseTrial (d : ℕ) (b : Coin) : Trial d where
  Label := ↥(baseSet d)
  fi := inferInstance
  rows := ⟨Subtype.val,Subtype.val_injective⟩
  cols := ⟨Subtype.val,Subtype.val_injective⟩
  test := fun r=>markPair (rowReq (address0 d) (address0 d) r.val r.val b)
      (colReq (address0 d) (address0 d) r.val r.val b)
  test_range := fun _=>markPair_range _ _
  sign := -1
  unit_sign := Or.inr rfl

abbrev Config (d : ℕ) := (Addr d × Addr d) × (Coin × ((Fin d→Space d) × Coin))

def inConfig {d : ℕ} (cfg : Config d) : Submodule Key (Space d) := Submodule.span Key (Set.range cfg.2.2.1)

def configTrial {d : ℕ} (cfg : Config d) : Option (Trial d) :=
  let L := inConfig cfg
  let u := cfg.1.1
  let v := cfg.1.2
  let b := cfg.2.1
  match cfg.2.2.2 with
  | (false,false) =>
    if h : Function.Injective (projL L) ∧ Function.Injective (projR L) then
      some (graphTrial u v b L h.1 h.2) else none
  | (false,true) => some (rowTrial u v b L)
  | (true,false) => some (colTrial u v b L)
  | (true,true) => some (baseTrial d b)

lemma config_graph {d : ℕ} (u v : Addr d) (b : Coin) (F : Fin d→Space d)
    (L : Submodule Key (Space d)) (h : Submodule.span Key (Set.range F)=L)
    (hL : Function.Injective (projL L)) (hR : Function.Injective (projR L)) :
    configTrial ((u,v),b,F,(false,false))=some (graphTrial u v b L hL hR) := by
  subst L
  change (if h' : Function.Injective (projL (Submodule.span Key (Set.range F))) ∧
      Function.Injective (projR (Submodule.span Key (Set.range F)))
    then some (graphTrial u v b _ h'.1 h'.2) else none) = _
  rw [dif_pos ⟨hL,hR⟩]

def badConfig {d : ℕ} (cfg : Config d) (B : Pack d) : Prop :=
  (configTrial cfg).elim False (fun T=>trialFails T B)

def sampledGood {d : ℕ} (B : Pack d) : Prop := ∀ cfg : Config d, ¬badConfig cfg B

lemma config_exp_card (d : ℕ) : Fintype.card (Config d)=2^(2*d*d+2*d+4) := by
  have dS : Fintype.card (Space d)=2^(2*d) := by
    rw [Fintype.card_prod,wordCard,←pow_add,Nat.two_mul]
  have fS : Fintype.card (Fin d→Space d)=2^(2*d*d) := by
    rw [Fintype.card_fun,Fintype.card_fin,dS,←pow_mul]
  change (Fintype.card ((Addr d×Addr d) × (Coin × ((Fin d→Space d)×Coin))))=_
  simp only [Fintype.card_prod,Fintype.card_fin,cardinal_coin,fS]
  change (2:ℕ)^d*2^d*(2^2*(2^(2*d*d)*2^2))=_
  simp only [←pow_add]
  congr 1
  omega

lemma good_count (d : ℕ) :
    2^(d*d)*((univ : Finset (Pack d)).filter (fun B=>¬sampledGood B)).card≤2^(2*2^d) := by
  let U := (univ : Finset (Pack d))
  let F := U.filter (fun B=>¬sampledGood B)
  let E (cfg : Config d) := U.filter (badConfig cfg)
  have inc : F⊆univ.biUnion E := by
    intro a ha
    have h := (mem_filter.mp ha).2
    unfold sampledGood at h
    push_neg at h
    obtain ⟨c,hc⟩ := h
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  have e (cfg : Config d) : ((E cfg).card:ℝ)≤(Fintype.card (Pack d):ℝ)/(2:ℝ)^penalty d := by
    cases h : configTrial cfg with
    | none =>
      have he : E cfg=∅ := by
        ext x
        simp only [E,mem_filter,notMem_empty,iff_false]
        intro hX
        have H := hX.2
        unfold badConfig at H
        rw [h] at H
        exact H
      rw [he,card_empty,Nat.cast_zero]
      positivity
    | some T =>
      have he : E cfg=univ.filter (trialFails T) := by
        ext x
        simp only [E,U,mem_filter,mem_univ,true_and]
        unfold badConfig
        simp only [h,Option.elim_some]
      rw [he]
      exact trial_bound T
  have hs : (F.card:ℝ) ≤ (Fintype.card (Config d):ℝ)*
      ((Fintype.card (Pack d):ℝ)/(2:ℝ)^penalty d) := by
    have h := (card_le_card inc).trans (card_biUnion_le (s:=univ) (t:=E))
    calc
      _ ≤ ∑ cfg : Config d, ((E cfg).card:ℝ) := by exact_mod_cast h
      _ ≤ ∑ _cfg : Config d,(Fintype.card (Pack d):ℝ)/(2:ℝ)^penalty d := sum_le_sum (fun cfg _=>e cfg)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  have hp : (2:ℝ)^(d*d)*(Fintype.card (Config d):ℝ)=(2:ℝ)^penalty d := by
    rw [config_exp_card,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    congr 1
    unfold penalty
    ring
  have hF : (2:ℝ)^(d*d)*(F.card:ℝ) ≤ (Fintype.card (Pack d):ℝ) := by
    have h := mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤(2:ℝ)^(d*d) by positivity)
    rw [←mul_assoc,hp,mul_div_cancel₀ _ (by positivity)] at h
    exact h
  have h := (show 2^(d*d)*F.card≤Fintype.card (Pack d) by exact_mod_cast hF)
  rwa [card_flips,Fintype.card_fin] at h

lemma upper_sample {d : ℕ} {T : Trial d} {B : Pack d} (h : ¬trialFails T B) (hs : T.sign=1) :
    attained T B ≤ expected T+(width d:ℝ) := by
  unfold trialFails at h
  rw [hs,one_mul] at h
  linarith

lemma lower_sample {d : ℕ} {T : Trial d} {B : Pack d} (h : ¬trialFails T B) (hs : T.sign=-1) :
    expected T-(width d:ℝ) ≤ attained T B := by
  unfold trialFails at h
  rw [hs,neg_one_mul] at h
  linarith

lemma test_found {d : ℕ} {B : Pack d} (h : sampledGood B) (c : Config d) (T : Trial d)
    (ht : configTrial c=some T) : ¬trialFails T B := by
  have H := h c
  simpa only [badConfig,ht,Option.elim_some] using H

lemma exp_graph {d : ℕ} (u v : Addr d) (b : Coin) (L : Submodule Key (Space d))
    (hL : Function.Injective (projL L)) (hR : Function.Injective (projR L)) :
    expected (graphTrial u v b L hL hR) = ((bothSet L u v).card:ℝ)/4 := by
  unfold expected expectation graphTrial
  simp only [avg_pair,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  ring

lemma exp_rows {d : ℕ} (u v : Addr d) (b : Coin) (L : Submodule Key (Space d)) :
    expected (rowTrial u v b L) = ((firstSet L u).card:ℝ)/2 := by
  unfold expected expectation rowTrial
  simp only [avg_left,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  ring

lemma exp_cols {d : ℕ} (u v : Addr d) (b : Coin) (L : Submodule Key (Space d)) :
    expected (colTrial u v b L) = ((secondSet L v).card:ℝ)/2 := by
  unfold expected expectation colTrial
  simp only [avg_right,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  ring

lemma exp_base {d : ℕ} (b : Coin) :
    expected (baseTrial d b) = ((2^d-1:ℕ):ℝ)/4 := by
  change (∑ r : ↥(baseSet d),avg4 (markPair _ _))=_
  have e : Fintype.card (↥(baseSet d))=2^d-1 := by
    rw [Fintype.card_coe,baseSet,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp only [avg_pair,sum_const,nsmul_eq_mul,card_univ,e]
  ring

lemma count_hits {d g : ℕ} (T : Trial d) (B : Pack d) (e : Fin g ↪ T.Label)
    (h : ∀ j,T.test (e j) (B.1 (T.rows (e j)),B.2 (T.cols (e j)))=1) : (g:ℝ)≤attained T B := by
  letI : Fintype T.Label := T.fi
  let f (a : T.Label) := T.test a (B.1 (T.rows a),B.2 (T.cols a))
  have h1 : (∑ a∈univ.image e,f a)=(g:ℝ) := by
    rw [sum_image e.injective.injOn]
    simp [f,h,nsmul_eq_mul]
  change (g:ℝ) ≤ ∑ a,f a
  rw [←h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>(T.test_range _ _).1)

lemma divisor_four {d : ℕ} (hd : 2≤d) :
    ((2^d/4 : ℕ):ℝ)=(2:ℝ)^d/4 := by
  have hD : 4∣(2:ℕ)^d := ⟨2^(d-2),by
    nth_rw 1 [show d=2+(d-2) by omega]
    rw [pow_add]
    rfl⟩
  rw [Nat.cast_div hD (by norm_num : (4:ℝ)≠0),Nat.cast_pow,Nat.cast_ofNat] <;> norm_num

lemma two_half {d : ℕ} (hd : 0<d) : ((2:ℝ)^(d-1))/2=(2:ℝ)^d/4 := by
  nth_rw 2 [show d=d-1+1 by omega]
  rw [pow_succ]
  ring

lemma matching_upper {d g : ℕ} (hd : 2≤d) (B : Pack d) (h : sampledGood B)
    (m : Match (flippedTable B) g) : g≤2^d/4+width d := by
  obtain ⟨u,v,r,c,hn,hdiag,hcross⟩ := m
  let f (p : Fin g) : Space d := (delta u (r p),delta v (c p))
  let L := Submodule.span Key (Set.range f)
  have iso : Isotropic L := span_iso f (fun a b=>
    (cross_target B u v (r a) (r b) (c a) (c b) (hdiag a).2 (hdiag b).2).mp (hcross a b))
  have memL (p : Fin g) : f p∈L := Submodule.subset_span ⟨p,rfl⟩
  obtain ⟨F,hF⟩ := iso_span_tuple L iso
  let bits : Coin := (B.1 u,B.2 v)
  have anchor_eq : anchor u v bits=value B u v := rfl
  have hTarget (p : Fin g) :=
    (diag_target B u v (r p) (c p)).mp (hdiag p)
  have wantR (p : Fin g) : B.1 (r p) = rowReq u v (r p) (c p) bits := by
    unfold rowReq
    apply (row_wanted B v (r p) bits rfl _).mpr
    rw [anchor_eq]
    exact (hTarget p).1
  have wantC (p : Fin g) : B.2 (c p) = colReq u v (r p) (c p) bits := by
    unfold colReq
    apply (col_wanted B u (c p) bits rfl _).mpr
    rw [anchor_eq]
    exact (hTarget p).2
  have rule (T : Trial d) (hp : ¬trialFails T B) (s : T.sign=1)
      (hc : (g:ℝ)≤attained T B) (he : expected T≤(2:ℝ)^d/4) :
      g≤2^d/4+width d := by
    have Hy := hc.trans ((upper_sample hp s).trans (add_le_add he (le_refl _)))
    rw [←divisor_four hd,←Nat.cast_add] at Hy
    exact_mod_cast Hy
  by_cases hL : Function.Injective (projL L)
  · by_cases hR : Function.Injective (projR L)
    · let T := graphTrial u v bits L hL hR
      have pass : ¬trialFails T B := test_found h ((u,v),bits,F,(false,false)) T
        (config_graph u v bits F L hF hL hR)
      let P (p : Fin g) : ↥(bothSet L u v) := ⟨(r p,c p),bothSet_mem.mpr ⟨(hn p).1,(hn p).2,memL p⟩⟩
      let e : Fin g ↪ T.Label := ⟨P,fun a b he=>r.injective (congrArg (fun x : ↥(bothSet L u v)=>x.val.1) he)⟩
      have hit : (g:ℝ)≤attained T B := by
        apply count_hits T B e
        intro p
        change markPair (rowReq u v (r p) (c p) bits) (colReq u v (r p) (c p) bits) (B.1 (r p),B.2 (c p))=1
        exact if_pos ⟨wantR p,wantC p⟩
      have he : expected T ≤ (2:ℝ)^d/4 := by
        change expected (graphTrial u v bits L hL hR)≤_
        rw [exp_graph]
        have U := Fintype.card_le_of_embedding (@bothRows d L u v hL)
        rw [Fintype.card_coe,Fintype.card_fin] at U
        exact div_le_div_of_nonneg_right (by exact_mod_cast U) (by norm_num)
      exact rule T pass rfl hit he
    · let T := colTrial u v bits L
      have pass : ¬trialFails T B := test_found h ((u,v),bits,F,(true,false)) T
        (by unfold configTrial inConfig T; simp [hF])
      let P (p : Fin g) : ↥(secondSet L v) :=
        ⟨c p,secondSet_mem.mpr ⟨(hn p).2,delta u (r p),memL p⟩⟩
      let e : Fin g ↪ T.Label := ⟨P,fun a b he=>c.injective (congrArg Subtype.val he)⟩
      have hit : (g:ℝ)≤attained T B := by
        apply count_hits T B e
        intro p
        change markRight
          (wantCol u (c p) bits (dotK (rightWitness (P p)) (delta v (c p))+anchor u v bits))
          (B.1 (c p),B.2 (c p))=1
        have eq := fiber_dot_left iso (rightWitness_mem (P p)) (memL p)
        change dotK (rightWitness (P p)) (delta v (c p)) =
          dotK (delta u (r p)) (delta v (c p)) at eq
        rw [eq]
        exact if_pos (wantC p)
      have he : expected T ≤ (2:ℝ)^d/4 := by
        change expected (colTrial u v bits L)≤_
        rw [exp_cols,←two_half (by omega : 0<d)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast few_second L iso v hR) (by norm_num)
      exact rule T pass rfl hit he
  · let T := rowTrial u v bits L
    have pass : ¬trialFails T B := test_found h ((u,v),bits,F,(false,true)) T
      (by unfold configTrial inConfig T; simp [hF])
    let P (p : Fin g) : ↥(firstSet L u) :=
      ⟨r p,firstSet_mem.mpr ⟨(hn p).1,delta v (c p),memL p⟩⟩
    let e : Fin g ↪ T.Label := ⟨P,fun a b he=>r.injective (congrArg Subtype.val he)⟩
    have hit : (g:ℝ)≤attained T B := by
      apply count_hits T B e
      intro p
      change markLeft
        (wantRow v (r p) bits (dotK (delta u (r p)) (leftWitness (P p))+anchor u v bits))
        (B.1 (r p),B.2 (r p))=1
      have eq := fiber_dot_right iso (leftWitness_mem (P p)) (memL p)
      change dotK (delta u (r p)) (leftWitness (P p)) =
        dotK (delta u (r p)) (delta v (c p)) at eq
      rw [eq]
      exact if_pos (wantR p)
    have he : expected T ≤ (2:ℝ)^d/4 := by
      change expected (rowTrial u v bits L)≤_
      rw [exp_rows,←two_half (by omega : 0<d)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast few_first L iso u hL) (by norm_num)
    exact rule T pass rfl hit he

lemma matching_lower {d g : ℕ} (hd : 2≤d) (B : Pack d) (h : sampledGood B)
    (hg : g+width d+1≤2^d/4) : Match (flippedTable B) g := by
  let u := address0 d
  let b : Coin := (B.1 u,B.2 u)
  let T := baseTrial d b
  have pass : ¬trialFails T B := test_found h ((u,u),b,(fun _=>0),(true,true)) T rfl
  let G : Finset ↥(baseSet d) := univ.filter
    (fun r=>B.1 r.val=rowReq u u r.val r.val b ∧ B.2 r.val=colReq u u r.val r.val b)
  have C : attained T B=(G.card:ℝ) := by
    unfold attained coinTotal T baseTrial
    change (∑ r : ↥(baseSet d),markPair (rowReq u u r.val r.val b) (colReq u u r.val r.val b)
        (B.1 r.val,B.2 r.val))=(G.card:ℝ)
    unfold markPair G
    rw [natCast_card_filter]
  have sl := lower_sample pass (rfl : T.sign=-1)
  rw [C,show expected T=((2^d-1:ℕ):ℝ)/4 from exp_base b] at sl
  have hN : 1≤(2:ℕ)^d := by
    have h : (0:ℕ)<2^d := by positivity
    omega
  rw [Nat.cast_sub hN,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at sl
  have e : (g:ℝ)+(width d:ℝ)+1≤(2:ℝ)^d/4 := by
    rw [←divisor_four hd]
    exact_mod_cast hg
  have gC : g≤G.card := by
    have H : (g:ℝ)≤(G.card:ℝ) := by linarith only [sl,e]
    exact_mod_cast H
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin g) (β:=↥G)
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact gC)
  let r : Fin g ↪ Addr d := ⟨fun p=>(E p).val.val,fun a b h=>E.injective (Subtype.ext (Subtype.ext h))⟩
  have not_u (a : Fin g) : r a≠u := (mem_erase.mp (E a).val.property).1
  have hdiag (a : Fin g) :
      flippedTable B (r a) (r a)=flippedTable B (r a) u ∧
      flippedTable B (r a) u=flippedTable B u (r a) := by
    obtain ⟨hL,hR⟩ := (mem_filter.mp (E a).property).2
    apply (diag_target B u u (r a) (r a)).mpr
    refine ⟨(row_wanted B u (r a) b rfl _).mp hL,(col_wanted B u (r a) b rfl _).mp hR⟩
  refine ⟨u,u,r,r,fun p=>⟨not_u p,not_u p⟩,hdiag,?_⟩
  intro x y
  apply (cross_target B u u (r x) (r y) (r x) (r y) (hdiag x).2 (hdiag y).2).mpr
  rw [symp_def,dot_sym (delta u (r y)),cancel_key]

def lookupGood {d : ℕ} (B : Pack d) :=
  ∀ g k : ℕ, 0 < k → g+k+2=2*2^d →
    (g+width d+1≤2^d/4 → Fits (flippedTable B) k g) ∧
    (Fits (flippedTable B) k g → g≤2^d/4+width d)

lemma stable_lookup {d : ℕ} (hd : 2≤d) (B : Pack d) (h : sampledGood B) : lookupGood B := by
  intro g k hk ht
  have ht' : g+k+2=2^d+2^d := by simpa only [Nat.two_mul] using ht
  refine ⟨fun hN=>backward ht' (matching_lower hd B h hN),fun hN=>?_⟩
  have sr := separate_of_card (flippedTable B) (sep_rows hd B)
  have sc := separate_of_card (fun j i=>flippedTable B i j) (sep_columns hd B)
  exact matching_upper hd B h (forest_match sr sc hN ht')

lemma lookup_count (d : ℕ) (hd : 2≤d) :
    2^(d*d)*((univ : Finset (Pack d)).filter (fun B=>¬lookupGood B)).card≤2^(2*2^d) := by
  have h : univ.filter (fun B : Pack d=>¬lookupGood B)⊆univ.filter (fun B=>¬sampledGood B) := by
    intro B hB
    exact mem_filter.mpr ⟨mem_univ _,fun h=>(mem_filter.mp hB).2 (stable_lookup hd B h)⟩
  exact (Nat.mul_le_mul_left _ (card_le_card h)).trans (good_count d)

def formalFits {d : ℕ} (A : Addr d → Addr d → Bool) (g k : ℕ) : Prop :=
  ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
    C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
    ReadsBack (2^d+2^d) C ∧ (∀ i, tap i < 2^d+2^d+C.size) ∧
    ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) = A i j

def formalGood {d : ℕ} (A : Addr d → Addr d → Bool) : Prop :=
  ∀ g k : ℕ, 0 < k → g+k+2=2*2^d →
    (g+width d+1≤2^d/4 → formalFits A g k) ∧
    (formalFits A g k → g≤2^d/4+width d)

lemma formal_fits {d g k : ℕ} (A : Addr d → Addr d → Bool) : formalFits A g k ↔ Fits A k g := by
  constructor
  · rintro ⟨C,tap,L,hc,hm,hr,hi,he⟩
    refine ⟨C,tap,L,hc,hr,?_,hi,he⟩
    intro p hp
    have h := hm p hp
    exact ⟨by simpa using h.1,h.2⟩
  · rintro ⟨C,tap,L,hc,hr,hm,hi,he⟩
    refine ⟨C,tap,L,hc,?_,hr,hi,he⟩
    intro p hp
    have h := hm p hp
    exact ⟨by simpa using h.1,h.2⟩

lemma formal_inherit {d : ℕ} (B : Pack d) (A : Addr d → Addr d → Bool)
    (hB : lookupGood B) (hA : ∀ i j, flippedTable B i j=A i j) : formalGood A := by
  rw [←funext (fun i=>funext (hA i))]
  intro g k hg hk
  rw [formal_fits]
  exact hB g k hg hk

lemma predicate_bound {d : ℕ} (hd : 2≤d) (G : Pack d→Prop)
    [DecidablePred (fun B=>¬G B)] (U : Finset (Pack d))
    (hG : ∀ B,lookupGood B → G B) :
    2^(d*d)*(U.filter (fun B=>¬G B)).card≤2^(2*2^d) := by
  have sub : U.filter (fun B=>¬G B) ⊆ univ.filter (fun B=>¬lookupGood B) := by
    intro B hB
    exact mem_filter.mpr ⟨mem_univ _,fun h=>(mem_filter.mp hB).2 (hG B h)⟩
  exact (Nat.mul_le_mul_left (2^(d*d)) (card_le_card sub)).trans (lookup_count d hd)

end

end Trials

end PEqualNP.Outside.L_lib_2347_aux

theorem PEqualNP.Outside.L_lib_2347 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : ℕ, 2 ≤ d →
  let N := 2^d
  let W := (3*d+3)*2^((d+1)/2)
  let dot := fun (i j : Fin N) => decide (
    ((List.range d).countP (fun t => i.val.testBit t && j.val.testBit t)) % 2 = 1)
  let good := fun (B : (Fin N → Bool) × (Fin N → Bool)) =>
    ∀ g k : ℕ, 0 < k → g+k+2 = 2*N →
      let fits := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
          (L : (Fin k → Bool) → Bool),
        C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧
        (∀ i, tap i < N+N+C.size) ∧
        ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) =
          xor (dot i j) (xor (B.1 i) (B.2 j))
      (g+W+1 ≤ N/4 → fits) ∧ (fits → g ≤ N/4+W)
  2^(d*d) * (Finset.univ.filter (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ good B)).card
    ≤ 2^(2*N) := by
  intro d hd N W dot good
  refine @L_lib_2347_aux.predicate_bound d hd good (fun B=>Classical.propDecidable (¬good B)) _ ?_
  intro B hB
  change L_lib_2347_aux.formalGood (fun i j=>xor (dot i j) (xor (B.1 i) (B.2 j)))
  refine L_lib_2347_aux.formal_inherit B _ hB ?_
  intro i j
  unfold L_lib_2347_aux.flippedTable L_lib_2347_aux.value
  rw [L_lib_2347_aux.color_add,L_lib_2347_aux.color_add,L_lib_2347_aux.addr_dot,
    L_lib_2347_aux.color_key,L_lib_2347_aux.color_key,Bool.xor_assoc]
  unfold dot
  refine congrArg (fun b=>xor b (xor (B.1 i) (B.2 j))) ?_
  exact @L_lib_2347_aux.congr_decide _ _ (instDecidableEqNat _ _) (Classical.propDecidable _) Iff.rfl
