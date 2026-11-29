import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17864

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def D : Finset (Fin 13) :=
  {(0 : Fin 13), (1 : Fin 13), (3 : Fin 13), (9 : Fin 13)}

def ptLine (p l : Fin 13) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x = p)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (x = l)

def quadIn (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun x : Fin 13 => Decidable.decide (x ∈ Q)) ++
    List.ofFn fun x : Fin 13 => Decidable.decide (∀ y ∈ Q, y - x ∉ D)

def isQuad (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, (Q.filter fun p => p - l ∈ D).card ≤ 2

def valid (C : Circuit) (ins : List ℕ) : Prop :=
  let ext : List Bool → List Bool := fun v => v ++ [ins.any fun i => v.getD i false]
  (∀ p l : Fin 13, p - l ∈ D → C.eval (ext (ptLine p l)) = true) ∧
    ∀ Q : Finset (Fin 13), isQuad Q → C.eval (ext (quadIn Q)) = false

def noAA (C : Circuit) : Prop :=
  ¬∃ (j : Fin C.gates.length), ∃ w ∈ (C.gates.get j).inputs,
    (C.gates.get j).op = .and ∧ 27 ≤ w ∧ ∃ i : Fin C.gates.length,
      w = 27+i.val ∧ (C.gates.get i).op = .and

def lastOr (C : Circuit) : Prop := (NestedCover.gateAt C (C.size-1)).op = .or
def good (s : ℕ) (ins : List ℕ) : Prop :=
  ∃ C : Circuit,
    C.size = s ∧
    Monotone2 C ∧
    (∀ j : Fin C.gates.length, ∀ a ∈ (C.gates.get j).inputs, a < 27 + j.val) ∧
    noAA C ∧ lastOr C ∧ valid C ins

def wireMap (σ τ : Fin 13 → Fin 13) (w : ℕ) : ℕ :=
  if h1 : w < 13 then (σ ⟨w, h1⟩).val
  else if h2 : w < 26 then 13 + (τ ⟨w - 13, by omega⟩).val
  else w

def mapCircuit (σ τ : Fin 13 → Fin 13) (C : Circuit) : Circuit :=
  ⟨C.gates.map fun g => ⟨g.op, g.inputs.map (wireMap σ τ)⟩, wireMap σ τ C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma getD_append_left_lt (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl w.length)]
  simp

lemma getD_ge_len (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

lemma ptLine_len (p l : Fin 13) : (ptLine p l).length = 26 := by
  simp [ptLine]

lemma quadIn_len (Q : Finset (Fin 13)) : (quadIn Q).length = 26 := by
  simp [quadIn]

lemma wireMap_lt26 (σ τ : Fin 13 → Fin 13) (w : ℕ) (hw : w < 26) :
    wireMap σ τ w < 26 := by
  unfold wireMap
  split_ifs with h1
  · have := (σ ⟨w, h1⟩).isLt; omega
  · have := (τ ⟨w - 13, by omega⟩).isLt; omega

lemma wireMap_ge26 (σ τ : Fin 13 → Fin 13) (w : ℕ) (hw : 26 ≤ w) :
    wireMap σ τ w = w := by
  unfold wireMap
  have h1 : ¬ w < 13 := by omega
  have h2 : ¬ w < 26 := by omega
  simp [h1, h2]

lemma get_map (σ τ : Fin 13 → Fin 13) (C : Circuit)
    (j : Fin (mapCircuit σ τ C).gates.length) :
    (mapCircuit σ τ C).gates.get j =
      ⟨(C.gates.get ⟨j.val,by simpa [mapCircuit] using j.isLt⟩).op,
        (C.gates.get ⟨j.val,by simpa [mapCircuit] using j.isLt⟩).inputs.map (wireMap σ τ)⟩ := by
  simp [mapCircuit,List.get_eq_getElem]

lemma mapped_noAA (σ τ : Fin 13 → Fin 13) (C : Circuit) (h : noAA C) :
    noAA (mapCircuit σ τ C) := by
  rintro ⟨j,w,hmem,hand,hw,i,hi,hprev⟩
  rw [get_map] at hmem hand hprev
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
  have high : 26 ≤ a := by
    by_contra! low
    have := wireMap_lt26 σ τ a low
    omega
  rw [wireMap_ge26 σ τ a high] at hw hi
  exact h ⟨⟨j.val,by simpa [mapCircuit] using j.isLt⟩,a,ha,hand,hw,
    ⟨i.val,by simpa [mapCircuit] using i.isLt⟩,hi,hprev⟩

lemma mapped_last (σ τ : Fin 13 → Fin 13) (C : Circuit) (h : lastOr C) :
    lastOr (mapCircuit σ τ C) := by
  cases hg : C.gates with
  | nil => simp [lastOr,NestedCover.gateAt,mapCircuit,Circuit.size,hg,List.getD_eq_getElem?_getD]
  | cons a as =>
    have bound : C.size-1<C.gates.length := by simp [Circuit.size,hg]
    have len : (mapCircuit σ τ C).size=C.size := by simp [mapCircuit,Circuit.size]
    have bound' : C.size-1 < (mapCircuit σ τ C).gates.length := by simpa [mapCircuit] using bound
    change ((mapCircuit σ τ C).gates.getD ((mapCircuit σ τ C).size-1) _).op = _
    change (C.gates.getD (C.size-1) _).op = _ at h
    rw [len,List.getD_eq_getElem _ _ bound']
    rw [List.getD_eq_getElem _ _ bound] at h
    simpa [mapCircuit] using h

open NestedCover
attribute [local instance] gateOpDecEq

-- Encode a missing source as an empty row and a copied source as a singleton.
def reads (r : Option Nat) (i : Nat) : List Nat := if i=26 then r.toList else [i]
def mappedInputs (r : Option Nat) (xs : List Nat) := xs.flatMap (reads r)
def absent (r : Option Nat) (xs : List Nat) : Prop := r=none ∧ 26∈xs
instance (r : Option Nat) (xs : List Nat) : Decidable (absent r xs) := inferInstanceAs (Decidable (_ ∧ _))
def changed (r : Option Nat) (g : Gate) : Gate :=
  if g.op=.and ∧ absent r g.inputs then ⟨.or,[]⟩ else ⟨g.op,mappedInputs r g.inputs⟩

lemma mapped_length (r : Option Nat) (xs : List Nat) : (mappedInputs r xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [mappedInputs]
  | cons x xs ih =>
    have h : (reads r x).length ≤ 1 := by
      cases r <;> by_cases e : x=26 <;> simp [reads,e]
    change (reads r x ++ mappedInputs r xs).length ≤ xs.length+1
    rw [List.length_append]; omega

lemma changed_struct (r : Option Nat) (g : Gate) :
    ((changed r g).op=.and → g.op=.and) ∧ (g.op=.or → (changed r g).op=.or) ∧
    ((changed r g).op = g.op ∨ (changed r g).op = .or) ∧
    (changed r g).inputs.length ≤ g.inputs.length ∧
    (∀ w ∈ (changed r g).inputs, w ∈ mappedInputs r g.inputs) := by
  unfold changed
  split
  · simp
  · simp [mapped_length]

lemma mapped_origin {r : Option Nat} (hr : ∀ a ∈ r, a<26) {xs : List Nat} {w : Nat}
    (h : w ∈ mappedInputs r xs) : w<26 ∨ w∈xs := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  by_cases eqn : i=26
  · left
    simp only [reads,eqn,if_true,Option.mem_toList] at h
    exact hr _ h
  · right
    have hw : w=i := by simpa [reads,eqn] using h
    exact hw.symm ▸ hi

def bit (f : Nat → Bool) (r : Option Nat) := (r.toList).any f
lemma runs_or (r : Option Nat) (xs : List Nat) (f old : Nat → Bool)
    (he : ∀ i, (reads r i).any f = old i) :
    (mappedInputs r xs).any f = xs.any old := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa [mappedInputs,List.any_append,he] using congrArg ((old i) || ·) ih

lemma runs_and (r : Option Nat) (xs : List Nat) (f old : Nat → Bool)
    (he : ∀ i, (reads r i).any f = old i) (ha : ¬absent r xs) :
    (mappedInputs r xs).all f = xs.all old := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have ha' : ¬absent r xs := fun h => ha ⟨h.1,List.mem_cons_of_mem _ h.2⟩
    have h1 : (reads r i).all f = old i := by
      rw [←he i]
      by_cases e : i=26
      · cases hr : r with
        | none => exact False.elim (ha ⟨hr,by simp [e]⟩)
        | some a => simp [reads,e,hr]
      · simp [reads,e]
    change (reads r i ++ mappedInputs r xs).all f = _
    rw [List.all_append,h1,ih ha']; rfl

lemma gate_eval (r : Option Nat) (g : Gate) (f old : Nat → Bool)
    (hm : g.op=.and ∨ g.op=.or) (he : ∀ i, (reads r i).any f = old i) :
    (changed r g).op.eval ((changed r g).inputs.map f) = g.op.eval (g.inputs.map old) := by
  by_cases t : g.op=.and ∧ absent r g.inputs
  · have z : old 26 = false := by rw [←he 26]; simp [reads,t.2.1]
    have hfa : (g.inputs.map old).all id = false := by
      cases eqn : (g.inputs.map old).all id with
      | false => rfl
      | true =>
        have hmem := List.mem_map_of_mem (f:=old) t.2.2
        have := List.all_eq_true.mp eqn _ hmem
        simp [z] at this
    simpa [changed,t,t.1,GateOp.eval] using hfa.symm
  · rw [changed,if_neg t]
    rcases hm with ho|ho
    · simpa [ho,GateOp.eval,List.all_map,Function.comp_def] using
        runs_and r g.inputs f old he (fun ha=>t ⟨ho,ha⟩)
    · simpa [ho,GateOp.eval,List.any_map,Function.comp_def] using runs_or r g.inputs f old he

def splice (r : Option Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (changed r), if C.output=26 then r.getD (27+C.size) else C.output⟩

lemma carry (r : Option Nat) (hr : ∀ a ∈ r, a<26) (gs : List Gate)
    (hm : ∀ g∈gs, g.op=.and ∨ g.op=.or) (w v : List Bool)
    (len : w.length=v.length) (ht : 26<w.length)
    (he : ∀ i, (reads r i).any (fun j=>v.getD j false)=w.getD i false) :
    ∀ i, (reads r i).any (fun j=>((gs.map (changed r)).foldl step v).getD j false) =
      (gs.foldl step w).getD i false := by
  induction gs generalizing w v with
  | nil => exact he
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih (fun h hh=>hm h (by simp [hh])) (step w g) (step v (changed r g))
    · simp [step,len]
    · simp [step]; omega
    · intro i
      by_cases hi : i<w.length
      · rw [getD_append_left_lt w _ _ hi]
        have inn (j : Nat) (hj : j ∈ reads r i) :
            (step v (changed r g)).getD j false = v.getD j false := by
          apply getD_append_left_lt
          by_cases ei : i=26
          · simp only [reads,ei,if_true,Option.mem_toList] at hj
            have := hr _ hj; omega
          · have eqn : j=i := by simpa [reads,ei] using hj
            omega
        rw [←he i]
        exact
          (show (reads r i).any (fun j=>(step v (changed r g)).getD j false) =
            (reads r i).any (fun j=>v.getD j false) from by
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true]
            constructor <;> rintro ⟨j,hj,vj⟩
            · exact ⟨j,hj,(inn j hj) ▸ vj⟩
            · exact ⟨j,hj,(inn j hj).symm ▸ vj⟩)
      · have ne : i≠26 := by omega
        simp only [reads,ne,if_false,List.any_cons,List.any_nil,Bool.or_false]
        by_cases eqn : i=w.length
        · subst i
          have vg := getD_append_self v ((changed r g).op.eval ((changed r g).inputs.map fun i=>v.getD i false))
          have wg := getD_append_self w (g.op.eval (g.inputs.map fun i=>w.getD i false))
          unfold step
          rw [wg,len,vg]
          exact gate_eval r g _ _ (hm g (by simp)) he
        · rw [getD_ge_len _ _ (by simp [step];omega),getD_ge_len _ _ (by simp [step];omega)]

lemma steps_len (gs : List Gate) (w : List Bool) : (gs.foldl step w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih,step,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma splice_eval (r : Option Nat) (hr : ∀ a ∈ r, a<26) (C : Circuit) (hm : Monotone2 C)
    (x : List Bool) (hlen : x.length=26) (b : Bool) :
    (splice r C).eval (x++[b]) = C.eval (x++[r.toList.any fun i=>x.getD i false]) := by
  let v := x++[b]
  let w := x++[r.toList.any fun i=>x.getD i false]
  have len : w.length=v.length := by simp [w,v]
  have ht : 26<w.length := by simp [w,hlen]
  have he (i : Nat) : (reads r i).any (fun j=>v.getD j false)=w.getD i false := by
    by_cases eqn : i=26
    · subst i
      have hw : w.getD 26 false = r.toList.any fun i=>x.getD i false := by
        simpa [hlen] using getD_append_self x (r.toList.any fun i=>x.getD i false)
      rw [hw]; cases orr : r with
      | none => simp [reads]
      | some j =>
        have hj : j<x.length := by have := hr j (by simp [orr]);omega
        simp [reads,v,getD_append_left_lt x _ j hj]
    · simp only [reads,eqn,if_false,List.any_cons,List.any_nil,Bool.or_false]
      by_cases lo : i<x.length
      · simp [v,w,getD_append_left_lt x _ i lo]
      · rw [getD_ge_len _ _ (by simp [v];omega),getD_ge_len _ _ (by simp [w];omega)]
  have hh := carry r hr C.gates (fun g hg=>(hm _ hg).1) w v len ht he C.output
  change ((C.gates.map (changed r)).foldl step v).getD
    (if C.output=26 then r.getD (27+C.size) else C.output) false = (C.gates.foldl step w).getD C.output false
  by_cases eqn : C.output=26
  · cases rs : r with
    | none =>
      have hsz : ((C.gates.map (changed none)).foldl step v).length ≤ 27+C.size := by
        simp [steps_len,Circuit.size,v,hlen]
      simpa [reads,eqn,rs,getD_ge_len _ _ hsz] using hh
    | some j => simpa [reads,eqn,rs] using hh
  · simpa [reads,eqn] using hh


end PEqualNP.Outside.L_meta_17864
