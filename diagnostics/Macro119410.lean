import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_119410.Net

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl step x := rfl

theorem step_length (w : List Bool) (g : Gate) :
    (step w g).length = w.length + 1 := by
  simp [step]

theorem foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, step_length, List.length_cons]
    omega

theorem getD_append_left {l1 l2 : List Bool} {i : ℕ} (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem step_getD_lt (w : List Bool) (g : Gate) {i : ℕ} (hi : i < w.length) :
    (step w g).getD i false = w.getD i false :=
  getD_append_left hi

theorem step_getD_last (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem foldl_getD_lt (gs : List Gate) (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (step w g).length := by rw [step_length]; omega
    rw [ih (step w g) hlt, step_getD_lt w g hi]

def GateOK (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

structure Stock where
  gates : List Gate
  legal : ∀ g ∈ gates, GateOK g

variable {X : Type}
def Stock.has (s : Stock) (w : X → List Bool) (n : ℕ) (f : X → Bool) : Prop :=
  ∃ i < n+s.gates.length, ∀ x, (s.gates.foldl step (w x)).getD i false = f x

structure Grows (w : X → List Bool) (n : ℕ) (s t : Stock) (cost : ℕ) : Prop where
  keep : ∀ f, s.has w n f → t.has w n f
  size : t.gates.length ≤ s.gates.length + cost

theorem unchanged (w : X → List Bool) (n : ℕ) (s : Stock) : Grows w n s s 0 :=
  ⟨fun _ h => h, by simp⟩

theorem compose {w : X → List Bool} {n a b : ℕ} {s t u : Stock}
    (h : Grows w n s t a) (g : Grows w n t u b) : Grows w n s u (a+b) :=
  ⟨fun f hf => g.keep f (h.keep f hf),by have := h.size; have := g.size; omega⟩

def add (s : Stock) (g : Gate) (hg : GateOK g) : Stock :=
  ⟨s.gates ++ [g],by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact s.legal _ h
    · have eq := List.mem_singleton.mp h
      exact eq.symm ▸ hg⟩

theorem emit (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    (s : Stock) (g : Gate) (hg : GateOK g) :
    Grows w n s (add s g hg) 1 ∧ (add s g hg).has w n
      (fun x => g.op.eval (g.inputs.map fun i => (s.gates.foldl step (w x)).getD i false)) := by
  have length (x : X) : (s.gates.foldl step (w x)).length = n+s.gates.length := by
    rw [foldl_length,len]
  constructor
  · constructor
    · intro f ⟨i,hi,eval⟩
      refine ⟨i,by simp [add] <;> omega,?_⟩
      intro x
      simp only [add,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [step_getD_lt _ _ (by rw [length]; exact hi), eval]
    · simp [add]
  · refine ⟨n+s.gates.length,by simp [add] <;> omega,?_⟩
    intro x
    simp only [add,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [←length x,step_getD_last]

theorem binary (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (s : Stock)
    (f g : X → Bool) (hf : s.has w n f) (hg : s.has w n g) (both : Bool) :
    ∃ t, Grows w n s t 1 ∧ t.has w n (fun x => if both then f x && g x else f x || g x) := by
  obtain ⟨i,_,ei⟩ := hf
  obtain ⟨j,_,ej⟩ := hg
  cases both
  · let gate : Gate := ⟨.or,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    simpa [gate,GateOp.eval,ei,ej] using calcGate
  · let gate : Gate := ⟨.and,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    simpa [gate,GateOp.eval,ei,ej] using calcGate

theorem constant (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (s : Stock) (b : Bool) :
    ∃ t, Grows w n s t 1 ∧ t.has w n (fun _ => b) := by
  cases b
  · let gate : Gate := ⟨.or,[]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,h⟩ := emit w n len s gate ok
    exact ⟨_,ext,by simpa [gate,GateOp.eval] using h⟩
  · let gate : Gate := ⟨.and,[]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,h⟩ := emit w n len s gate ok
    exact ⟨_,ext,by simpa [gate,GateOp.eval] using h⟩

theorem gather {I : Type} {w : X → List Bool} {n : ℕ} {s : Stock} (L : List I) (f : I → X → Bool)
    (cost : ℕ) (make : ∀ t, (∀ h,s.has w n h → t.has w n h) → ∀ i ∈ L,
      ∃ u,Grows w n t u cost ∧ u.has w n (f i)) :
    ∃ t,Grows w n s t (L.length*cost) ∧ ∀ i ∈ L,t.has w n (f i) := by
  induction L with
  | nil => exact ⟨s,by simpa using unchanged w n s,by simp⟩
  | cons a rest ih =>
    obtain ⟨t,st,el⟩ := ih (fun t kt i hi => make t kt i (List.mem_cons_of_mem _ hi))
    obtain ⟨u,tu,ua⟩ := make t st.keep a (by simp)
    refine ⟨u,by simpa [Nat.add_mul] using compose st tu,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ua
    · exact tu.keep _ (el i hi)

def thresh (fs : List (X → Bool)) (k : ℕ) (x : X) : Bool :=
  decide (k ≤ (fs.map (fun f => f x)).count true)

theorem threshStep (fs : List (X → Bool)) (f : X → Bool) (j : ℕ) (x : X) :
    thresh (f::fs) (j+1) x = (thresh fs (j+1) x || (thresh fs j x && f x)) := by
  unfold thresh
  cases e : f x <;> simp [e,List.count_cons] <;> omega

theorem thresholds (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    (s : Stock) (fs : List (X → Bool)) (K : ℕ)
    (off : s.has w n (fun _ => false)) (on_ : s.has w n (fun _ => true))
    (seen : ∀ f ∈ fs,s.has w n f) :
    ∃ t,Grows w n s t (fs.length*(K*2)) ∧ ∀ j ≤ K,t.has w n (thresh fs j) := by
  induction fs with
  | nil =>
    refine ⟨s,by simpa using unchanged w n s,?_⟩
    intro j _
    cases j
    · simpa [thresh] using on_
    · simpa [thresh] using off
  | cons f fs ih =>
    obtain ⟨t,st,bank⟩ := ih (fun q hq => seen q (List.mem_cons_of_mem _ hq))
    have generate (u : Stock) (kept : ∀ h,t.has w n h → u.has w n h) (j : ℕ)
        (hj : j ∈ List.range K) : ∃ v, Grows w n u v 2 ∧ v.has w n (thresh (f::fs) (j+1)) := by
      have jlt := List.mem_range.mp hj
      obtain ⟨r,ur,ab⟩ := binary w n len u _ _ (kept _ (bank j (by omega)))
        (kept _ (st.keep _ (seen f (by simp)))) true
      obtain ⟨v,rv,answer⟩ := binary w n len r _ _ (ur.keep _ (kept _ (bank (j+1) (by omega)))) ab false
      refine ⟨v,compose ur rv,?_⟩
      simpa only [Bool.false_eq_true,if_false,if_true,threshStep] using answer
    obtain ⟨u,tu,next⟩ := gather (List.range K) (fun j => thresh (f::fs) (j+1)) 2 generate
    refine ⟨u,by simpa [Nat.add_mul] using compose st tu,?_⟩
    intro j hj
    cases j with
    | zero => simpa [thresh] using tu.keep _ (st.keep _ on_)
    | succ j => exact next j (List.mem_range.mpr (by omega))

end PEqualNP.Outside.L_meta_119410.Net
namespace PEqualNP.Outside.L_meta_119410.Net
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X : Type}

def Can (w : X → List Bool) (n : ℕ) (f : X → Bool) (cost : ℕ) : Prop :=
  ∀ s : Stock, s.has w n (fun _ => false) → s.has w n (fun _ => true) →
    ∃ t, Grows w n s t cost ∧ t.has w n f

theorem canWeaken {w : X → List Bool} {n a b : ℕ} {f : X → Bool}
    (h : Can w n f a) (le : a ≤ b) : Can w n f b := by
  intro s no yes
  obtain ⟨t,st,good⟩ := h s no yes
  exact ⟨t,⟨st.keep, by have := st.size; omega⟩,good⟩

theorem canZero (w : X → List Bool) (n : ℕ) : Can w n (fun _ => false) 0 :=
  fun s no _ => ⟨s,unchanged w n s,no⟩

theorem canRaw (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n) (i : ℕ) (hi : i < n) :
    Can w n (fun x => (w x).getD i false) 0 := by
  intro s _ _
  refine ⟨s,unchanged w n s,i,by omega,?_⟩
  intro x
  exact foldl_getD_lt _ _ (by rw [len]; exact hi)

theorem canAnd (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    {f g : X → Bool} {a b : ℕ} (fok : Can w n f a) (gok : Can w n g b) :
    Can w n (fun x => f x && g x) ((a+b)+1) := by
  intro s sf st
  obtain ⟨t,e,ft⟩ := fok s sf st
  obtain ⟨u,e',gu⟩ := gok t (e.keep _ sf) (e.keep _ st)
  obtain ⟨v,e'',out⟩ := binary w n len u _ _ (e'.keep _ ft) gu true
  exact ⟨v,compose (compose e e') e'',by simpa using out⟩

theorem cardOfFn {r : ℕ} (f : Fin r → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i => f i = true)).card := by
  rw [List.count_eq_countP,List.countP_ofFn]
  simp

theorem canThreshold (w : X → List Bool) (n : ℕ) (len : ∀ x,(w x).length = n)
    {r : ℕ} (f : Fin r → X → Bool) (cost j : ℕ) (h : ∀ i,Can w n (f i) cost) :
    Can w n (fun x => decide (j ≤ (Finset.univ.filter (fun i => f i x = true)).card))
      (r*cost+r*(j*2)) := by
  intro s sf st
  let L : List (Fin r) := List.ofFn id
  obtain ⟨t,ext,ok⟩ := gather (s:=s) L f cost (fun u ku i _ => h i u (ku _ sf) (ku _ st))
  obtain ⟨u,ext',ans⟩ := thresholds w n len t (L.map f) j (ext.keep _ sf) (ext.keep _ st) (by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact ok i hi)
  have good := ans j (le_refl _)
  have formula : thresh (L.map f) j = fun x =>
      decide (j ≤ (Finset.univ.filter fun i => f i x = true).card) := by
    funext x
    simp [thresh,L,List.map_ofFn,Function.comp_def,cardOfFn]
  exact ⟨u,by simpa [L] using compose ext ext',formula ▸ good⟩

theorem finish {n : ℕ} (f : (Fin n → Bool) → Bool) (cost : ℕ)
    (build : Can List.ofFn n f cost) : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ cost+2 ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  let s : Stock := ⟨[],by simp⟩
  have len : ∀ x : Fin n → Bool,(List.ofFn x).length = n := by simp
  obtain ⟨t,st,no⟩ := constant List.ofFn n len s false
  obtain ⟨u,tu,yes⟩ := constant List.ofFn n len t true
  obtain ⟨v,uv,good⟩ := build u (tu.keep _ no) yes
  obtain ⟨out,_,ans⟩ := good
  refine ⟨⟨v.gates,out⟩,v.legal,?_,?_⟩
  · have hs : s.gates.length = 0 := rfl
    change v.gates.length ≤ cost+2
    have := st.size
    have := tu.size
    have := uv.size
    omega
  · exact ans
end PEqualNP.Outside.L_meta_119410.Net
