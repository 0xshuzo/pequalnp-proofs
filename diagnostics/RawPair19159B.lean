import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.Phase19159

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
    obtain ⟨o,ho,go⟩ := calcGate
    refine ⟨o,ho,?_⟩
    intro x
    rw [go]
    simp only [gate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,ei,ej]
    all_goals rfl
  · let gate : Gate := ⟨.and,[i,j]⟩
    have ok : GateOK gate := by simp [gate,GateOK]
    obtain ⟨ext,calcGate⟩ := emit w n len s gate ok
    refine ⟨_,ext,?_⟩
    obtain ⟨o,ho,go⟩ := calcGate
    refine ⟨o,ho,?_⟩
    intro x
    rw [go]
    simp only [gate,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,
      List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,ei,ej]
    all_goals rfl

variable {K : Type} [Fintype K] [DecidableEq K]
theorem unions (w : X→List Bool) (n : ℕ) (hw : ∀ x,(w x).length=n) (label : X→K)
    (s : Stock) (raw : ∀ k,s.has w n (fun x=>decide (label x=k))) (T : Finset K)
    (nonempty : T.Nonempty) :
    ∃ t, Grows w n s t (T.card-1) ∧ t.has w n (fun x=>decide (label x∈T)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at nonempty
  | @insert a T ha ih =>
    by_cases h : T.Nonempty
    · obtain ⟨t,st,all⟩ := ih h
      obtain ⟨u,tu,hu⟩ := binary w n hw t _ _ (st.keep _ (raw a)) all false
      refine ⟨u,?_,?_⟩
      · have grow := compose st tu
        have pc := Finset.card_pos.mpr h
        have eq : T.card-1+1=(insert a T).card-1 := by rw [Finset.card_insert_of_notMem ha]; omega
        exact eq ▸ grow
      · convert hu using 1
        funext x
        by_cases e : label x=a <;> by_cases q : label x∈T <;> simp [Finset.mem_insert,e,q]
    · have eq : T=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst T
      exact ⟨s,by simpa using unchanged w n s,by simpa using raw a⟩

theorem pairSupply {m} (hm : 3≤m) (w : X→List Bool) (n : ℕ) (hw : ∀ x,(w x).length=n)
    (label : X→Fin m) (s : Stock) (raw : ∀ k,s.has w n (fun x=>decide (label x=k)))
    (i j : Fin m) (hne : i≠j) :
    ∃ u, Grows w n s u (m-1) ∧ u.has w n (fun x => !decide (label x=i)) ∧ u.has w n (fun x => !decide (label x=j)) := by
  classical
  let T := (Finset.univ.erase i).erase j
  have ht : T.card=m-2 := by
    have hj : j∈(Finset.univ : Finset (Fin m)).erase i := by simp [Ne.symm hne]
    rw [show T=(Finset.univ.erase i).erase j from rfl,Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t,st,has⟩ := unions w n hw label s raw T hn
  obtain ⟨v,tv,hv⟩ := binary w n hw t _ _ has (st.keep _ (raw j)) false
  obtain ⟨u,vu,hu⟩ := binary w n hw v _ _ (tv.keep _ has) (tv.keep _ (st.keep _ (raw i))) false
  have e : T.card-1+1+1=m-1 := by omega
  refine ⟨u,e ▸ compose (compose st tv) vu,?_,?_⟩
  · convert vu.keep _ hv using 1
    funext x
    by_cases hi : label x=i <;> by_cases hj : label x=j <;> simp_all [T,Finset.mem_erase]
  · convert hu using 1
    funext x
    by_cases hi : label x=i <;> by_cases hj : label x=j <;> simp_all [T,Finset.mem_erase]
end PEqualNP.Outside.Phase19159
