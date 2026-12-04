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

inductive Instr where
  | neg (i : ℕ)
  | bin (both : Bool) (i j : ℕ)

def Instr.gate : Instr → Gate
  | .neg i => ⟨.not,[i]⟩
  | .bin b i j => ⟨if b then .and else .or,[i,j]⟩

def ph (p v : Bool) : Bool := if p then !v else v
abbrev Need := ℕ → Bool → Bool

def Instr.valid (r : Need) (l : ℕ) : Instr → Prop
  | .neg i => i<l ∧ ∀ p, r l p=true → r i (!p)=true
  | .bin _ i j => i<l ∧ j<l ∧ ∀ p, r l p=true → r i p=true ∧ r j p=true

def Valid (r : Need) (l : ℕ) : List Instr → Prop
  | [] => True
  | g::gs => g.valid r l ∧ Valid r (l+1) gs

def fee (r : Need) (l : ℕ) (g : Instr) (p : Bool) : ℕ :=
  match g with
  | .neg _ => 0
  | .bin _ _ _ => if r l p then 1 else 0

def total (r : Need) (l : ℕ) : List Instr → ℕ
  | [] => 0
  | g::gs => fee r l g false + fee r l g true + total r (l+1) gs

def sig (a : X→List Bool) (g : Instr) (x : X) :=
  g.gate.op.eval (g.gate.inputs.map fun i => (a x).getD i false)

theorem sig_neg (a : X→List Bool) (i) (p) (x : X) :
    ph p (sig a (.neg i) x) = ph (!p) ((a x).getD i false) := by
  cases p <;> simp [sig,Instr.gate,GateOp.eval,ph]

theorem sig_bin (a : X→List Bool) (both p : Bool) (i j) (x : X) :
    ph p (sig a (.bin both i j) x) =
    (if (if p then !both else both) then ph p ((a x).getD i false) && ph p ((a x).getD j false)
     else ph p ((a x).getD i false) || ph p ((a x).getD j false)) := by
  cases both <;> cases p <;> cases hi : (a x).getD i false <;> cases hj : (a x).getD j false <;>
    simp only [List.getD_eq_getElem?_getD] at hi hj <;>
    simp [sig,Instr.gate,GateOp.eval,ph,List.getD_eq_getElem?_getD,hi,hj]

def Stored (w : X→List Bool) (n : ℕ) (r : Need) (s : Stock) (a : X→List Bool) (l : ℕ) :=
  ∀ i<l, ∀ p, r i p=true → s.has w n (fun x => ph p ((a x).getD i false))

theorem one (w : X→List Bool) (n : ℕ) (len : ∀ x,(w x).length=n) (r : Need)
    (a : X→List Bool) (l : ℕ) (g : Instr) (good : g.valid r l) (p : Bool) (s : Stock)
    (stored : Stored w n r s a l) :
    ∃ t, Grows w n s t (fee r l g p) ∧ (r l p=true → t.has w n (fun x => ph p (sig a g x))) := by
  cases g with
  | neg i =>
    obtain ⟨hi,use⟩ := good
    exact ⟨s,unchanged w n s,fun h => by simpa only [sig_neg] using stored i hi (!p) (use p h)⟩
  | bin b i j =>
    by_cases h : r l p=true
    · obtain ⟨hi,hj,use⟩ := good
      obtain ⟨s',gr,hs⟩ := binary w n len s _ _ (stored i hi p (use p h).1) (stored j hj p (use p h).2) (if p then !b else b)
      exact ⟨s',by simpa [fee,h] using gr,fun _ => by simpa only [sig_bin] using hs⟩
    · exact ⟨s,by simpa [fee,h] using unchanged w n s,fun f=>False.elim (h f)⟩

theorem compile (w : X→List Bool) (n : ℕ) (len : ∀ x,(w x).length=n) (r : Need)
    (gs : List Instr) (l : ℕ) (a : X→List Bool) (al : ∀ x,(a x).length=l) (s : Stock)
    (plan : Valid r l gs) (stored : Stored w n r s a l) :
    ∃ t, Grows w n s t (total r l gs) ∧ Stored w n r t (fun x => (gs.map Instr.gate).foldl step (a x)) (l+gs.length) := by
  induction gs generalizing s l a with
  | nil => exact ⟨s,unchanged w n s,by simpa using stored⟩
  | cons g gs ih =>
    obtain ⟨here,rest⟩ := plan
    obtain ⟨t,st,ft⟩ := one w n len r a l g here false s stored
    have old : Stored w n r t a l := fun i hi p hp => st.keep _ (stored i hi p hp)
    obtain ⟨u,tu,fu⟩ := one w n len r a l g here true t old
    have addBoth : Stored w n r u (fun x=>step (a x) g.gate) (l+1) := by
      intro i hi p h
      by_cases hl : i<l
      · convert tu.keep _ (old i hl p h) using 1
        funext x
        rw [step_getD_lt _ _ (by rw [al];exact hl)]
      · have : i=l := by omega
        subst i
        have v : u.has w n (fun x=>ph p (sig a g x)) := by
          cases p
          · exact tu.keep _ (ft h)
          · exact fu h
        convert v using 1
        funext x
        rw [← al x,step_getD_last]
        rfl
    obtain ⟨v,uv,sv⟩ := ih (l+1) (fun x=>step (a x) g.gate) (fun x=>by rw [step_length,al]) u rest addBoth
    refine ⟨v,compose (compose st tu) uv,?_⟩
    simpa [List.map_cons,List.foldl_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sv

def board {n : ℕ} (p : Fin n × Fin n) := oneEach p.1 p.2
theorem transform {n s : ℕ} (A : Fin n→Fin n→Bool) (gs : List Instr) (o : ℕ)
   (rep : Represents A ⟨gs.map Instr.gate,o⟩) (r : Need) (B : Stock)
   (plan : Valid r (n+n) gs) (ho : o<n+n+gs.length) (select : r o false=true)
   (start : Stored (@board n) (n+n) r B (@board n) (n+n))
   (cost : B.gates.length+total r (n+n) gs ≤ s+(2*n-5)) : RepSizeAtMost A (s+(2*n-5)) := by
  let w := @board n
  have hw (x : Fin n × Fin n) : (w x).length=n+n := by simp [w,board,oneEach]
  obtain ⟨t,gr,ev⟩ := compile w (n+n) hw r gs (n+n) w hw B plan start
  obtain ⟨i,hi,fi⟩ := ev o ho false select
  refine ⟨⟨t.gates,i⟩,t.legal,gr.size.trans cost,?_⟩
  intro u v
  exact (fi (u,v)).trans (rep u v)
end PEqualNP.Outside.Phase19159
