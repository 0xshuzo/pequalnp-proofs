import PEqualNP.Defs
namespace Boundary48500
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
deriving instance DecidableEq for GateOp
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def signal (s : List Bool) (k : Nat) := s.getD k false
def atGate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (signal s))
def Rel (s t : List Bool) := ∀ i,signal s i=true → signal t i=true
def Mono (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
theorem snoc_signal (s : List Bool) (v : Bool) (i : Nat) :
    signal (s++[v]) i = if i=s.length then v else signal s i := by
  unfold signal
  rcases lt_trichotomy i s.length with h|h|h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · subst i
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]

theorem snoc {s t : List Bool} {x y : Bool} (len : s.length=t.length) (h : Rel s t)
    (v : x=true → y=true) : Rel (s++[x]) (t++[y]) := by
  intro i
  rw [snoc_signal,snoc_signal,←len]
  split <;> first | exact v | exact h i
lemma step {g : Gate} {s t : List Bool} (h : Rel s t) (mono : Mono g) :
    atGate g s=true → atGate g t=true := by
  rcases mono.1 with o|o
  · simp only [atGate,o,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all v hv
    obtain ⟨k,hk,rfl⟩ := hv
    exact h k (all _ ⟨k,hk,rfl⟩)
  · simp only [atGate,o,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨v,⟨k,hk,rfl⟩,on⟩
    exact ⟨_,⟨k,hk,rfl⟩,h k on⟩
theorem flow (gs : List Gate) (s t : List Bool) (good : ∀ g∈gs,Mono g)
    (len : s.length=t.length) (h : Rel s t) : Rel (W gs s) (W gs t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    change Rel (W gs (s++[atGate g s])) (W gs (t++[atGate g t]))
    exact ih _ _ (fun g hg => good g (by simp [hg])) (by simp [len]) (snoc len h (step h (good g (by simp))))
lemma splitEval (pre post : List Gate) (q : Gate) (out : Nat) (x : List Bool) :
    (Circuit.mk (pre++q::post) out).eval x=signal (W post (W pre x++[atGate q (W pre x)])) out := by
  change signal (W (pre++q::post) x) out=_
  simp only [W,List.foldl_append,List.foldl_cons]
  rfl
def Condition {n : Nat} (f : (Fin n→Bool)→Bool) (pre : List Gate) (q h : Gate) :=
  ∀ x : Fin n→Bool, let w := W pre (List.ofFn x)
    (f x=true → atGate q w=true → atGate h w=true) ∧ (f x=false → atGate h w=true → atGate q w=true)
theorem replace {n : Nat} (f : (Fin n→Bool)→Bool) (pre post : List Gate) (q h : Gate) (out : Nat)
    (src : ∀ x : Fin n→Bool,(Circuit.mk (pre++q::post) out).eval (List.ofFn x)=f x)
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (inter : Condition f pre q h) :
    let D := Circuit.mk (pre++h::post) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++q::post) out).size ∧
       ∀ x : Fin n→Bool,D.eval (List.ofFn x)=f x := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have mem : g∈pre++h::post := hg
    have mono : Mono g := by
      rcases List.mem_append.mp mem with left|right
      · exact before g left
      rcases List.mem_cons.mp right with rfl|later
      · exact mh
      · exact after g later
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from mono)
  · simp [Circuit.size]
  · intro x
    rw [splitEval]
    have orig:=src x
    rw [splitEval] at orig
    let w:=W pre (List.ofFn x)
    have refl : Rel w w := fun _ h => h
    cases truth : f x with
    | true =>
      have rel := snoc (s:=w) (t:=w) rfl refl ((inter x).1 truth)
      have next := flow post _ _ after (by simp) rel
      exact next out (orig.trans truth)
    | false =>
      have rel := snoc (s:=w) (t:=w) rfl refl ((inter x).2 truth)
      have next := flow post _ _ after (by simp) rel
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual:=next out yes
      rw [orig,truth] at actual
      contradiction

def address (x : Fin 6 → Bool) := ∑ i : Fin 6, if x i then 2^(i:Nat) else 0
def target (x : Fin 6 → Bool) := Nat.testBit (4276677312 * 2^32 + 4007716992) (address x)
def minMask : Fin 12 → Nat := ![7, 11, 13, 14, 21, 22, 25, 26, 38, 41, 51, 60]
def maxMask : Fin 12 → Nat := ![6, 9, 19, 28, 35, 37, 42, 44, 49, 50, 52, 56]

abbrev Board := Fin 6 → Bool
def row (m : Nat) : Board := fun i=>Nat.testBit m i.val
def Below (x y : Board) := ∀ i, x i=true → y i=true
instance (x y : Board) : Decidable (Below x y) := by unfold Below; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rowsCover : (∀ x : Board, target x=true → ∃ j : Fin 12, Below (row (minMask j)) x) ∧
  (∀ x : Board,target x=false → ∃ j : Fin 12, Below x (row (maxMask j))) := by decide +kernel

theorem rawRel {x y : Board} (le : Below x y) : Rel (List.ofFn x) (List.ofFn y) := by
  intro i
  by_cases hi : i<6
  · interval_cases i <;> first | exact le 0 | exact le 1 | exact le 2 | exact le 3 | exact le 4 | exact le 5
  · simp [signal,List.getD_eq_getElem?_getD,List.getElem?_eq_none,hi]
def tape (pre : List Gate) (x : Board) := W pre (List.ofFn x)
theorem tapeRel {x y : Board} (le : Below x y) (pre : List Gate) (pos : ∀ g∈pre,Mono g) :
    Rel (tape pre x) (tape pre y) := flow pre _ _ pos (by simp) (rawRel le)

theorem boundaryReplace (pre post : List Gate) (h : Gate) (idx out : Nat)
    (src : ∀ x : Board,(Circuit.mk (pre++⟨.not,[idx]⟩::post) out).eval (List.ofFn x)=target x)
    (before : ∀ g∈pre,Mono g) (after : ∀ g∈post,Mono g) (mh : Mono h)
    (hp : ∀ j, let w := tape pre (row (minMask j))
               signal w idx=false → atGate h w=true)
    (hn : ∀ j, let w := tape pre (row (maxMask j))
               atGate h w=true → signal w idx=false) :
    let D:=Circuit.mk (pre++h::post) out
    Monotone2 D ∧ D.size=(Circuit.mk (pre++⟨.not,[idx]⟩::post) out).size ∧
    ∀ x : Board,D.eval (List.ofFn x)=target x := by
  apply replace target pre post ⟨.not,[idx]⟩ h out src before after mh
  intro x
  have inv (s : List Bool) : atGate ⟨.not,[idx]⟩ s = !signal s idx := by rfl
  change (target x=true → atGate ⟨.not,[idx]⟩ (tape pre x)=true → atGate h (tape pre x)=true) ∧
    (target x=false → atGate h (tape pre x)=true → atGate ⟨.not,[idx]⟩ (tape pre x)=true)
  simp only [inv,Bool.not_eq_true']
  constructor
  · intro yes off
    obtain ⟨j,le⟩ := rowsCover.1 x yes
    have order := tapeRel le pre before
    apply step order mh
    apply hp j
    cases t : signal (tape pre (row (minMask j))) idx with
    | false => rfl
    | true => have on := order idx t; simp_all
  · intro no on
    obtain ⟨j,le⟩ := rowsCover.2 x no
    have order := tapeRel le pre before
    have off := hn j (step order mh on)
    cases t : signal (tape pre x) idx with
    | false => rfl
    | true => have val := order idx t; simp_all
end Boundary48500
