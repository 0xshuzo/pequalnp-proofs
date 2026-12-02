import PEqualNP.Defs
namespace Interp48504
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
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
    intro all v ⟨k,hk,rfl⟩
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
  simp [Circuit.eval,W,signal,atGate,List.foldl_append]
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
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using mono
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
def target (x : Fin 6→Bool) := Nat.testBit (4276677320 * 2^32 + 3941124224) (∑ i : Fin 6, if x i then 2^(i:Nat) else 0)
def placements : List (Gate×Gate) := [(⟨.and,[0,1]⟩,⟨.or,[2,3]⟩),(⟨.or,[0,1]⟩,⟨.and,[2,4]⟩),(⟨.or,[0,2]⟩,⟨.and,[1,3]⟩),(⟨.and,[0,3]⟩,⟨.or,[1,4]⟩),(⟨.or,[0,3]⟩,⟨.and,[1,2]⟩),(⟨.and,[0,4]⟩,⟨.or,[1,3]⟩),(⟨.or,[0,4]⟩,⟨.and,[1,2]⟩),(⟨.or,[0,5]⟩,⟨.and,[1,2]⟩),(⟨.and,[1,2]⟩,⟨.or,[0,3]⟩),(⟨.and,[1,3]⟩,⟨.or,[0,2]⟩),(⟨.or,[1,3]⟩,⟨.and,[0,4]⟩),(⟨.and,[1,4]⟩,⟨.or,[0,2]⟩),(⟨.or,[1,4]⟩,⟨.and,[0,3]⟩),(⟨.and,[1,5]⟩,⟨.or,[0,2]⟩),(⟨.or,[2,3]⟩,⟨.and,[0,1]⟩),(⟨.and,[2,4]⟩,⟨.or,[0,1]⟩)]
private theorem exactChecks : ∀ e∈placements, Condition target [e.1] ⟨.not,[6]⟩ e.2 ∧ Mono e.1 ∧ Mono e.2 := by decide +kernel
theorem rawPlacement (e : Gate×Gate) (member : e∈placements) (post : List Gate) (out : Nat)
    (after : ∀ g∈post,Mono g)
    (src : ∀ x : Fin 6→Bool,(Circuit.mk ([e.1]++⟨.not,[6]⟩::post) out).eval (List.ofFn x)=target x) :
    ∃ D : Circuit,Monotone2 D ∧ D.size=(Circuit.mk ([e.1]++⟨.not,[6]⟩::post) out).size ∧
       ∀ x : Fin 6→Bool,D.eval (List.ofFn x)=target x := by
  obtain ⟨c,m,h⟩:=exactChecks e member
  exact ⟨_,replace target [e.1] post ⟨.not,[6]⟩ e.2 out src (by intro g hg; simpa using (List.mem_singleton.mp hg ▸ m)) after h c⟩
end Interp48504
