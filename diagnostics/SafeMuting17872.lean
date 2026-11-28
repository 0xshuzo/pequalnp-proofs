import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17872.Erase
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def value (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def appendGate (w : List Bool) (g : Gate) := w ++ [value w g]
def exec (gs : List Gate) (w : List Bool) := gs.foldl appendGate w
def rewire (s : Nat) (refs : List Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map fun i=>refs.getD i s⟩
def reads (refs : List Nat) (w : List Bool) := refs.map (fun i=>w.getD i false)
def allowed (s n : Nat) (refs : List Nat) := ∀i∈refs,i<n ∨ i=s

def compile (s : Nat) (kill : Nat→Bool) : Nat → List Gate → List Nat → List Gate × List Nat
  | _, [],refs => ([],refs)
  | n,g::gs,refs =>
    if kill refs.length then compile s kill n gs (refs ++ [s]) else
    let tail := compile s kill (n+1) gs (refs ++ [n])
    (rewire s refs g :: tail.1,tail.2)

def muted (kill : Nat→Bool) : List Gate → List Bool → List Bool
  | [],w => w
  | g::gs,w => muted kill gs (w ++ [if kill w.length then false else value w g])

def deletions (kill : Nat→Bool) : Nat → List Gate → Nat
  | _,[]=>0
  | i,_::gs => (kill i).toNat + deletions kill (i+1) gs

theorem cost (s) (kill) (n : Nat) (gs : List Gate) (refs : List Nat) :
    (compile s kill n gs refs).1.length + deletions kill refs.length gs = gs.length := by
  induction gs generalizing n refs with
  | nil => simp [compile,deletions]
  | cons g gs ih =>
    cases h : kill refs.length
    · have z := ih (n+1) (refs++[n])
      simp only [List.length_append,List.length_singleton] at z
      simp [compile,deletions,h]
      omega
    · have z := ih n (refs++[s])
      simp only [List.length_append,List.length_singleton] at z
      simp [compile,deletions,h]
      omega

theorem read_raw (refs : List Nat) (w : List Bool) (i s : Nat) (ok : w.length≤s) :
    (reads refs w).getD i false = w.getD (refs.getD i s) false := by
  simp only [reads,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : refs[i]? with
  | some j => rfl
  | none =>
    simp only [Option.map_none,Option.getD_none]
    have e : w.getD s false=false := List.getD_eq_default _ _ ok
    simpa only [List.getD_eq_getElem?_getD] using e.symm

theorem sameGate (s) (refs) (w) (g : Gate) (h : w.length≤s) :
    value (reads refs w) g = value w (rewire s refs g) := by
  simp only [value,rewire,List.map_map,Function.comp_def]
  exact congrArg g.op.eval (List.map_congr_left fun i _ => read_raw refs w i s h)

theorem len (gs : List Gate) (w : List Bool) : (exec gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [exec]
  | cons g gs ih => change (exec gs (appendGate w g)).length = _; rw [ih]; simp [appendGate,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem wirewise (kill : Nat→Bool) (s : Nat) (gs : List Gate) (w : List Bool)
    (refs : List Nat) (range : allowed s w.length refs) (slack : w.length+gs.length≤s) :
    let compiled := compile s kill w.length gs refs
    muted kill gs (reads refs w) = reads compiled.2 (exec compiled.1 w) := by
  induction gs generalizing w refs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.length_cons] at slack
    have lread : (reads refs w).length = refs.length := by simp [reads]
    let g' := rewire s refs g
    have eq : (appendGate w g').length = w.length+1 := by simp [appendGate]
    have step := sameGate s refs w g (by omega)
    cases killed : kill refs.length
    · have good : allowed s (appendGate w g').length (refs++[w.length]) := by
        intro i h
        rcases List.mem_append.mp h with l | r
        · rcases range i l with lt | same
          · exact Or.inl (by omega)
          · exact Or.inr same
        · have : i=w.length := List.mem_singleton.mp r
          exact Or.inl (by omega)
      have keep : reads refs (appendGate w g') = reads refs w := by
        apply List.map_congr_left
        intro i hi
        rcases range i hi with h | r
        · exact List.getD_append _ _ _ _ h
        · subst i
          rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
      have newVal : (appendGate w g').getD w.length false = value w g' := by
        change (w++[_]).getD w.length false = _
        rw [List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
        rfl
      have next : reads (refs ++ [w.length]) (appendGate w g') = reads refs w ++ [value (reads refs w) g] := by
        change (refs++[w.length]).map _ = _
        rw [List.map_append]
        change reads refs (appendGate w g') ++ [(appendGate w g').getD w.length false] = _
        rw [keep,newVal,step]
      have room : (appendGate w g').length + gs.length ≤ s := by omega
      have tail := ih (appendGate w g') (refs++[w.length]) good room
      rw [next] at tail
      simp only [compile,killed,Bool.false_eq_true,if_false,muted,lread] 
      change muted kill gs (reads refs w ++ [value (reads refs w) g]) =
        reads (compile s kill (w.length+1) gs (refs++[w.length])).2
          (exec (compile s kill (w.length+1) gs (refs++[w.length])).1 (appendGate w g'))
      simpa only [eq] using tail
    · have good : allowed s w.length (refs++[s]) := by
        intro i h
        rcases List.mem_append.mp h with l | r
        · exact range i l
        · exact Or.inr (List.mem_singleton.mp r)
      have next : reads (refs++[s]) w = reads refs w ++ [false] := by
        change (refs++[s]).map _ = _
        rw [List.map_append]
        change reads refs w ++ [w.getD s false] = _
        rw [List.getD_eq_default _ _ (show w.length ≤ s by omega)]
      have tail := ih w (refs++[s]) good (by omega)
      rw [next] at tail
      simpa only [compile,killed,if_true,muted,lread] using tail

theorem eval_muted (kill : Nat→Bool) (gs : List Gate) (w : List Bool)
    (ok : ∀ i, kill i=true → (exec gs w).getD i false=false) :
    muted kill gs w = exec gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have kept (ts : List Gate) (v : List Bool) (i : Nat) (hi : i<v.length) :
        (exec ts v).getD i false=v.getD i false := by
      induction ts generalizing v with
      | nil => rfl
      | cons k ts h =>
        change (exec ts (appendGate v k)).getD i false=_
        rw [h _ (by simp [appendGate]; omega)]
        exact List.getD_append _ _ _ _ hi
    have orig : (exec (g::gs) w).getD w.length false = value w g := by
      change (exec gs (appendGate w g)).getD w.length false=_
      rw [kept gs _ _ (by simp [appendGate])]
      change (w++[_]).getD w.length false=_
      rw [List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
      rfl
    have mut : (if kill w.length then false else value w g) = value w g := by
      cases e : kill w.length with
      | false => rfl
      | true => exact (orig.symm.trans (ok _ e)).symm
    simp only [muted,mut]
    exact ih (appendGate w g) ok
end PEqualNP.Outside.L_meta_17872.Erase
