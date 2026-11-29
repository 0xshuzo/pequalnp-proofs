import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17599.Window
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection PEqualNP.HeptadCover
abbrev I := Fin 13
abbrev E := I × I
def flags : List E := [(0,0),(1,1),(2,1),(1,5)]
def stack (e : E) := incidenceInput {e.1} {e.2} ++
  [decide (e.2=0 ∨ e.2=1), decide (e.1=1 ∨ e.2=0)]
def d (i : Fin 28) := if i.val<13 then 0 else 1
def goal (e : E) := decide (e.2=0 ∨ e.2=1) && decide (e.1=1 ∨ e.2=0)
def candidate (isOr : Bool) (i j : Fin 28) (e : E) :=
  let a := (stack e).getD i.val false
  let b := (stack e).getD j.val false
  if isOr then a || b else a && b
def prefix : Circuit := ⟨[⟨.or,[13,14]⟩,⟨.or,[1,13]⟩,⟨.and,[26,27]⟩],28⟩
theorem incident : ∀ e∈flags, e.1∈singerLines3 e.2 := by decide +kernel
theorem physical : ∀ e∈flags, prefix.eval (incidenceInput {e.1} {e.2}) = goal e := by decide +kernel
theorem mixedFlags : ∀ v : Bool, ∃ e∈flags, goal e ≠ v := by decide +kernel
def symbol (w : Fin 28) (e : E) : Bool :=
  if w.val<13 then decide (w.val=e.1.val) else
  if w.val<26 then decide (w.val=13+e.2.val) else
  if w.val=26 then decide (e.2=0 ∨ e.2=1) else decide (e.1=1 ∨ e.2=0)
theorem table : ∀ (e : E), e∈flags → ∀ i : Fin 28, (stack e).getD i.val false = symbol i e := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem localObstruction (o : Bool) (i j : Fin 28) (h : o=true ∨ d i+d j≤1) :
    ∃ e∈flags, candidate o i j e ≠ goal e := by
  have H : ∀ (o : Bool) (i j : Fin 28), o=true ∨ d i+d j≤1 →
      ∃ e∈flags, (if o then symbol i e || symbol j e else symbol i e && symbol j e) ≠ goal e := by decide +kernel
  obtain ⟨e,he,hn⟩ := H o i j h
  exact ⟨e,he,by simpa [candidate,table e he] using hn⟩
theorem splitCost (a b c : Bool) : ((a || b) && (c || a)) = (a || (b && c)) := by
  revert a b c
  decide +kernel
end PEqualNP.Outside.L_meta_17599.Window
