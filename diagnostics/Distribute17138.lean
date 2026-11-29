import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17138.Distribute
open PEqualNP.CircuitLowerBounds

def op2 (o : GateOp) (u v : ℕ) : Gate := ⟨o,[u,v]⟩
def ev (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
def step (w : List Bool) (g : Gate) := w ++ [ev g w]
def old (k x y z : ℕ) := [op2 .or x y,op2 .or x z,op2 .and k (k+1)]
def newG (k x y z : ℕ) := [op2 .or x y,op2 .and y z,op2 .or x (k+1)]
def exceptAt (k : ℕ) (a b : List Bool) :=
  a.length=b.length ∧ ∀ i, i≠k → a.getD i false=b.getD i false
def avoid (k : ℕ) (gs : List Gate) := ∀ g∈gs, k∉g.inputs

private theorem snocLt (xs : List Bool) (a : Bool) {i : ℕ} (h : i<xs.length) :
    (xs++[a]).getD i false=xs.getD i false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
private theorem snocEq (xs : List Bool) (a : Bool) : (xs++[a]).getD xs.length false=a := by
  simp [List.getD_eq_getElem?_getD]
private theorem snocGt (xs : List Bool) (a : Bool) {i : ℕ} (h : xs.length<i) :
    (xs++[a]).getD i false=false := by
  rw [List.getD_eq_default]; simp; omega

private theorem appendBoth {a b : List Bool} {k : Nat} (h : exceptAt k a b) (v : Bool) :
    exceptAt k (a++[v]) (b++[v]) := by
  obtain ⟨len,same⟩ := h
  refine ⟨by simp [len],?_⟩
  intro i ne
  rcases lt_trichotomy i a.length with lt|eq|gt
  · rw [snocLt _ _ lt,snocLt _ _ (lt_of_lt_of_eq lt len)]
    exact same i ne
  · rw [eq,snocEq, len,snocEq]
  · rw [snocGt _ _ gt,snocGt _ _ (lt_of_eq_of_lt len.symm gt)]

private theorem appendDiff (w : List Bool) (a b : Bool) :
    exceptAt w.length (w++[a]) (w++[b]) := by
  refine ⟨by simp,?_⟩
  intro i ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [snocLt _ _ lt,snocLt _ _ lt]
  · rw [snocGt _ _ gt,snocGt _ _ gt]

theorem suffix {k : ℕ} (gs : List Gate) (no : avoid k gs) (a b : List Bool) (eq : exceptAt k a b) :
    exceptAt k (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing a b with
  | nil => exact eq
  | cons g gs ih =>
    have same : ev g a = ev g b := by
      apply congrArg g.op.eval
      apply List.map_congr_left
      intro i hi
      exact eq.2 i (fun e => no g (by simp) (e ▸ hi))
    apply ih (fun g hg => no g (by simp [hg]))
    unfold step
    rw [same]
    exact appendBoth eq _

private lemma bvOr (u v : Bool) : GateOp.or.eval [u,v]=(u || v) := by cases u <;> cases v <;> rfl
private lemma bvAnd (u v : Bool) : GateOp.and.eval [u,v]=(u && v) := by cases u <;> cases v <;> rfl
private lemma boolDist (a b c : Bool) : ((a||b)&&(a||c))=(a||(b&&c)) := by decide +kernel

theorem segment (w : List Bool) (x y z : ℕ) (hx : x<w.length) (hy : y<w.length) (hz : z<w.length) :
    exceptAt (w.length+1) ((old w.length x y z).foldl step w) ((newG w.length x y z).foldl step w) := by
  let a := w.getD x false
  let b := w.getD y false
  let c := w.getD z false
  let s := w++[a||b]
  have len : s.length=w.length+1 := by simp [s]
  have first : step w (op2 .or x y)=s := by simp [step,op2,ev,s,bvOr,a,b]
  have hxs : s.getD x false=a := snocLt _ _ hx
  have hys : s.getD y false=b := snocLt _ _ hy
  have hzs : s.getD z false=c := snocLt _ _ hz
  have hks : s.getD w.length false=(a||b) := snocEq _ _
  have s2 : step s (op2 .or x z)=s++[a||c] := by simp [step,ev,op2,hxs,hzs,bvOr]
  have t2 : step s (op2 .and y z)=s++[b&&c] := by simp [step,ev,op2,hys,hzs,bvAnd]
  have s3 : ev (op2 .and w.length (w.length+1)) (s++[a||c])=((a||b)&&(a||c)) := by
    simp only [ev,op2,List.map_cons,List.map_nil,bvAnd]
    rw [snocLt _ _ (show w.length<s.length by omega),hks,←len,snocEq]
  have t3 : ev (op2 .or x (w.length+1)) (s++[b&&c])=(a||(b&&c)) := by
    simp only [ev,op2,List.map_cons,List.map_nil,bvOr]
    rw [snocLt _ _ (show x<s.length by omega),hxs,←len,snocEq]
  simp only [old,newG,List.foldl_cons,List.foldl_nil,first,s2,t2]
  change exceptAt _ ((s++[a||c])++[_]) ((s++[b&&c])++[_])
  rw [s3,t3,boolDist,←len]
  exact appendBoth (appendDiff s _ _) _

private lemma lenAfter (gs : List Gate) (w : List Bool) : (gs.foldl step w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons,ih]; simp [step]; omega

def block (pre gs tail : List Gate) (o : ℕ) : Circuit := ⟨pre++gs++tail,o⟩

theorem move_sound (pre tail : List Gate) (n x y z o : ℕ)
    (hx : x<n+pre.length) (hy : y<n+pre.length) (hz : z<n+pre.length)
    (no : avoid (n+pre.length+1) tail) (out : o≠n+pre.length+1) (row : List Bool) (nn : row.length=n) :
    (block pre (old (n+pre.length) x y z) tail o).eval row =
    (block pre (newG (n+pre.length) x y z) tail o).eval row := by
  let w := pre.foldl step row
  have len : w.length=n+pre.length := by simp [w,lenAfter,nn]
  have h := segment w x y z (by omega) (by omega) (by omega)
  rw [len] at h
  have res := (suffix tail no _ _ h).2 o out
  change ((pre++old (n+pre.length) x y z++tail).foldl step row).getD o false =
    ((pre++newG (n+pre.length) x y z++tail).foldl step row).getD o false
  simpa only [List.foldl_append,w] using res

end PEqualNP.Outside.L_meta_17138.Distribute
