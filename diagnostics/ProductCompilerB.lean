import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.PositiveProducts
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev T := Nat × Nat
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def get (w : List Bool) (t : T) := w.getD t.1 false && w.getD t.2 false
def legal (g : Gate) := g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def good (n : Nat) (t : T) := t.1<n ∧ t.2<n
def andG (t : T) : Gate := ⟨.and,[t.1,t.2]⟩
def orG (a b : Nat) : Gate := ⟨.or,[a,b]⟩
def tailG (n acc : Nat) : List T → List Gate
  | [] => []
  | t::ts => andG t :: orG acc n :: tailG (n+2) (n+1) ts

theorem tailLength (n acc : Nat) (ts : List T) : (tailG n acc ts).length = 2*ts.length := by
  induction ts generalizing n acc with
  | nil => rfl
  | cons t ts ih => simp [tailG,ih] <;> omega

theorem tailLegal (n acc : Nat) (ts : List T) : ∀ g∈tailG n acc ts, legal g := by
  induction ts generalizing n acc with
  | nil => simp [tailG]
  | cons t ts ih =>
    intro g h
    simp only [tailG,List.mem_cons] at h
    rcases h with rfl | rfl | h
    · simp [legal,andG]
    · simp [legal,orG]
    · exact ih _ _ _ h

theorem getOld (w : List Bool) (x : Bool) {i : Nat} (lt : i<w.length) :
    (w++[x]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
theorem getNew (w : List Bool) (x : Bool) : (w++[x]).getD w.length false=x := by
  simp [List.getD_eq_getElem?_getD]

theorem evalTail (base w : List Bool) (n acc : Nat) (ts : List T)
    (len : w.length=n) (past : ∀ i, i<base.length → w.getD i false=base.getD i false)
    (le : base.length≤n) (ha : acc<n) (fits : ∀ t∈ts,good base.length t) :
    ((tailG n acc ts).foldl step w).getD
        (if ts.isEmpty then acc else n+2*ts.length-1) false =
      (w.getD acc false || ts.any (get base)) := by
  induction ts generalizing n acc w with
  | nil => simp [tailG]
  | cons t ts ih =>
    obtain ⟨la,lb⟩ := fits t (by simp)
    let u := get base t
    let z := w.getD acc false || u
    have s1 : step w (andG t) = w++[u] := by
      simp [step,andG,GateOp.eval,u,get]
      change (w.getD t.1 false && w.getD t.2 false) = (base.getD t.1 false && base.getD t.2 false)
      rw [past t.1 la,past t.2 lb]
    have s2 : step (w++[u]) (orG acc n) = (w++[u])++[z] := by
      have ga := getOld w u (i:=acc) (by omega)
      have gn : (w++[u]).getD n false=u := len ▸ getNew w u
      simp [step,orG,GateOp.eval,z]
      change ((w++[u]).getD acc false || (w++[u]).getD n false) = (w.getD acc false || u)
      rw [ga,gn]
    let ww := (w++[u])++[z]
    have wl : ww.length=n+2 := by simp [ww,len]
    have st : ∀ i, i<base.length → ww.getD i false=base.getD i false := by
      intro i lim
      change ((w++[u])++[z]).getD i false=_
      rw [getOld _ _ (by simp <;> omega),getOld _ _ (by omega),past i lim]
    have val : ww.getD (n+1) false=z := by
      have sz : (w++[u]).length=n+1 := by simp [len]
      exact sz ▸ getNew (w++[u]) z
    have ev := ih ww (n+2) (n+1) wl st (by omega) (by omega) (fun q h => fits q (by simp [h]))
    simp only [tailG,List.foldl_cons,s1,s2,List.isEmpty_cons,Bool.false_eq_true,if_false,List.length_cons,List.any_cons]
    have loc : (if ts.isEmpty then n+1 else n+2+2*ts.length-1) = n+2*(ts.length+1)-1 := by
      cases ts <;> simp <;> omega
    rw [loc,val] at ev
    simpa [ww,z,u,Bool.or_assoc] using ev

def compile {n : Nat} (B : Circuit) (t : T) (ts : List T) : Circuit :=
  let k := n+B.gates.length
  ⟨B.gates ++ [andG t] ++ tailG (k+1) k ts, if ts.isEmpty then k else k+1+2*ts.length-1⟩
theorem sizeCompile {n : Nat} (B : Circuit) (t : T) (ts : List T) :
    (compile (n:=n) B t ts).size = B.size+1+2*ts.length := by
  simp [compile,Circuit.size,tailLength] <;> omega
theorem monoCompile {n : Nat} (B : Circuit) (mb : Monotone2 B) (t : T) (ts : List T) :
    Monotone2 (compile (n:=n) B t ts) := by
  intro g hg
  simp only [compile,List.mem_append,List.mem_singleton] at hg
  rcases hg with (h|rfl)|h
  · exact mb g h
  · simp [andG]
  · exact tailLegal _ _ ts _ h
theorem bankLength (gs : List Gate) (w : List Bool) : (gs.foldl step w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih]
    simp [step]
    omega

theorem evalCompile {n : Nat} (B : Circuit) (x : List Bool) (len : x.length=n)
    (t : T) (ts : List T) (fits : ∀ q∈ts, good (n+B.gates.length) q) :
    (compile (n:=n) B t ts).eval x =
      (get (B.wires x) t || ts.any (get (B.wires x))) := by
  let k := n+B.gates.length
  let base := B.gates.foldl step x
  let u := get base t
  have bl : base.length=k := by simp [base,k,bankLength,len]
  have first : step base (andG t)=base++[u] := by simp [step,andG,u,get,GateOp.eval]
  have past (i : Nat) (lt : i<base.length) := getOld base u lt
  have fit : ∀ q∈ts,good base.length q := by rw [bl]; exact fits
  have ev := evalTail base (base++[u]) (k+1) k ts (by simp [bl]) past (by omega) (by omega) fit
  have nv : (base++[u]).getD k false=u := bl ▸ getNew base u
  rw [nv] at ev
  change ((B.gates ++ [andG t] ++ tailG (k+1) k ts).foldl step x).getD
    (if ts.isEmpty then k else k+1+2*ts.length-1) false = (u || ts.any (get base))
  rw [List.foldl_append,List.foldl_append]
  change ((tailG (k+1) k ts).foldl step (step base (andG t))).getD _ false = _
  rw [first]
  exact ev
end PEqualNP.Outside.L_meta_9753.PositiveProducts
