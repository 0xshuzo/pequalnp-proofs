import PEqualNP.Defs
import PEqualNP.Defs.TopForm
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_lib_2549_aux.Attainment
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

set_option maxHeartbeats 2000000

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem run_len (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp [step]; omega

theorem run_old (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by simp [step]; omega)]
    simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

def valid (n : ℕ) (gs : List Gate) : Prop := ∀ j (hj : j < gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧
  ∀ i ∈ gs[j].inputs, i < n+j

theorem valid_append {n : ℕ} {a b : List Gate} (ha : valid n a)
    (hb : valid (n+a.length) b) : valid n (a++b) := by
  intro j hj
  by_cases h : j < a.length
  · simpa only [List.getElem_append_left h] using ha j h
  · have h2 : j-a.length < b.length := by simpa only [List.length_append] at hj; omega
    have e : n+a.length+(j-a.length)=n+j := by omega
    simpa only [List.getElem_append_right (by omega : a.length ≤ j), e] using hb (j-a.length) h2

theorem valid_gate {n i j : ℕ} {o : GateOp} (ho : o=.and ∨ o=.or)
    (hi : i<n) (hj : j<n) : valid n [⟨o,[i,j]⟩] := by
  intro k hk
  have : k=0 := by simpa using hk
  subst k
  simpa using And.intro ho (And.intro (by rfl : [i,j].length=2) (by simp [hi,hj] : ∀ t∈[i,j], t<n))

def uses (gs : List Gate) (w : ℕ) := (gs.flatMap Gate.inputs).count w


def inside (k n w : ℕ) : ℕ := if k≤w ∧ w<k+n then 1 else 0

def pairGate (p i : ℕ) : Gate := ⟨.or,[i,p+i]⟩

def bank (p : ℕ) : ℕ → List Gate
  | 0 => []
  | n+1 => bank p n ++ [pairGate p n]

@[simp] theorem bank_len (p n : ℕ) : (bank p n).length=n := by
  induction n <;> simp [bank,*]

theorem bank_valid (p n : ℕ) (hn : n≤p) : valid (p+p) (bank p n) := by
  induction n with
  | zero => simp [bank,valid]
  | succ n ih =>
    rw [bank]; apply valid_append (ih (by omega))
    apply valid_gate (Or.inr rfl) <;> simp only [bank_len] <;> omega

theorem bank_mem (p n i : ℕ) (hi : i<n) : pairGate p i ∈ bank p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i; simp [bank]
    · exact List.mem_append_left _ (ih (by omega))

theorem bank_uses (p n w : ℕ) : uses (bank p n) w = inside 0 n w + inside p n w := by
  induction n with
  | zero => simp [bank,uses,inside]
  | succ n ih =>
    change ((bank p n ++ [pairGate p n]).flatMap Gate.inputs).count w = _
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.count_append,pairGate,List.count_cons,List.count_nil,beq_iff_eq]
    unfold uses at ih; rw [ih]; unfold inside; split_ifs at * <;> omega

theorem input_left {p : ℕ} (u v : Fin p) (i : ℕ) (hi : i<p) :
    (PEqualNP.Represents.oneEach u v).getD i false = decide (i=u.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_append _ _ _ _ (by simpa using hi),List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [Fin.ext_iff]

theorem input_right {p : ℕ} (u v : Fin p) (i : ℕ) (hi : i<p) :
    (PEqualNP.Represents.oneEach u v).getD (p+i) false = decide (i=v.val) := by
  simp [PEqualNP.Represents.oneEach,List.getD_eq_getElem?_getD,List.getElem?_append_right,
    List.getElem?_ofFn,hi,Fin.ext_iff]

theorem bank_value {p : ℕ} (u v : Fin p) (n i : ℕ) (hn : n≤p) (hi : i<n) :
    ((bank p n).foldl step (PEqualNP.Represents.oneEach u v)).getD (p+p+i) false =
      decide (i=u.val ∨ i=v.val) := by
  let inp := PEqualNP.Represents.oneEach u v
  have ln : inp.length=p+p := by simp [inp,PEqualNP.Represents.oneEach]
  induction n with
  | zero => omega
  | succ n ih =>
    let pre := (bank p n).foldl step inp
    have lp : pre.length = p+p+n := by simp [pre,run_len,ln]
    change ((bank p n ++ [pairGate p n]).foldl step inp).getD (p+p+i) false = _
    rw [List.foldl_append]
    by_cases ni : i=n
    · subst i
      have l : pre.getD n false = decide (n=u.val) :=
        (run_old _ inp n (by omega)).trans (input_left _ _ _ (by omega))
      have r : pre.getD (p+n) false = decide (n=v.val) :=
        (run_old _ inp _ (by omega)).trans (input_right _ _ _ (by omega))
      change (step pre (pairGate p n)).getD (p+p+n) false=_
      rw [← lp]
      change (pre++[_]).getD pre.length false=_
      rw [List.getD_eq_getElem?_getD]; simp [pairGate,GateOp.eval,l,r]
    · have hlt : p+p+i<pre.length := by omega
      rw [run_old [pairGate p n] pre _ hlt]
      apply ih <;> omega

end PEqualNP.Outside.L_lib_2549_aux.Attainment
