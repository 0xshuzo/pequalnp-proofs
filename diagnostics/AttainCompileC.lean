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
  · have h2 : j-a.length < b.length := by simp only [List.length_append] at hj; omega
    have e : n+a.length+(j-a.length)=n+j := by omega
    simpa only [List.getElem_append_right (by omega : a.length ≤ j), e] using hb (j-a.length) h2

theorem valid_gate {n i j : ℕ} {o : GateOp} (ho : o=.and ∨ o=.or)
    (hi : i<n) (hj : j<n) : valid n [⟨o,[i,j]⟩] := by
  intro k hk
  have : k=0 := by simpa using hk
  subst k
  simpa using And.intro ho (And.intro (by rfl : [i,j].length=2) (by simp [hi,hj] : ∀ t∈[i,j], t<n))

theorem valid_iso {n : ℕ} {gs : List Gate} (ho : valid n gs) (out : ℕ) :
    PEqualNP.TopForm.IsAO2 n ⟨gs,out⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
    rw [← he]; exact (ho j hj).1
  · intro j hj i hi
    change j < gs.length at hj
    have e : (gateAt ⟨gs,out⟩ j) = gs[j] := by simp [gateAt,List.getD_eq_getElem?_getD,hj]
    rw [e] at hi
    exact (ho j hj).2.2 i hi
  · intro g hg
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
    rw [← he]; exact (ho j hj).2.1

inductive Tree where
  | leaf (w : ℕ)
  | join (useAnd : Bool) (l r : Tree)

def op (b : Bool) : GateOp := if b then .and else .or

def Tree.leaves : Tree → List ℕ
  | .leaf w => [w]
  | .join _ l r => l.leaves ++ r.leaves

def Tree.sz : Tree → ℕ
  | .leaf _ => 0
  | .join _ l r => l.sz+r.sz+1

def Tree.root : Tree → ℕ → ℕ
  | .leaf w, _ => w
  | .join _ l r, n => n+l.sz+r.sz

def Tree.emit : Tree → ℕ → List Gate
  | .leaf _, _ => []
  | .join b l r, n => l.emit n ++ r.emit (n+l.sz) ++
      [⟨op b, [l.root n,r.root (n+l.sz)]⟩]

def Tree.value : Tree → (ℕ → Bool) → Bool
  | .leaf i,v => v i
  | .join b l r,v => (op b).eval [l.value v,r.value v]

@[simp] theorem emit_len (t : Tree) (n : ℕ) : (t.emit n).length=t.sz := by
  induction t generalizing n with
  | leaf => rfl
  | join b l r il ir => simp [Tree.emit,Tree.sz,il,ir,Nat.add_assoc]

@[simp] theorem root_lt (t : Tree) (n : ℕ) (h : ∀ i ∈ t.leaves, i<n) : t.root n < n+t.sz := by
  cases t with
  | leaf i => simpa [Tree.root,Tree.sz] using h i (by simp [Tree.leaves])
  | join b l r => simp [Tree.root,Tree.sz]; omega

theorem emit_valid (t : Tree) (n : ℕ) (h : ∀ i ∈ t.leaves, i<n) : valid n (t.emit n) := by
  induction t generalizing n with
  | leaf => simp [Tree.emit,valid]
  | join b l r il ir =>
    have hl : ∀ i ∈ l.leaves,i<n := fun i hi => h i (by simp [Tree.leaves,hi])
    have hr : ∀ i ∈ r.leaves,i<n+l.sz := by
      intro i hi; have := h i (by simp [Tree.leaves,hi]); omega
    apply valid_append (valid_append (il n hl) (by simpa using ir (n+l.sz) hr))
    apply valid_gate (by cases b <;> simp [op])
    · have := root_lt l n hl; simp only [List.length_append,emit_len]; omega
    · have := root_lt r (n+l.sz) hr; simp only [List.length_append,emit_len]; omega

def uses (gs : List Gate) (w : ℕ) := (gs.flatMap Gate.inputs).count w

theorem emit_uses (t : Tree) (n k : ℕ) :
    uses (t.emit n) k + ([t.root n].count k) = t.leaves.count k +
        (if n ≤ k ∧ k < n+t.sz then 1 else 0) := by
  induction t generalizing n with
  | leaf i => simp [Tree.emit,Tree.root,Tree.leaves,Tree.sz,uses]
  | join b l r il ir =>
    have joinCount (a c : List Gate) (x y : ℕ) :
        uses (a ++ c ++ [⟨op b,[x,y]⟩]) k =
          uses a k + uses c k + ([x].count k + [y].count k) := by
      simp [uses,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have interval :
        (if n ≤ k ∧ k < n+l.sz then 1 else 0) +
        (if n+l.sz ≤ k ∧ k < n+l.sz+r.sz then 1 else 0) +
        [n+l.sz+r.sz].count k =
        (if n ≤ k ∧ k < n+(l.sz+r.sz+1) then 1 else 0) := by
      simp only [List.count_cons,List.count_nil,Nat.zero_add,beq_iff_eq]
      split_ifs <;> omega
    change uses (l.emit n ++ r.emit (n+l.sz) ++
      [⟨op b, [l.root n,r.root (n+l.sz)]⟩]) k + [n+l.sz+r.sz].count k =
      (l.leaves ++ r.leaves).count k + _
    rw [joinCount,List.count_append]
    have hl := il n
    have hr := ir (n+l.sz)
    change _ = _ + (if n ≤ k ∧ k < n+(l.sz+r.sz+1) then 1 else 0)
    omega

theorem emit_value (t : Tree) (n : ℕ) (w : List Bool) (hn : w.length=n)
    (v : ℕ → Bool) (h : ∀ i ∈ t.leaves, i<n ∧ w.getD i false=v i) :
    ((t.emit n).foldl step w).getD (t.root n) false = t.value v := by
  induction t generalizing n w with
  | leaf i => exact (h i (by simp [Tree.leaves])).2
  | join b l r il ir =>
    have hl : ∀ i ∈ l.leaves, i<n ∧ w.getD i false=v i := fun i hi => h i (by simp [Tree.leaves,hi])
    have hr : ∀ i ∈ r.leaves, i<n ∧ w.getD i false=v i := fun i hi => h i (by simp [Tree.leaves,hi])
    let u := (l.emit n).foldl step w
    let z := (r.emit (n+l.sz)).foldl step u
    have lu : u.length=n+l.sz := by simp [u,run_len,hn]
    have lz : z.length=n+l.sz+r.sz := by simp [z,run_len,lu]
    have vl : z.getD (l.root n) false=l.value v := by
      rw [show z.getD (l.root n) false=u.getD (l.root n) false from
        run_old _ _ _ (by rw [lu]; exact root_lt _ _ fun i hi => (hl i hi).1)]
      exact il n w hn hl
    have vr : z.getD (r.root (n+l.sz)) false=r.value v := by
      apply ir (n+l.sz) u lu
      intro i hi
      have hh := hr i hi
      refine ⟨by omega,?_⟩
      exact (run_old _ w i (by omega)).trans hh.2
    simp only [Tree.emit,List.foldl_append,List.foldl_cons,List.foldl_nil,Tree.root,Tree.value]
    change (step z ⟨op b,[l.root n,r.root (n+l.sz)]⟩).getD (n+l.sz+r.sz) false=_
    rw [← lz]
    simp only [List.getD_eq_getElem?_getD] at vl vr
    simp [step,vl,vr]

end PEqualNP.Outside.L_lib_2549_aux.Attainment
