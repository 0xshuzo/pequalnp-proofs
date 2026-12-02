import PEqualNP.Defs
import PEqualNP.Defs.TopForm
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_lib_2549_aux.Attainment
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover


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

def row (k a : ℕ) : ℕ → Tree → Tree
  | 0,t => t
  | b+1,t => .join false (.join true (.leaf (k+a)) (.leaf (k+b))) (row k a b t)

def tri (k : ℕ) : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => row k n n (tri k n t)

def someWire (k : ℕ) : ℕ → Tree
  | 0 => .leaf k
  | n+1 => .join false (.leaf (k+(n+1))) (someWire k n)

def tree (k q : ℕ) : Tree := tri k (q+1) (.join true (.leaf (k+(q+1))) (someWire k q))

theorem row_sz (k a n : ℕ) (t : Tree) : (row k a n t).sz = t.sz+2*n := by
  induction n with
  | zero => simp [row]
  | succ n ih => simp [row,Tree.sz,ih]; omega

theorem tri_sz (k n : ℕ) (t : Tree) : (tri k (n+1) t).sz = t.sz+n*(n+1) := by
  induction n with
  | zero => simp [tri,row]
  | succ n ih => rw [tri,row_sz,ih]; ring

theorem some_sz (k n : ℕ) : (someWire k n).sz=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [someWire,Tree.sz,ih]

theorem tree_sz (k q : ℕ) : (tree k q).sz=(q+1)*(q+1) := by
  rw [tree,tri_sz]; simp [Tree.sz,some_sz]; ring

def inside (k n w : ℕ) : ℕ := if k≤w ∧ w<k+n then 1 else 0

theorem row_count (k a n w : ℕ) (t : Tree) : (row k a n t).leaves.count w =
    t.leaves.count w + (if w=k+a then n else 0) + inside k n w := by
  induction n with
  | zero => simp [row,inside]
  | succ n ih =>
    simp only [row, Tree.leaves, List.count_append, List.count_cons, List.count_nil] at *
    rw [ih]; unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tri_count (k n w : ℕ) (t : Tree) : (tri k (n+1) t).leaves.count w =
    t.leaves.count w + (if k≤w ∧ w<k+(n+1) then n else 0) := by
  induction n with
  | zero => simp [tri,row]
  | succ n ih =>
    rw [tri,row_count,ih]; unfold inside; split_ifs at * <;> omega

theorem some_count (k q w : ℕ) : (someWire k q).leaves.count w = inside k (q+1) w := by
  induction q with
  | zero => simp [someWire,Tree.leaves,List.count_cons,inside]; split_ifs at * <;> omega
  | succ q ih =>
    simp only [someWire,Tree.leaves,List.count_append,List.count_cons,List.count_nil,ih]
    unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tree_count (k q w : ℕ) : (tree k q).leaves.count w =
    if k≤w ∧ w<k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0 := by
  simp only [tree,tri_count,Tree.leaves,List.count_append,List.count_cons,List.count_nil,some_count]
  unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tree_below (k q i : ℕ) (hi : i∈(tree k q).leaves) : i<k+(q+2) := by
  have h := List.count_pos_iff.mpr hi
  rw [tree_count] at h; split_ifs at h <;> omega

theorem row_value (k a n : ℕ) (t : Tree) (v : ℕ → Bool) :
    (row k a n t).value v=true ↔ t.value v=true ∨
    ∃ b<n, v (k+a)=true ∧ v (k+b)=true := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp only [row,Tree.value,op, Bool.false_eq_true,if_false,if_true,GateOp.eval, List.any_cons,
      List.any_nil,List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,Bool.or_eq_true,
      Bool.and_eq_true,ih]
    constructor
    · rintro (h|h|⟨b,hb,h⟩)
      · exact Or.inr ⟨n,by omega,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,by omega,h⟩
    · rintro (h|⟨b,hb,h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases he : b=n
        · subst b; exact Or.inl h
        · exact Or.inr (Or.inr ⟨b,by omega,h⟩)

theorem tri_value (k n : ℕ) (t : Tree) (v : ℕ → Bool) :
    (tri k n t).value v=true ↔ t.value v=true ∨
    ∃ a<n, ∃ b<a, v (k+a)=true ∧ v (k+b)=true := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri,row_value,ih]
    constructor
    · rintro ((h|⟨a,ha,b,hb,h⟩)|⟨b,hb,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,by omega,b,hb,h⟩
      · exact Or.inr ⟨n,by omega,b,hb,h⟩
    · rintro (h|⟨a,ha,b,hb,h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : a=n
        · subst a; exact Or.inr ⟨b,hb,h⟩
        · exact Or.inl (Or.inr ⟨a,by omega,b,hb,h⟩)

theorem some_value (k q : ℕ) (v : ℕ → Bool) :
    (someWire k q).value v=true ↔ ∃ b<q+1, v (k+b)=true := by
  induction q with
  | zero => simp [someWire,Tree.value]
  | succ q ih =>
    simp only [someWire,Tree.value,op,Bool.false_eq_true,if_false,GateOp.eval,List.any_cons,
      List.any_nil,id_eq,Bool.or_false,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨q+1,by omega,h⟩
      · exact ⟨b,by omega,h⟩
    · rintro ⟨b,hb,h⟩; by_cases he : b=q+1
      · subst b; exact Or.inl h
      · exact Or.inr ⟨b,by omega,h⟩

def active (k u v w : ℕ) : Bool := decide (w=k+u ∨ w=k+v)

theorem tree_value (k q u v : ℕ) (hu : u<q+2) (hv : v<q+2) :
    (tree k q).value (active k u v) = decide (u≠v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tree,tri_value,Tree.value,op,if_true,GateOp.eval,List.all_cons,List.all_nil,
    id_eq,Bool.and_true,Bool.and_eq_true,some_value,active,decide_eq_true_eq,Nat.add_left_cancel_iff]
  constructor
  · rintro (⟨huv,b,hb,hw⟩|⟨a,ha,b,hb,hw,hw'⟩) <;> omega
  · intro hn
    let a := max u v
    let b := min u v
    have hb : b<a := by dsimp [a,b]; omega
    have ha : a<q+2 := by dsimp [a]; omega
    have h1 : a=u ∨ a=v := by dsimp [a]; omega
    have h2 : b=u ∨ b=v := by dsimp [b]; omega
    by_cases he : a=q+1
    · exact Or.inl ⟨he ▸ h1,b,by omega,h2⟩
    · exact Or.inr ⟨a,by omega,b,hb,h1,h2⟩

def pairGate (p i : ℕ) : Gate := ⟨.or,[i,p+i]⟩

def bank (p : ℕ) : ℕ → List Gate
  | 0 => []
  | n+1 => bank p n ++ [pairGate p n]

@[simp] theorem bank_len (p n : ℕ) : (bank p n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bank,ih]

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
      simp only [List.getD_eq_getElem?_getD] at l r
      rw [List.getD_eq_getElem?_getD]; simp [pairGate,GateOp.eval,l,r]
    · have hlt : p+p+i<pre.length := by omega
      rw [run_old [pairGate p n] pre _ hlt]
      apply ih <;> omega

theorem attainment (p : ℕ) (hp : 3 ≤ p) :
    let pins := fun C : Circuit => C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    let paired := fun (C : Circuit) (u v : ℕ) => (pins C).count u = 1 ∧ (pins C).count v = 1 ∧
      ∃ g ∈ C.gates, g.op = GateOp.or ∧ (g.inputs = [u,v] ∨ g.inputs = [v,u])
    let forks := fun (k : ℕ) (C : Circuit) => ((Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (k+j))).card
    ∃ C : Circuit, PEqualNP.TopForm.IsAO2 (p+p) C ∧ C.output < p+p+C.size ∧
      C.size ≤ p*p ∧ PEqualNP.Represents.Represents (fun i j : Fin p => decide (i ≠ j)) C ∧
      (∀ i : Fin p, paired C i.val (p+i.val)) ∧ forks (p+p) C = p-1 := by
  classical
  let q := p-2
  have hpq : p = q+2 := by dsimp [q]; omega
  let k := p+p
  let n := k+p
  let t := tree k q
  let C : Circuit := ⟨bank p p ++ t.emit n, t.root n⟩
  let pins := C.gates.flatMap Gate.inputs ++ [C.output]
  have ts : t.sz=(q+1)*(q+1) := tree_sz k q
  have cs : C.size=p+t.sz := by simp only [C,Circuit.size,List.length_append,bank_len,emit_len]
  have bounds (i : ℕ) (hi : i ∈ t.leaves) : k ≤ i ∧ i < n := by
    have hc := List.count_pos_iff.mpr hi
    change 0 < (tree k q).leaves.count i at hc
    rw [tree_count] at hc
    dsimp [n]
    split_ifs at hc <;> omega
  have counts (w : ℕ) : pins.count w =
      inside 0 p w + inside p p w +
      (if k ≤ w ∧ w < k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0) +
      (if n ≤ w ∧ w < n+t.sz then 1 else 0) := by
    have et := emit_uses t n w
    have bc := bank_uses p p w
    have tc := tree_count k q w
    change t.leaves.count w = _ at tc
    rw [tc] at et
    dsimp only [pins,C]
    simp only [List.flatMap_append,List.count_append]
    unfold uses at et bc
    omega
  refine ⟨C,?_,?_,?_,?_,?_,?_⟩
  · apply valid_iso
    apply valid_append (bank_valid p p (by omega))
    simpa only [bank_len] using emit_valid t n (fun i hi => (bounds i hi).2)
  · change t.root n < k+C.size
    have h := root_lt t n (fun i hi => (bounds i hi).2)
    rw [cs]
    simpa only [n,Nat.add_assoc] using h
  · rw [cs,ts,hpq]; nlinarith
  · intro u v
    let inp := PEqualNP.Represents.oneEach u v
    let w := (bank p p).foldl step inp
    have hl : w.length=n := by simp [w,run_len,inp,PEqualNP.Represents.oneEach,n,k,bank_len]
    have eval := emit_value t n w hl (active k u.val v.val) (by
      intro i hi
      obtain ⟨lo,up⟩ := bounds i hi
      have hi' : i-k < p := by dsimp [n] at up; omega
      have e : k+(i-k)=i := by omega
      have hv := bank_value u v p (i-k) (by omega) hi'
      change w.getD (k+(i-k)) false = _ at hv
      refine ⟨up,?_⟩
      rw [e] at hv
      rw [hv]
      unfold active
      congr 1
      apply propext
      omega)
    change ((bank p p ++ t.emit n).foldl step inp).getD (t.root n) false = _
    rw [List.foldl_append,eval]
    simpa only [ne_eq,Fin.ext_iff] using tree_value k q u.val v.val (by omega) (by omega)
  · intro i
    have hi := i.isLt
    have left : pins.count i.val=1 := by
      rw [counts]; unfold inside; dsimp [n,k]; split_ifs <;> omega
    have right : pins.count (p+i.val)=1 := by
      rw [counts]; unfold inside; dsimp [n,k]; split_ifs <;> omega
    refine ⟨left,right,pairGate p i.val,?_,rfl,Or.inl rfl⟩
    exact List.mem_append_left _ (bank_mem p p i.val hi)
  · change ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (k+j))).card=p-1
    have same : (Finset.range C.size).filter (fun j => 2 ≤ pins.count (k+j)) =
        Finset.range (p-1) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      rw [counts,cs]
      unfold inside
      dsimp [n,k]
      split_ifs <;> omega
    rw [same,Finset.card_range]

end PEqualNP.Outside.L_lib_2549_aux.Attainment
