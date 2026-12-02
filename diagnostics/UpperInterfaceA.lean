import PEqualNP.Defs

import PEqualNP.Defs.TopForm

import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_lib_2549_aux.Attainment

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

set_option maxHeartbeats 2000000

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

variable (run_len : ∀ (gs : List Gate) (w : List Bool), (gs.foldl step w).length = w.length + gs.length)

def valid (n : ℕ) (gs : List Gate) : Prop := ∀ j (hj : j < gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧
  ∀ i ∈ gs[j].inputs, i < n+j

variable (valid_append : ∀ {n : ℕ} {a b : List Gate} (ha : valid n a)
    (hb : valid (n+a.length) b), valid n (a++b))

variable (valid_iso : ∀ {n : ℕ} {gs : List Gate} (ho : valid n gs) (out : ℕ), PEqualNP.TopForm.IsAO2 n ⟨gs,out⟩)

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

variable (emit_len : ∀ (t : Tree) (n : ℕ), (t.emit n).length=t.sz)

variable (root_lt : ∀ (t : Tree) (n : ℕ) (h : ∀ i ∈ t.leaves, i<n), t.root n < n+t.sz)

variable (emit_valid : ∀ (t : Tree) (n : ℕ) (h : ∀ i ∈ t.leaves, i<n), valid n (t.emit n))

def uses (gs : List Gate) (w : ℕ) := (gs.flatMap Gate.inputs).count w

variable (emit_uses : ∀ (t : Tree) (n k : ℕ), uses (t.emit n) k + ([t.root n].count k) = t.leaves.count k +
        (if n ≤ k ∧ k < n+t.sz then 1 else 0))

variable (emit_value : ∀ (t : Tree) (n : ℕ) (w : List Bool) (hn : w.length=n)
    (v : ℕ → Bool) (h : ∀ i ∈ t.leaves, i<n ∧ w.getD i false=v i), ((t.emit n).foldl step w).getD (t.root n) false = t.value v)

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

variable (tree_sz : ∀ (k q : ℕ), (tree k q).sz=(q+1)*(q+1))

def inside (k n w : ℕ) : ℕ := if k≤w ∧ w<k+n then 1 else 0

variable (tree_count : ∀ (k q w : ℕ), (tree k q).leaves.count w =
    if k≤w ∧ w<k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0)

def active (k u v w : ℕ) : Bool := decide (w=k+u ∨ w=k+v)

variable (tree_value : ∀ (k q u v : ℕ) (hu : u<q+2) (hv : v<q+2), (tree k q).value (active k u v) = decide (u≠v))

def pairGate (p i : ℕ) : Gate := ⟨.or,[i,p+i]⟩

def bank (p : ℕ) : ℕ → List Gate
  | 0 => []
  | n+1 => bank p n ++ [pairGate p n]

variable (bank_len : ∀ (p n : ℕ), (bank p n).length=n)

variable (bank_valid : ∀ (p n : ℕ) (hn : n≤p), valid (p+p) (bank p n))

variable (bank_mem : ∀ (p n i : ℕ) (hi : i<n), pairGate p i ∈ bank p n)

variable (bank_uses : ∀ (p n w : ℕ), uses (bank p n) w = inside 0 n w + inside p n w)

variable (bank_value : ∀ {p : ℕ} (u v : Fin p) (n i : ℕ) (hn : n≤p) (hi : i<n), ((bank p n).foldl step (PEqualNP.Represents.oneEach u v)).getD (p+p+i) false =
      decide (i=u.val ∨ i=v.val))

include run_len valid_append valid_iso emit_len root_lt emit_valid emit_uses emit_value tree_sz tree_count tree_value bank_len bank_valid bank_mem bank_uses bank_value in
theorem attainment (p : ℕ) (hp : 3 ≤ p) :
    let pins := fun C : Circuit => C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    let paired := fun (C : Circuit) (u v : ℕ) =>
      (pins C).count u = 1 ∧ (pins C).count v = 1 ∧
      ∃ g ∈ C.gates, g.op = GateOp.or ∧ (g.inputs = [u,v] ∨ g.inputs = [v,u])
    let forks := fun (k : ℕ) (C : Circuit) =>
      ((Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (k+j))).card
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
  have bounds (i : ℕ) (hi : i ∈ t.leaves) : k≤i ∧ i<n := by
    have hc := List.count_pos_iff.mpr hi
    change 0 < (tree k q).leaves.count i at hc
    rw [tree_count] at hc
    dsimp [n]
    split_ifs at hc <;> omega
  have counts (w : ℕ) : pins.count w =
      inside 0 p w + inside p p w +
      (if k≤w ∧ w<k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0) +
      (if n≤w ∧ w<n+t.sz then 1 else 0) := by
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
    rw [cs]; dsimp [n] at h; omega
  · rw [cs,ts,hpq]; nlinarith
  · intro u v
    let inp := PEqualNP.Represents.oneEach u v
    let w := (bank p p).foldl step inp
    have hl : w.length=n := by simp [w,run_len,inp,PEqualNP.Represents.oneEach,n,k,bank_len]
    have eval := emit_value t n w hl (active k u.val v.val) (by
      intro i hi
      obtain ⟨lo,up⟩ := bounds i hi
      have hi' : i-k<p := by dsimp [n] at up; omega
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
