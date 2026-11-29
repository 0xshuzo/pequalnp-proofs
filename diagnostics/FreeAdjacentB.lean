import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822_aux.PhysicalMate
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def readGate (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
def stage (w : List Bool) (g : Gate) := w ++ [readGate g w]
def run (gs : List Gate) (w : List Bool) := gs.foldl stage w
def below (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true
theorem extend {a b : List Bool} {v w : Bool} (h : below a b) (hv : v=true → w=true) :
    below (a++[v]) (b++[w]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases lt : i<a.length
  · have lt' : i<b.length := h.1 ▸ lt
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
      List.getElem?_append_left lt'] using h.2 i
  · by_cases eq : i=a.length
    · subst i
      have last (l : List Bool) (x : Bool) : (l++[x]).getD l.length false=x := by
        simp [List.getD_eq_getElem?_getD]
      rw [last,h.1,last]
      exact hv
    · have lo : (a++[v]).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none lo]
theorem gate_mono {a b : List Bool} {g : Gate} (h : below a b) (hg : good g) :
    readGate g a=true → readGate g b=true := by
  have op : g.op=GateOp.and ∨ g.op=GateOp.or := by simpa using hg.1
  rcases op with ha | ho
  · simp only [readGate,ha,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
    intro ht i hi
    exact h.2 i (ht i hi)
  · simp only [readGate,ho,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,hh⟩
    exact ⟨i,hi,h.2 i hh⟩
theorem run_mono {a b : List Bool} (gs : List Gate) (ok : ∀ g ∈ gs, good g)
    (h : below a b) : below (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun t ht => ok _ (by simp [ht])) (extend h (gate_mono h (ok _ (by simp))))


def finish (post : List Gate) (out : Nat) (w : List Bool) (bit : Bool) :=
  (run post (w ++ [bit])).getD out false

theorem finish_order (post : List Gate) (goodPost : ∀ g ∈ post, good g)
    (out : Nat) (w : List Bool) :
    finish post out w false = true → finish post out w true = true := by
  have same : below w w := ⟨rfl, fun _ h => h⟩
  have ord : below (w ++ [false]) (w ++ [true]) := extend same (by simp)
  exact (run_mono post goodPost ord).2 out

theorem retap {α : Type} (post : List Gate) (mono : ∀ g ∈ post, good g)
    (out : Nat) (bank : α → List Bool) (h f r : α → Bool)
    (old : ∀ x, finish post out (bank x) (!(h x)) = f x)
    (keepOn : ∀ x, f x=true → h x=false → r x=true)
    (keepOff : ∀ x, f x=false → h x=true → r x=false) :
    ∀ x, finish post out (bank x) (r x) = f x := by
  intro x
  let lo := finish post out (bank x) false
  let hi := finish post out (bank x) true
  have law : ∀ H F R A B : Bool, (A=true → B=true) →
      (if H then A else B)=F → (F=true → H=false → R=true) →
      (F=false → H=true → R=false) → (if R then B else A)=F := by
    intro H F R A B
    cases H <;> cases F <;> cases R <;> cases A <;> cases B <;> decide
  have comp : (if h x then lo else hi)=f x := by
    cases hh : h x <;> simpa [hh,lo,hi] using old x
  have result := law (h x) (f x) (r x) lo hi (finish_order post mono out (bank x))
    comp (keepOn x) (keepOff x)
  cases hr : r x <;> simpa [hr,lo,hi] using result



abbrev Inp := Fin 10 → Bool
abbrev Row := Fin 1024
def inp (r : Row) : Inp := fun j => r.val.testBit j.val
def rowOf (x : Inp) : Row :=
  (BitVec.ofBoolListLE (List.ofFn x)).toFin.cast (by simp [List.length_ofFn])
theorem inp_row (x : Inp) : inp (rowOf x) = x := by
  funext j
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD j.val = x j
  simp only [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [j.isLt]

def target (x : Inp) : Bool := (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)
def edges : List Row := [6, 24, 17, 33, 66, 132, 264, 528, 160, 640, 576, 320, 288]
def stable : List Row := [50, 77, 108, 116, 139, 201, 208, 276, 387, 402, 523, 525, 554, 556, 771, 773]
def leq (x y : Inp) : Prop := ∀ j, x j = true → y j = true
def monotone (h : Inp → Bool) : Prop := ∀ x y, leq x y → h x = true → h y = true
def subMask (a b : Row) : Bool := a.val &&& b.val == a.val
theorem subMask_le {a b : Row} (ok : subMask a b = true) : leq (inp a) (inp b) := by
  have eq : a.val &&& b.val = a.val := by simpa [subMask] using ok
  intro j h
  change a.val.testBit j.val = true at h
  change b.val.testBit j.val = true
  have e := congrArg (fun n : Nat => n.testBit j.val) eq
  simp only [Nat.testBit_and] at e
  simpa [h] using e

def testRow (x : Row) : Bool :=
  if target (inp x) then edges.any (fun e => subMask e x)
  else stable.any (fun i => subMask x i)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem allRows : ∀ x, testRow x = true := by decide +kernel


theorem below_trans {a b c : List Bool} (ab : below a b) (bc : below b c) : below a c :=
  ⟨ab.1.trans bc.1,fun i h => bc.2 i (ab.2 i h)⟩

theorem jointRescue (post : List Gate) (ok : ∀ g ∈ post, good g) (out : Nat)
    (old fresh : Inp → List Bool)
    (rises : ∀ x y, leq x y → below (fresh x) (fresh y))
    (before : ∀ x, (run post (old x)).getD out false = target x)
    (onE : ∀ e ∈ edges, below (old (inp e)) (fresh (inp e)))
    (offI : ∀ i ∈ stable, below (fresh (inp i)) (old (inp i))) :
    ∀ x, (run post (fresh x)).getD out false = target x := by
  intro x
  have q := allRows (rowOf x)
  cases result : target x with
  | true =>
    simp only [testRow,inp_row,result,if_true,List.any_eq_true] at q
    obtain ⟨e,he,hle⟩ := q
    have eTarget : ∀ a ∈ edges, target (inp a)=true := by decide +kernel
    have asc : leq (inp e) x := by simpa only [inp_row] using subMask_le hle
    exact (run_mono post ok (below_trans (onE e he) (rises _ _ asc))).2 out
      ((before _).trans (eTarget _ he))
  | false =>
    simp only [testRow,inp_row,result,Bool.false_eq_true,if_false,List.any_eq_true] at q
    obtain ⟨i,hi,hle⟩ := q
    have iTarget : ∀ a ∈ stable, target (inp a)=false := by decide +kernel
    have asc : leq x (inp i) := by simpa only [inp_row] using subMask_le hle
    cases z : (run post (fresh x)).getD out false with
    | false => rfl
    | true =>
      have bad := (run_mono post ok (below_trans (rises _ _ asc) (offI i hi))).2 out z
      rw [before,iTarget i hi] at bad
      cases bad

namespace Copy
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m


def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩


def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩


def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]


def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

end Copy

theorem belowFn {n : Nat} {a b : Fin n → Bool} (h : ∀ j,a j=true → b j=true) :
    below (List.ofFn a) (List.ofFn b) := by
  refine ⟨by simp,?_⟩
  intro i p
  by_cases lt : i<n
  · rw [List.getD_eq_getElem _ _ (by simpa using lt)] at p ⊢
    simpa only [List.getElem_ofFn] using h ⟨i,lt⟩ (by simpa only [List.getElem_ofFn] using p)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt lt)] at p
    cases p

def safe (p i : Fin 10) : Prop :=
  ∀ a∈stable, inp a i=true → inp a p=false

def port {n : Nat} (p : Fin 10) (i : Fin n → Fin 10) (neg : Fin n → Bool)
    (x : Inp) (j : Fin n) := if neg j then x (i j) && !(x p) else x (i j)

theorem freeAdjacent {n : Nat} (p : Fin 10) (i : Fin n → Fin 10) (neg : Fin n → Bool)
    (safeMasks : ∀ j, neg j=true → safe p (i j))
    (D : Circuit) (legal : Monotone2 D)
    (correct : ∀ x, D.eval (List.ofFn (port p i neg x))=target x) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = D.size ∧
      ∀ x, C.eval (List.ofFn x)=target x := by
  have goodReads : ∀g∈D.gates,good g := legal
  have aligned := jointRescue D.gates goodReads D.output
    (fun x=>List.ofFn (port p i neg x)) (fun x=>List.ofFn (x ∘ i))
    (fun _ _ cmp=>belowFn (fun j=>cmp (i j))) correct
    (by
      intro e _
      apply belowFn
      intro j v
      cases b : neg j
      · simpa [port,b] using v
      · exact (Bool.and_eq_true_iff.mp (by simpa [port,b] using v)).1)
    (by
      intro a ha
      apply belowFn
      intro j v
      change inp a (i j)=true at v
      cases b : neg j
      · simpa [port,b] using v
      · simp [port,b,v,safeMasks j b a ha v])
  refine ⟨Copy.relabel n 10 i D,?_,?_,?_⟩
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    obtain ⟨op,ar⟩ := legal z hz
    exact ⟨op,by simpa [Copy.relGate] using ar⟩
  · simp [Copy.relabel,Circuit.size]
  · intro x
    have eq := (Copy.rel_fold n 10 i D.gates _ _ (Copy.rel_init n 10 i x)).2.2 D.output
    exact eq.trans (aligned x)

def edgePair (p i : Fin 10) := p≠i ∧ edges.any (fun r=>inp r p && inp r i)=true
instance (p i : Fin 10) : Decidable (edgePair p i) := by unfold edgePair;infer_instance
theorem actual : ∀ p i : Fin 10,edgePair p i → ∀ a∈stable, inp a i=true → inp a p=false := by decide +kernel

end PEqualNP.Outside.L_meta_9822_aux.PhysicalMate
