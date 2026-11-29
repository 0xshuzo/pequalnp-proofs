import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_8181.Grouped

def addWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def agree (vtx : ℕ) (v w : List Bool) : Prop :=
  v.length = w.length ∧ ∀ i, i ≠ vtx → v.getD i false = w.getD i false

lemma agreeAppend {vtx : ℕ} {v w : List Bool} (h : agree vtx v w) (b : Bool) : agree vtx (v ++ [b]) (w ++ [b]) := by
  rcases h with ⟨hlen, eq⟩
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  by_cases h : i < v.length
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]
    exact eq i hi
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (hlen ▸ Nat.le_of_not_gt h), hlen]

lemma agreeFold {vtx : ℕ} (gs : List Gate) (free : ∀ g ∈ gs, vtx ∉ g.inputs)
    {v w : List Bool} (h : agree vtx v w) : agree vtx (gs.foldl addWire v) (gs.foldl addWire w) := by
  induction gs generalizing v w with
  | nil => exact h
  | cons g gs ih =>
    have he : g.inputs.map (fun i => v.getD i false) = g.inputs.map (fun i => w.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact h.2 i (fun e => free g (by simp) (e ▸ hi))
    change agree vtx (gs.foldl addWire (addWire v g)) (gs.foldl addWire (addWire w g))
    apply ih (fun a ha => free a (List.mem_cons_of_mem _ ha))
    unfold addWire
    rw [he]
    exact agreeAppend h _


abbrev S4 {n : Nat} (G : SimpleGraph (Fin n)) := ∀ i j a b,
  i ≠ j → a ≠ b → G.Adj i a → G.Adj i b → G.Adj j a → G.Adj j b → False

def hasEdge {n : Nat} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : Prop :=
  ∃ i j, G.Adj i j ∧ x i = true ∧ x j = true

theorem toggleSet {n : Nat} (G : SimpleGraph (Fin n)) (square : S4 G)
    (i j : Fin n) (ij : i ≠ j) (d : Bool)
    (branch : ∃ a b, a ≠ b ∧ G.Adj i a ∧ G.Adj i b) :
    ∃ (S : Finset (Fin n)), i ∉ S ∧ (decide (j∈S) = d) ∧
      (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ ∃ a ∈ S, G.Adj i a := by
  classical
  obtain ⟨a,b,ab,ia,ib⟩ := branch
  have ai : i ≠ a := ia.ne
  have bi : i ≠ b := ib.ne
  cases d with
  | false =>
    obtain ⟨k,ik,kj⟩ : ∃ k, G.Adj i k ∧ k ≠ j := by
      by_cases e : a=j
      · exact ⟨b,ib,fun h => ab (e.trans h.symm)⟩
      · exact ⟨a,ia,e⟩
    refine ⟨{k},by simpa using ik.ne,by simp [Ne.symm kj],?_,k,by simp,ik⟩
    intro x hx y hy
    have ex : x=k := by simpa using hx
    have ey : y=k := by simpa using hy
    subst x
    subst y
    simp
  | true =>
    by_cases adj : G.Adj i j
    · refine ⟨{j},by simpa using ij,by simp,?_,j,by simp,adj⟩
      intro x hx y hy
      have ex : x=j := by simpa using hx
      have ey : y=j := by simpa using hy
      subst x
      subst y
      simp
    · obtain ⟨k,ik,jk⟩ : ∃ k, G.Adj i k ∧ ¬G.Adj j k := by
        by_cases ha : G.Adj j a
        · exact ⟨b,ib,fun hb => square i j a b ij ab ia ib ha hb⟩
        · exact ⟨a,ia,ha⟩
      refine ⟨{j,k},by simp [ij,ik.ne],by simp,?_,k,by simp,ik⟩
      intro x hx y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · simp
      · exact jk
      · exact fun h => jk h.symm
      · simp

def raw {n : Nat} (i j : Fin n) (d rev : Bool) : Gate :=
  ⟨if d then .or else .and,if rev then [j.val,i.val] else [i.val,j.val]⟩

theorem satGate (i j : Bool) (d rev : Bool) (h : j=d) :
    (if d then GateOp.or else .and).eval (if rev then [j,i] else [i,j]) = d := by
  subst j
  cases d <;> cases i <;> cases rev <;> decide

theorem firstReader {n : Nat} (G : SimpleGraph (Fin n))
    (square : S4 G) (i j : Fin n) (ij : i ≠ j) (d rev : Bool)
    (branch : ∃ a b, a≠b ∧ G.Adj i a ∧ G.Adj i b)
    (gs : List Gate) (o : Nat) (hout : o ≠ i.val)
    (eval : ∀ x, (Circuit.mk (raw i j d rev :: gs) o).eval (List.ofFn x) = true ↔ hasEdge G x) :
    ∃ g ∈ gs, i.val ∈ g.inputs := by
  classical
  by_contra! never
  obtain ⟨S,hi,hj,stable,k,hk,hik⟩ := toggleSet G square i j ij d branch
  let x (b : Bool) (v : Fin n) := if v=i then b else decide (v∈S)
  have sr (b : Bool) (v : Fin n) : (List.ofFn (x b)).getD v.val false = x b v := by
    rw [List.getD_eq_getElem _ _ (by simpa using v.isLt)]
    simp
  have fj (b : Bool) : x b j=d := by simpa [x,Ne.symm ij] using hj
  have wire (b : Bool) : (raw i j d rev).op.eval ((raw i j d rev).inputs.map
      (fun k => (List.ofFn (x b)).getD k false)) = d := by
    cases rev
    · simpa [raw,sr] using satGate (x b i) (x b j) d false (fj b)
    · simpa [raw,sr] using satGate (x b i) (x b j) d true (fj b)
  have inputs : agree i.val (List.ofFn (x false)) (List.ofFn (x true)) := by
    refine ⟨by simp,fun k neq => ?_⟩
    by_cases h : k<n
    · let v : Fin n := ⟨k,h⟩
      change (List.ofFn (x false)).getD v.val false = (List.ofFn (x true)).getD v.val false
      rw [sr,sr]
      have ne : v ≠ i := fun eq => neq (congrArg Fin.val eq)
      simp [x,ne]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,h,Nat.le_of_not_gt h]
  have ht : agree i.val (addWire (List.ofFn (x false)) (raw i j d rev))
      (addWire (List.ofFn (x true)) (raw i j d rev)) := by
    unfold addWire
    rw [wire,wire]
    exact agreeAppend inputs _
  have hh := (agreeFold gs never ht).2 o hout
  change (Circuit.mk (raw i j d rev :: gs) o).eval (List.ofFn (x false)) =
    (Circuit.mk (raw i j d rev :: gs) o).eval (List.ofFn (x true)) at hh
  have hits : hasEdge G (x true) := ⟨i,k,hik,by simp [x],by simp [x,hik.ne.symm,hk]⟩
  obtain ⟨a,b,adj,ha,hb⟩ := (eval _).mp (hh.trans ((eval _).mpr hits))
  have mem (v : Fin n) (h : x false v = true) : v∈S := by
    by_cases e : v=i <;> simp_all [x]
  exact stable a (mem _ ha) b (mem _ hb) adj

end PEqualNP.Outside.L_meta_8181.Grouped
