import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.SharedCone

abbrev V := Fin 7
def edge (i j : V) : Bool :=
  (([10,69,66,49,88,44,22] : List ℕ).getD i.val 0).testBit j.val

def take (b : Bool) (i : V) : Option V := if b then some i else none

/-- The empty assignment and the seven singleton codes on each shore.
    A proper shared cone is read through one Boolean wire. -/
structure Readout (L R : V → Bool) where
  inner : Option V → Option V → Bool
  outer : Option V → Option V → Bool → Bool
  empty : outer none none (inner none none) = false
  left (i : V) :
    outer (take (!(L i)) i) none (inner (take (L i) i) none) = false
  right (j : V) :
    outer none (take (!(R j)) j) (inner none (take (R j) j)) = false
  pair (i j : V) :
    outer (take (!(L i)) i) (take (!(R j)) j)
      (inner (take (L i) i) (take (R j) j)) = edge i j

private theorem discriminate {f : Bool → Bool} {x y : Bool}
    (hx : f x = false) (hy : f y = true) : Function.Injective f := by
  intro a b h
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all

private theorem same_away {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem connected (L R : V → Bool)
    (h : ∀ i j, edge i j = true → L i = R j) :
    (∀ i, L i = L 0) ∧ (∀ j, R j = L 0) := by
  have paths : ∀ i : V, ∃ a k b : V, edge 0 a = true ∧ edge k a = true ∧
      edge k b = true ∧ edge i b = true := by decide
  have left : ∀ i, L i = L 0 := by
    intro i
    obtain ⟨a,k,b,ha,hka,hkb,hi⟩ := paths i
    exact (h i b hi).trans ((h k b hkb).symm.trans ((h k a hka).trans (h 0 a ha).symm))
  have covers : ∀ j : V, ∃ i : V, edge i j = true := by decide
  refine ⟨left, ?_⟩
  intro j
  obtain ⟨i, hi⟩ := covers j
  exact (h i j hi).symm.trans (left i)

theorem internal_component {L R : V → Bool} (F : Readout L R) {u v : V}
    (hu : L u = true) (hv : R v = true) (he : edge u v = true) :
    (∀ i, L i = true) ∧ (∀ j, R j = true) := by
  have hp : F.outer none none (F.inner (some u) (some v)) = true := by
    simpa [hu,hv,take,he] using F.pair u v
  have inj := discriminate F.empty hp
  have same : ∀ i j, edge i j = true → L i = R j := by
    intro i j hij
    cases hi : L i <;> cases hj : R j <;> try rfl
    · have h0 : F.inner none (some j) = F.inner none none :=
        inj (by simpa [take,hj,F.empty] using F.right j)
      have h1 := F.pair i j
      have h2 := F.left i
      simp [take,hi,hj,h0,hij] at h1 h2
      exact Bool.noConfusion (h2.symm.trans h1)
    · have h0 : F.inner (some i) none = F.inner none none :=
        inj (by simpa [take,hi,F.empty] using F.left i)
      have h1 := F.pair i j
      have h2 := F.right j
      simp [take,hi,hj,h0,hij] at h1 h2
      exact Bool.noConfusion (h2.symm.trans h1)
  obtain ⟨a,b⟩ := connected L R same
  exact ⟨fun i => (a i).trans ((a u).symm.trans hu),fun j => (b j).trans ((a u).symm.trans hu)⟩

private theorem row_away {L R : V → Bool} (F : Readout L R)
    {u j : V} (hu : L u = true) (hj : R j = false) (e : edge u j = true) :
    F.inner (some u) none ≠ F.inner none none := by
  intro eq
  have h := F.pair u j
  have h0 := F.right j
  simp [take,hu,hj,eq,e] at h h0
  exact Bool.noConfusion (h0.symm.trans h)

private theorem col_away {L R : V → Bool} (F : Readout L R)
    {i v : V} (hi : L i = false) (hv : R v = true) (e : edge i v = true) :
    F.inner none (some v) ≠ F.inner none none := by
  intro eq
  have h := F.pair i v
  have h0 := F.left i
  simp [take,hi,hv,eq,e] at h h0
  exact Bool.noConfusion (h0.symm.trans h)

theorem proper_cone {L R : V → Bool} (F : Readout L R) {u v : V}
    (hu : L u = true) (hv : R v = true)
    (proper : (∃ i, L i = false) ∨ (∃ j, R j = false)) :
    (∀ i, L i = true → i = u) ∧ (∀ j, R j = true → j = v) ∧ edge u v = false := by
  have noedge : ∀ i j, L i = true → R j = true → edge i j = false := by
    intro i j hi hj
    cases he : edge i j with
    | false => rfl
    | true =>
      obtain ⟨a,b⟩ := internal_component F hi hj he
      rcases proper with ⟨k,h⟩ | ⟨k,h⟩
      · exact Bool.noConfusion (h.symm.trans (a k))
      · exact Bool.noConfusion (h.symm.trans (b k))
  have rowHas : ∀ i : V, ∃ j : V, edge i j = true := by decide
  have colHas : ∀ j : V, ∃ i : V, edge i j = true := by decide
  have ra : ∀ i, L i = true → F.inner (some i) none ≠ F.inner none none := by
    intro i hi
    obtain ⟨j,h⟩ := rowHas i
    apply row_away F hi _ h
    cases hj : R j with
    | false => rfl
    | true => exact Bool.noConfusion (h.symm.trans (noedge i j hi hj))
  have ca : ∀ j, R j = true → F.inner none (some j) ≠ F.inner none none := by
    intro j hj
    obtain ⟨i,h⟩ := colHas j
    apply col_away F _ hj h
    cases hi : L i with
    | false => rfl
    | true => exact Bool.noConfusion (h.symm.trans (noedge i j hi hj))
  have rowSep : ∀ i k : V, (∀ j, edge i j = edge k j) → i = k := by decide
  have colSep : ∀ j k : V, (∀ i, edge i j = edge i k) → j = k := by decide
  refine ⟨?_,?_,noedge u v hu hv⟩
  · intro i hi
    apply rowSep
    intro j
    cases hj : R j with
    | true => rw [noedge i j hi hj,noedge u j hu hj]
    | false =>
      have a := F.pair i j
      have b := F.pair u j
      have eq := same_away (ra i hi) (ra u hu)
      simp [take,hi,hu,hj] at a b
      exact a.symm.trans ((congrArg (F.outer none (some j)) eq).trans b)
  · intro j hj
    apply colSep
    intro i
    cases hi : L i with
    | true => rw [noedge i j hi hj,noedge i v hi hv]
    | false =>
      have a := F.pair i j
      have b := F.pair i v
      have eq := same_away (ca j hj) (ca v hv)
      simp [take,hi,hj,hv] at a b
      exact a.symm.trans ((congrArg (F.outer (some i) none) eq).trans b)

theorem right_pair_collision {L R : V → Bool} (F : Readout L R) {u v i j : V}
    (hu : L u = true) (hv : R v = true) (hi : L i = false) (hj : R j = false)
    (e : edge u j = true) (f : edge i v = true) :
    F.outer none (some j) (F.inner none (some v)) = true ∧
    F.outer (some i) none (F.inner (some u) none) = true := by
  have eq := same_away (row_away F hu hj e) (col_away F hi hv f)
  constructor
  · rw [←eq]
    simpa [take,hu,hj,e] using F.pair u j
  · rw [eq]
    simpa [take,hi,hv,f] using F.pair i v

end PEqualNP.Outside.L_meta_9815.SharedCone
