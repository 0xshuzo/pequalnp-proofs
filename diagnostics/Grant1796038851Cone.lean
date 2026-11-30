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

end PEqualNP.Outside.L_meta_9815.SharedCone
