import PEqualNP.Defs

namespace ClosedShore9815

variable {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]

def profile (neighbors : V → Finset W) (x : Finset V) := x.biUnion neighbors
def closure (neighbors : V → Finset W) (s : Finset W) : Finset V := by
  classical exact Finset.univ.filter fun i => neighbors i ⊆ s

theorem closureOrder (n : V → Finset W) {a b : Finset W} (ab : a ⊆ b) :
    closure n a ⊆ closure n b := by
  classical
  intro i h
  have hi : n i ⊆ a := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ab (hi hj)⟩

theorem closeExact (n : V → Finset W) (x : Finset V) :
    profile n (closure n (profile n x)) = profile n x := by
  classical
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hi).2 hj
  · intro h
    obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp h
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,hj⟩
    intro w hw
    exact Finset.mem_biUnion.mpr ⟨i,hi,hw⟩

theorem rowRecover {K : Type} (n : V → Finset W)
    (tag : Finset V → K) (decode : K → W → Bool)
    (rep : ∀ x j, decode (tag x) j = true ↔ j ∈ profile n x)
    {s t : Finset W} (hs : ∃ x, profile n x = s) (ht : ∃ x, profile n x = t)
    (eq : tag (closure n s) = tag (closure n t)) : s = t := by
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨y,rfl⟩ := ht
  ext j
  have key := congrArg (fun z => decode z j) eq
  have l := rep (closure n (profile n x)) j
  have r := rep (closure n (profile n y)) j
  rw [closeExact] at l r
  change decode (tag (closure n (profile n x))) j =
    decode (tag (closure n (profile n y))) j at key
  rw [key] at l
  exact l.symm.trans r

theorem semanticOrder {K : Type} [Preorder K] (n : V → Finset W)
    (tag : Finset V → K) (mono : Monotone tag) {s t : Finset W} (st : s ⊆ t) :
    tag (closure n s) ≤ tag (closure n t) := mono (closureOrder n st)

theorem readOrder {K : Type} [Preorder K] (n : V → Finset W)
    (tag : Finset V → K) (decode : K → W → Bool)
    (rep : ∀ x j, decode (tag x) j = true ↔ j ∈ profile n x)
    (increases : ∀ {a b} j, a ≤ b → decode a j = true → decode b j = true)
    {x y : Finset V} (xy : tag x ≤ tag y) : profile n x ⊆ profile n y := by
  intro j hj
  exact (rep y j).1 (increases j xy ((rep x j).2 hj))

end ClosedShore9815
