import PEqualNP.Defs

namespace ForestTrace
variable {I : Type*}
def delta (b v : Bool) : Bool := b != v

theorem disjointInput (op : Bool → Bool → Bool) (a b u v : Bool)
    (separate : delta a u = false ∨ delta b v = false) :
    delta (op a b) (op u v) =
      ((delta (op a b) (op (!a) b) && delta a u) ||
       (delta (op a b) (op a (!b)) && delta b v)) := by
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all [delta]

/-- On disjoint predecessor cones, even a fully unrestricted Boolean
lookup gate passes a fixed subunion of the two perturbation sets. -/
theorem subsetUnion (op : Bool → Bool → Bool) (a b : Bool) (u v : I → Bool)
    (h : ∀ i, delta a (u i) = false ∨ delta b (v i) = false) :
    ∃ l r : Bool, ∀ i, delta (op a b) (op (u i) (v i)) =
      ((l && delta a (u i)) || (r && delta b (v i))) :=
  ⟨_,_,fun i => disjointInput op a b (u i) (v i) (h i)⟩

/-- Two equal observable words on unread raw singletons cannot have different target values. -/
theorem indistinguishable {W D : Type*} (decoder : W → D → Bool) (word : I → W)
    (direct : I → D) (goal : I → Bool)
    (correct : ∀ i, decoder (word i) (direct i) = goal i)
    {i j : I} (code : word i = word j) (unread : direct i = direct j) :
    goal i = goal j := by rw [←correct i,←correct j,code,unread]

end ForestTrace
