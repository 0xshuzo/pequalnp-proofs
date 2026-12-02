import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_177.TwoBits

abbrev Color := Fin 4
def plus (a b : Color) : Color := Fin.ofNat 4 (a.val ^^^ b.val)

theorem palette : ∀ (u v w : Color), plus u v ≠ 0 → plus u v ≠ u → plus u v ≠ v →
    w=0 ∨ w=u ∨ w=v ∨ w=plus u v := by decide +kernel

theorem opposite : ∀ u v x y : Color, plus u v ≠ 0 → plus u v ≠ u → plus u v ≠ v →
    x ≠ plus u v → y ≠ plus u v →
    (plus x y = plus u v ↔ (x=u ∧ y=v) ∨ (x=v ∧ y=u)) := by decide +kernel

-- Empty supports, singleton supports and independent two-vertex supports are valid on the right.
-- Each colliding pair in the cut graph can be completed on the other three physical holes.
def Local {V : Type} (edge : V → V → Prop) (color : V → Color) : Prop :=
  ∀ i j, edge i j →
    plus (color i) (color j) ≠ 0 ∧
    (∀ k, plus (color i) (color j) ≠ color k) ∧
    (∀ k l, ¬edge k l → plus (color i) (color j) ≠ plus (color k) (color l))

theorem complete_bipartite {V : Type} (edge : V → V → Prop) (color : V → Color)
    (nonempty : ∃ i j, edge i j) (good : Local edge color) :
    ∃ U W : Set V, Disjoint U W ∧ ∀ i j, edge i j ↔ (i ∈ U ∧ j ∈ W) ∨ (i ∈ W ∧ j ∈ U) := by
  obtain ⟨a,b,ab⟩ := nonempty
  let u := color a
  let v := color b
  let t := plus u v
  obtain ⟨hn,miss,separate⟩ := good a b ab
  have hu : t ≠ u := miss a
  have hv : t ≠ v := miss b
  have uv : u ≠ v := by
    intro eq
    have same : ∀ x : Color, plus x x = 0 := by decide
    exact hn (by change plus u v=0; rw [eq,same])
  refine ⟨{i | color i=u},{i | color i=v},Set.disjoint_left.mpr ?_,?_⟩
  · intro i hi hj
    exact uv (hi.symm.trans hj)
  · intro i j
    have cod : (plus (color i) (color j) = t) ↔
        (color i=u ∧ color j=v) ∨ (color i=v ∧ color j=u) :=
      opposite u v _ _ hn hu hv (Ne.symm (miss i)) (Ne.symm (miss j))
    constructor
    · intro e
      apply cod.mp
      obtain ⟨not0,notval,_⟩ := good i j e
      rcases palette u v (plus (color i) (color j)) hn hu hv with non | a' | b' | t'
      · exact False.elim (not0 non)
      · exact False.elim (notval a a')
      · exact False.elim (notval b b')
      · exact t'
    · intro cross
      by_contra no
      exact separate i j no (cod.mpr cross).symm

theorem shores_separate {A B : Finset (Fin 5)} (sep : Disjoint A B)
    (X Y : Finset (Fin 5)) (empty_part : Disjoint X A ∨ Disjoint X B)
    (oneA : (Y ∩ A).card = 1) (oneB : (Y ∩ B).card = 1) :
    ((X ∩ A).card % 2, (X ∩ B).card % 2) ≠ ((Y ∩ A).card % 2, (Y ∩ B).card % 2) := by
  rw [oneA,oneB]
  rcases empty_part with left | right
  · rw [Finset.disjoint_iff_inter_eq_empty.mp left]
    simp
  · rw [Finset.disjoint_iff_inter_eq_empty.mp right]
    simp

end PEqualNP.Outside.L_pcx_177.TwoBits
