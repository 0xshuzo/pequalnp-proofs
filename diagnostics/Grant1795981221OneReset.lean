import PEqualNP.Defs

namespace OneReset9822

variable {A I : Type} [Preorder A]

def Preserves (h : A → Prop) : Prop := ∀ {x y}, x ≤ y → h x → h y

def WithOneNeg (r : A → I → Prop) : Prop :=
  ∃ h : A → Prop, Preserves h ∧
    ∃ q : A → Prop → I → Prop,
      (∀ {x y p t i}, x ≤ y → (p → t) → q x p i → q y t i) ∧
      ∀ x i, r x i ↔ q x (¬h x) i

def CommonReset (r : A → I → Prop) : Prop :=
  ∃ h : A → Prop, Preserves h ∧
    ∀ {x y i}, x ≤ y → (h x ↔ h y) → r x i → r y i

theorem exactCriterion (r : A → I → Prop) : WithOneNeg r ↔ CommonReset r := by
  constructor
  · rintro ⟨h,m,q,g,spec⟩
    refine ⟨h,m,?_⟩
    intro x y i le eq hx
    exact (spec y i).2 (g le (fun n hy => n (eq.mpr hy)) ((spec x i).1 hx))
  · rintro ⟨h,m,keep⟩
    let q : A → Prop → I → Prop := fun a t i =>
      ∃ x, x ≤ a ∧ ((¬h x) → t) ∧ r x i
    refine ⟨h,m,q,?_,?_⟩
    · intro x y p t i xy pt hx
      obtain ⟨a,ax,ap,hi⟩ := hx
      exact ⟨a,ax.trans xy,fun n => pt (ap n),hi⟩
    · intro y i
      constructor
      · exact fun hy => ⟨y,le_rfl,id,hy⟩
      · rintro ⟨x,xy,back,hx⟩
        have eq : h x ↔ h y := by
          constructor
          · exact m xy
          · intro hy
            by_contra nx
            exact back nx hy
        exact keep xy eq hx

theorem oneCrossing {r : A → I → Prop} (hr : WithOneNeg r)
    {a b c d : A} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    {i j : I} (ai : r a i) (bi : ¬r b i) (cj : r c j) (dj : ¬r d j) : False := by
  obtain ⟨h,m,keep⟩ := (exactCriterion r).mp hr
  have hb : h b := by
    by_contra nb
    have na : ¬h a := fun ha => nb (m ab ha)
    exact bi (keep ab ⟨m ab,fun h => (nb h).elim⟩ ai)
  have hc := m bc hb
  exact dj (keep cd ⟨m cd,fun _ => hc⟩ cj)

end OneReset9822
