import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.Doublet

inductive Mode | center | straight | cross deriving DecidableEq
variable {V : Type} [DecidableEq V]
abbrev Edge (V : Type) := Finset V
abbrev Bank (V : Type) := Finset (Edge V)
def key (x y a b : V) : Mode → Bank V
  | .center => {{x,y}}
  | .straight => {{x,a},{y,b}}
  | .cross => {{x,b},{y,a}}
def touch (x y : V) (e : Edge V) := x∈e ∨ y∈e
instance (x y : V) : DecidablePred (touch x y) := fun e => inferInstanceAs (Decidable (x∈e ∨ y∈e))
def uniqueAt (M : Bank V) := ∀ e∈M, ∀ f∈M, ∀ v∈e, v∈f → e=f

theorem unique_of_disjoint (M : Bank V)
    (h : ∀ e∈M, ∀ f∈M, e≠f → Disjoint e f) : uniqueAt M := by
  intro e he f hf v ve vf
  by_contra ne
  exact Finset.disjoint_left.mp (h _ he _ hf ne) ve vf

theorem two_in_three {e : Edge V} {x y a : V} (card : e.card=2) (h : e⊆{x,y,a}) :
    e={x,y} ∨ e={x,a} ∨ e={y,a} := by
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp card
  have hp := h (Finset.mem_insert_self p {q})
  have hq := h (by simp : q ∈ ({p,q}:Edge V))
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> subst_vars <;>
    simp_all [Finset.pair_comm]

theorem inside {x y a : V} {M : Bank V} (pairs : ∀e∈M,e.card=2)
    (h : ∃ e∈M,e⊆{x,y,a}) : {x,y}∈M ∨ {x,a}∈M ∨ {y,a}∈M := by
  obtain ⟨e,he,sub⟩ := h
  rcases two_in_three (pairs _ he) sub with rfl|rfl|rfl <;> tauto

theorem localPart {x y a b : V} (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b) (ab : a≠b)
    {M : Bank V} (pairs : ∀ e∈M, e.card=2) (uniq : uniqueAt M)
    (left : ∃ e∈M, e⊆{x,y,a}) (right : ∃ e∈M, e⊆{x,y,b}) :
    ∃ k, M.filter (touch x y) = key x y a b k := by
  have raw1 := inside pairs left
  have raw2 := inside pairs right
  by_cases mid : ({x,y}:Edge V)∈M
  · refine ⟨.center,?_⟩
    ext h
    simp only [Finset.mem_filter, key,Finset.mem_singleton]
    constructor
    · rintro ⟨hm,hx|hy⟩
      · exact uniq _ hm _ mid _ hx (by simp)
      · exact uniq _ hm _ mid _ hy (by simp)
    · rintro rfl; exact ⟨mid,Or.inl (by simp)⟩
  · rcases raw1.resolve_left mid with pa|qa <;> rcases raw2.resolve_left mid with pb|qb
    · have eq := uniq _ pa _ pb x (by simp) (by simp)
      have : a∈({x,b}:Finset V) := eq ▸ (by simp : a∈({x,a}:Finset V))
      simp [xa.symm,ab] at this
    · refine ⟨.straight,?_⟩
      ext h
      simp only [Finset.mem_filter,key,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hm,hx|hy⟩
        · exact Or.inl (uniq _ hm _ pa _ hx (by simp))
        · exact Or.inr (uniq _ hm _ qb _ hy (by simp))
      · rintro (rfl|rfl)
        · exact ⟨pa,Or.inl (by simp)⟩
        · exact ⟨qb,Or.inr (by simp)⟩
    · refine ⟨.cross,?_⟩
      ext h
      simp only [Finset.mem_filter,key,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hm,hx|hy⟩
        · exact Or.inl (uniq _ hm _ pb _ hx (by simp))
        · exact Or.inr (uniq _ hm _ qa _ hy (by simp))
      · rintro (rfl|rfl)
        · exact ⟨pb,Or.inl (by simp)⟩
        · exact ⟨qa,Or.inr (by simp)⟩
    · have eq := uniq _ qa _ qb y (by simp) (by simp)
      have : a∈({y,b}:Finset V) := eq ▸ (by simp : a∈({y,a}:Finset V))
      simp [ya.symm,ab] at this

/-- The exterior retains arbitrary residual observations. The same finite
classification works even if either private port has readers elsewhere. -/
noncomputable def splitEquiv {I E : Type*} [DecidableEq E]
    (off : E → Prop) [DecidablePred off] (block : I → Finset E)
    (separates : Function.Injective block) (localBlock : ∀ i, ∀ e∈block i, ¬off e)
    (ok : Finset E → Prop)
    (recognize : ∀ M, ok M → ∃ i, M.filter (fun e => ¬off e) = block i) :
    {M : Finset E // ok M} ≃
      {q : I×Finset E // (∀ e∈q.2,off e) ∧ ok (block q.1 ∪ q.2)} := by
  classical
  let mode (M : {s // ok s}) := Classical.choose (recognize M.val M.property)
  have seen (M : {s // ok s}) : M.val.filter (fun e => ¬off e) = block (mode M) :=
    Classical.choose_spec (recognize M.val M.property)
  have paste (M : {s // ok s}) : block (mode M) ∪ M.val.filter off = M.val := by
    rw [← seen]; ext e; simp; tauto
  refine { toFun := fun M => ⟨(mode M,M.val.filter off),
            (fun _ he=> (Finset.mem_filter.mp he).2),by rw [paste]; exact M.property⟩
           invFun := fun q => ⟨block q.val.1 ∪ q.val.2,q.property.2⟩
           left_inv := fun M => Subtype.ext (paste M)
           right_inv := ?_ }
  rintro ⟨⟨i,T⟩,hT,hok⟩
  apply Subtype.ext
  apply Prod.ext
  · apply separates
    rw [← seen]
    ext e
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,no⟩
      · exact h
      · exact (no (hT _ h)).elim
    · intro h
      exact ⟨Or.inl h,localBlock i e h⟩
  · ext e
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h|h,yes⟩
      · exact (localBlock i e h yes).elim
      · exact h
    · intro h; exact ⟨Or.inr h,hT _ h⟩

end PEqualNP.Outside.L_meta_32582.Doublet
namespace PEqualNP.Outside.L_meta_32582.Doublet
variable {V : Type} [DecidableEq V]

theorem keyInjective {x y a b : V} (xy : x≠y) (xa : x≠a) (xb : x≠b)
    (ya : y≠a) (yb : y≠b) (ab : a≠b) : Function.Injective (key x y a b) := by
  let read (M : Bank V) : Mode :=
    if {x,y}∈M then .center else if {x,a}∈M then .straight else .cross
  have distinct {e f : Edge V} {p : V} (he : p∈e) (hf : p∉f) : e≠f := by
    rintro rfl
    exact hf he
  have n1 : ({x,y}:Edge V) ≠ {x,a} := distinct (p:=y) (by simp) (by simp [xy.symm,ya])
  have n2 : ({x,y}:Edge V) ≠ {y,b} := distinct (p:=x) (by simp) (by simp [xy,xb])
  have n3 : ({x,y}:Edge V) ≠ {x,b} := distinct (p:=y) (by simp) (by simp [xy.symm,yb])
  have n4 : ({x,y}:Edge V) ≠ {y,a} := distinct (p:=x) (by simp) (by simp [xy,xa])
  have n5 : ({x,a}:Edge V) ≠ {x,b} := distinct (p:=a) (by simp) (by simp [xa.symm,ab])
  have n6 : ({x,a}:Edge V) ≠ {y,a} := distinct (p:=x) (by simp) (by simp [xy,xa])
  have inverse : Function.LeftInverse read (key x y a b) := by
    intro i
    cases i <;> simp [read,key,n1,n2,n3,n4,n5,n6]
  exact inverse.injective

noncomputable def liftDoublet {x y a b : V} (xy : x≠y) (xa : x≠a) (xb : x≠b)
    (ya : y≠a) (yb : y≠b) (ab : a≠b) (ok : Bank V → Prop)
    (pairs : ∀ M, ok M → ∀ e∈M,e.card=2)
    (matching : ∀ M, ok M → uniqueAt M)
    (left : ∀ M, ok M → ∃ e∈M, e⊆{x,y,a})
    (right : ∀ M, ok M → ∃ e∈M, e⊆{x,y,b}) :
    {M : Bank V // ok M} ≃ {q : Mode×Bank V //
      (∀e∈q.2, ¬ touch x y e) ∧ ok (key x y a b q.1 ∪ q.2)} := by
  classical
  apply splitEquiv (fun e => ¬touch x y e) (key x y a b) (keyInjective xy xa xb ya yb ab)
  · intro i e he
    cases i <;> simp only [key,Finset.mem_singleton,Finset.mem_insert] at he
    · subst e; simp [touch]
    · rcases he with rfl|rfl <;> simp [touch]
    · rcases he with rfl|rfl <;> simp [touch]
  · intro M hM
    simpa only [not_not] using
      localPart xa xb ya yb ab (pairs M hM) (matching M hM) (left M hM) (right M hM)

end PEqualNP.Outside.L_meta_32582.Doublet
