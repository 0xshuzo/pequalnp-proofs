import PEqualNP.Defs
namespace Grant1796044508.Seeded
variable {V : Type*} [DecidableEq V]

/-- The dark subdiagram of arbitrary physical AND/OR gates under a fixed
    cofactor. A dark AND transfers its singleton probes to one dark operand. -/
structure Diagram (V : Type*) [DecidableEq V] where
  size : Nat
  support : Nat → Finset V
  dark : Nat → Prop
  isOr : Nat → Prop
  l : Nat → Nat
  r : Nat → Nat
  step : ∀ q < size, dark q →
    (support q).card ≤ 1 ∨
    (∃ u < q, dark u ∧ support q ⊆ support u) ∨
    (isOr q ∧ l q < q ∧ r q < q ∧ dark (l q) ∧ dark (r q) ∧
      support q = support (l q) ∪ support (r q))

variable (D : Diagram V)
def hit (P : Finset V) (q : Nat) := (D.support q ∩ P).Nonempty

noncomputable def bill (A P : Finset V) : Finset Nat := by
  classical
  exact (Finset.range D.size).filter fun q =>
    D.dark q ∧ D.isOr q ∧ (¬hit D A (D.l q) ∨ ¬hit D A (D.r q)) ∧ 2 ≤ (D.support q ∩ P).card ∧
      hit D P (D.l q) ∧ hit D P (D.r q)

theorem incl (A : Finset V) {P T : Finset V} (sub : P ⊆ T) : bill D A P ⊆ bill D A T := by
  classical
  intro q h
  obtain ⟨bound,hd,ho,ha,hc,hl,hr⟩ := Finset.mem_filter.mp h
  have lift (w) : D.support w ∩ P ⊆ D.support w ∩ T :=
    fun _ hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,sub (Finset.mem_inter.mp hx).2⟩
  exact Finset.mem_filter.mpr ⟨bound,hd,ho,ha,hc.trans (Finset.card_le_card (lift q)),
    hl.mono (lift _),hr.mono (lift _)⟩

theorem strictIncrease {A : Finset V} {x : V} {P : Finset V} (new : x ∉ P) (anchors : A ⊆ P)
    {w : Nat} (wb : w < D.size) (wd : D.dark w) (wx : x ∈ D.support w)
    (wh : hit D P w) : (bill D A P).card < (bill D A (insert x P)).card := by
  classical
  let qual (q : Nat) := q < D.size ∧ D.dark q ∧ x ∈ D.support q ∧ hit D P q
  have someQ : ∃ q, qual q := ⟨w,wb,wd,wx,wh⟩
  let q := Nat.find someQ
  obtain ⟨qb,qd,qx,qp⟩ := Nat.find_spec someQ
  have prior (u : Nat) (hu : u < q) : ¬qual u := Nat.find_min someQ hu
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have xy : x ≠ y := fun eq => new (eq.symm ▸ yp)
  have distinct : 1 < (D.support q ∩ insert x P).card :=
    Finset.one_lt_card.mpr ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩,
      y,Finset.mem_inter.mpr ⟨qy,Finset.mem_insert_of_mem yp⟩,xy⟩
  rcases D.step q qb qd with small | ⟨u,uq,du,sub⟩ | ⟨op,al,bl,da,db,un⟩
  · have two : 1 < (D.support q).card := Finset.one_lt_card.mpr ⟨x,qx,y,qy,xy⟩
    omega
  · exact False.elim (prior u uq ⟨uq.trans qb,du,sub qx,y,Finset.mem_inter.mpr ⟨sub qy,yp⟩⟩)
  · have advance {a b : Nat} (smallA : a<q) (darkA : D.dark a)
        (xa : x∈D.support a) (yb : y∈D.support b) :
        hit D (insert x P) a ∧ hit D (insert x P) b ∧ ¬hit D P a := by
      exact ⟨⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
        ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
        fun z => prior a smallA ⟨smallA.trans qb,darkA,xa,z⟩⟩
    have newFee (la : hit D (insert x P) (D.l q)) (ra : hit D (insert x P) (D.r q))
        (lost : ¬(hit D P (D.l q) ∧ hit D P (D.r q))) :
        (bill D A P).card < (bill D A (insert x P)).card := by
      have avoid : ¬hit D A (D.l q) ∨ ¬hit D A (D.r q) := by
        by_contra! both
        have grow (w : Nat) : hit D A w → hit D P w := fun h => h.mono fun _ hm =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, anchors (Finset.mem_inter.mp hm).2⟩
        exact lost ⟨grow _ both.1,grow _ both.2⟩
      have hn : q ∈ bill D A (insert x P) := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr qb,qd,op,avoid,distinct,la,ra⟩
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl D A (Finset.subset_insert _ _),?_⟩)
      intro eq
      rw [← eq] at hn
      obtain ⟨_,_,_,_,_,left,right⟩ := Finset.mem_filter.mp hn
      exact lost ⟨left,right⟩
    rw [un, Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact False.elim (prior _ al ⟨al.trans qb,da,xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩)
    · obtain ⟨la,ra,n⟩ := advance al da xa yb
      exact newFee la ra (fun h => n h.1)
    · obtain ⟨ra,la,n⟩ := advance bl db xb ya
      exact newFee la ra (fun h => n h.2)
    · exact False.elim (prior _ bl ⟨bl.trans qb,db,xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩)


theorem anchoredPrice (A P : Finset V) (ne : A.Nonempty) (w : Nat)
    (wb : w < D.size) (dw : D.dark w) (hA : A ⊆ D.support w)
    (hP : P ⊆ D.support w) : (P \ A).card ≤ (bill D A (A ∪ P)).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ D.support w := fun p hp => hP (Finset.mem_insert_of_mem hp)
    have prev := ih sub
    by_cases xa : x ∈ A
    · have unions : A ∪ insert x P = A ∪ P := by ext r; by_cases eq : r=x <;> simp [eq,xa]
      have diff : insert x P \ A = P \ A := by ext r; by_cases eq : r=x <;> simp [eq,xa]
      simpa only [unions,diff] using prev
    · obtain ⟨y,hy⟩ := ne
      have newx : x ∉ A ∪ P := by simp [xa,hx]
      have inc := strictIncrease D (A := A) newx Finset.subset_union_left wb dw
        (hP (Finset.mem_insert_self _ _))
        ⟨y,Finset.mem_inter.mpr ⟨hA hy, Finset.mem_union_left _ hy⟩⟩
      have unions : A ∪ insert x P = insert x (A ∪ P) := by ext r; simp; tauto
      have diff : insert x P \ A = insert x (P \ A) := by
        ext r; by_cases eq : r=x <;> simp [eq,xa]
      have nx : x ∉ P \ A := fun h => hx (Finset.mem_sdiff.mp h).1
      rw [unions,diff,Finset.card_insert_of_notMem nx]
      omega

end Grant1796044508.Seeded
