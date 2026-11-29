import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.Contact
variable {L R : Type} [DecidableEq L] [DecidableEq R]
abbrev Board (L R : Type) := Finset (L × R)
def edge (E : Board L R) (x : Finset L) (y : Finset R) :=
  ∃p∈x, ∃h∈y, (p,h)∈E
def chart (E C : Board L R) (A : Finset L) (B : Finset R) :=
  ∀x y, A⊆x → B⊆y → edge E x y → edge C x y
def nearL (E : Board L R) (B : Finset R) (p:L) := ∃h∈B,(p,h)∈E
def nearR (E : Board L R) (A : Finset L) (h:R) := ∃p∈A,(p,h)∈E
theorem contacts {E C : Board L R} (sub : C⊆E) {A : Finset L} {B : Finset R}
    (indep : ¬edge E A B) :
    chart E C A B ↔
      (∀p h, (p,h)∈E → ¬nearL E B p → ¬nearR E A h → (p,h)∈C) ∧
      (∀p,nearL E B p → nearL C B p) ∧ (∀h,nearR E A h → nearR C A h) := by
  classical
  constructor
  · intro hit
    refine ⟨?_,?_,?_⟩
    · intro p h e pl hr
      obtain ⟨q,hq,r,hr',f⟩ := hit (insert p A) (insert h B)
        (Finset.subset_insert _ _) (Finset.subset_insert _ _)
        ⟨p,Finset.mem_insert_self _ _,h,Finset.mem_insert_self _ _,e⟩
      rcases Finset.mem_insert.mp hq with rfl|qa <;> rcases Finset.mem_insert.mp hr' with rfl|rb
      · exact f
      · exact (pl ⟨r,rb,sub f⟩).elim
      · exact (hr ⟨q,qa,sub f⟩).elim
      · exact (indep ⟨q,qa,r,rb,sub f⟩).elim
    · rintro p ⟨h,hb,e⟩
      obtain ⟨q,hq,r,rb,f⟩ := hit (insert p A) B (Finset.subset_insert _ _) (fun _ z=>z)
        ⟨p,Finset.mem_insert_self _ _,h,hb,e⟩
      rcases Finset.mem_insert.mp hq with rfl|qa
      · exact ⟨r,rb,f⟩
      · exact (indep ⟨q,qa,r,rb,sub f⟩).elim
    · rintro h ⟨p,pa,e⟩
      obtain ⟨q,qa,r,hr,f⟩ := hit A (insert h B) (fun _ z=>z) (Finset.subset_insert _ _)
        ⟨p,pa,h,Finset.mem_insert_self _ _,e⟩
      rcases Finset.mem_insert.mp hr with rfl|rb
      · exact ⟨q,qa,f⟩
      · exact (indep ⟨q,qa,r,rb,sub f⟩).elim
  · rintro ⟨far,left,right⟩ x y ax by' ⟨p,px,h,hy,e⟩
    by_cases ln : nearL E B p
    · obtain ⟨r,rb,f⟩ := left _ ln
      exact ⟨p,px,r,by' rb,f⟩
    by_cases rn : nearR E A h
    · obtain ⟨q,qa,f⟩ := right _ rn
      exact ⟨q,ax qa,h,hy,f⟩
    exact ⟨p,px,h,hy,far p h e ln rn⟩

theorem vetoChart {E C : Board L R} (A : Finset L) (B : Finset R)
    (P D : Finset L → Finset R → Prop)
    (eq : ∀x y, edge E x y ↔ edge C x y ∨ (P x y ∧ ¬D x y))
    (grow : ∀x y u v, x⊆u → y⊆v → D x y → D u v)
    (spur : P A B) (miss : ¬edge E A B) : chart E C A B := by
  classical
  have block : D A B := Classical.byContradiction fun no => miss ((eq _ _).mpr (Or.inr ⟨spur,no⟩))
  intro x y ax by' hit
  exact ((eq x y).mp hit).resolve_right (fun h => h.2 (grow A B x y ax by' block))
end PEqualNP.Outside.L_meta_9838.Contact

namespace PEqualNP.Outside.L_meta_9838.Contact
variable {L R : Type} [DecidableEq L] [DecidableEq R]
def towardL (C : Board L R) (B : Finset R) := C.filter (fun e=>e.2∈B)
def towardR (C : Board L R) (A : Finset L) := C.filter (fun e=>e.1∈A)
def leftSet (C : Board L R) (B : Finset R) := (towardL C B).image Prod.fst
def rightSet (C : Board L R) (A : Finset L) := (towardR C A).image Prod.snd
def avoided (E : Board L R) (A : Finset L) (B : Finset R) :=
  E.filter (fun e=>e.1∉leftSet E B ∧ e.2∉rightSet E A)
theorem memLeft (E:Board L R) (B:Finset R) (p:L) : p∈leftSet E B ↔ nearL E B p := by
  constructor
  · intro h
    obtain ⟨⟨q,k⟩, hk, eq⟩ := Finset.mem_image.mp h
    obtain ⟨em,b⟩ := Finset.mem_filter.mp hk
    change q=p at eq
    subst q
    exact ⟨k,b,em⟩
  · rintro ⟨k,kb,e⟩
    exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_filter.mpr ⟨e,kb⟩,rfl⟩
theorem memRight (E:Board L R) (A:Finset L) (h:R) : h∈rightSet E A ↔ nearR E A h := by
  constructor
  · intro z
    obtain ⟨⟨p,k⟩, hk, eq⟩ := Finset.mem_image.mp z
    obtain ⟨em,a⟩ := Finset.mem_filter.mp hk
    change k=h at eq
    subst k
    exact ⟨p,a,em⟩
  · rintro ⟨p,pa,e⟩
    exact Finset.mem_image.mpr ⟨(p,h),Finset.mem_filter.mpr ⟨e,pa⟩,rfl⟩

theorem price {E C : Board L R} (sub:C⊆E) {A : Finset L} {B : Finset R}
    (indep : ¬edge E A B) (covers : chart E C A B) :
    (avoided E A B).card + (leftSet E B).card + (rightSet E A).card ≤ C.card := by
  have fields := (contacts sub indep).mp covers
  let f := avoided E A B
  let l := towardL C B
  let r := towardR C A
  have lf : leftSet E B ⊆ leftSet C B := fun p hp =>
    (memLeft _ _ _).mpr (fields.2.1 p ((memLeft _ _ _).mp hp))
  have rf : rightSet E A ⊆ rightSet C A := fun h hh =>
    (memRight _ _ _).mpr (fields.2.2 h ((memRight _ _ _).mp hh))
  have lcard : (leftSet E B).card≤l.card :=
    le_trans (Finset.card_le_card lf) Finset.card_image_le
  have rcard : (rightSet E A).card≤r.card :=
    le_trans (Finset.card_le_card rf) Finset.card_image_le
  have contained : (f∪l)∪r ⊆ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · rcases Finset.mem_union.mp h with z|z
      · obtain ⟨ev,nl,nr⟩ := Finset.mem_filter.mp z
        exact fields.1 v.1 v.2 ev (fun m=>nl ((memLeft _ _ _).mpr m)) (fun m=>nr ((memRight _ _ _).mpr m))
      · exact (Finset.mem_filter.mp z).1
    · exact (Finset.mem_filter.mp h).1
  have fl : Disjoint f l := by
    apply Finset.disjoint_left.mpr
    intro v fv lv
    obtain ⟨ce,kb⟩ := Finset.mem_filter.mp lv
    exact (Finset.mem_filter.mp fv).2.1 ((memLeft _ _ _).mpr ⟨v.2,kb,sub ce⟩)
  have allr : Disjoint (f∪l) r := by
    apply Finset.disjoint_left.mpr
    intro v z rv
    obtain ⟨ce,pa⟩ := Finset.mem_filter.mp rv
    rcases Finset.mem_union.mp z with fv|lv
    · exact (Finset.mem_filter.mp fv).2.2 ((memRight _ _ _).mpr ⟨v.1,pa,sub ce⟩)
    · exact indep ⟨v.1,pa,v.2,(Finset.mem_filter.mp lv).2,sub ce⟩
  have z := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint allr,Finset.card_union_of_disjoint fl] at z
  change f.card + (leftSet E B).card + (rightSet E A).card ≤ C.card
  omega
end PEqualNP.Outside.L_meta_9838.Contact
