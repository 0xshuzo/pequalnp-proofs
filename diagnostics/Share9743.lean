import PEqualNP.Defs
namespace PEqualNP.Outside.Shared9743
variable {R C J W : Type*}
def hood (K : R→C→Prop) (s : Set R) : Set C := { c | ∃r∈s,K r c }
def hit (K : R→C→Prop) (s : Set R) (t : Set C) : Prop := ∃r∈s,∃c∈t,K r c
def raw (om : Set R) (col : Set C) (X : Set R) (Y : Set C) : Prop :=
  (∃r∈X,r∉om) ∨ ∃c∈Y,c∈col
def usable (K : R→C→Prop) (om : Set R) (col : Set C) : Prop := hood K om ⊆ col

theorem protects {K : R→C→Prop} {om : Set R} {col : Set C} :
    usable K om col ↔ ∀X Y,hit K X Y → raw om col X Y := by
  constructor
  · intro ok X Y h
    obtain ⟨r,rx,c,cy,edge⟩ := h
    by_cases v : r∈om
    · exact Or.inr ⟨c,cy,ok ⟨r,v,edge⟩⟩
    · exact Or.inl ⟨r,rx,v⟩
  · intro h c hc
    obtain ⟨r,ro,rc⟩ := hc
    have q := h {r} {c} ⟨r,rfl,c,rfl,rc⟩
    rcases q with ⟨s,rs,o⟩|⟨a,ca,b⟩
    · exact False.elim (o ((Set.mem_singleton_iff.mp rs) ▸ ro))
    · exact (Set.mem_singleton_iff.mp ca) ▸ b

def rejects (G : R→C→Prop) (om : Set R) (col : Set C) (X : Set R) : Prop :=
  X⊆om ∧ col⊆hood G X

theorem rejection {G : R→C→Prop} {om : Set R} {col : Set C} {X : Set R} :
    rejects G om col X ↔ ¬raw om col X (hood G X)ᶜ := by
  classical
  constructor
  · rintro ⟨a,b⟩ (⟨r,rx,no⟩|⟨c,out,yes⟩)
    · exact no (a rx)
    · exact out (b yes)
  · intro no
    constructor
    · intro r rx
      by_contra v
      exact no (Or.inl ⟨r,rx,v⟩)
    · intro c cy
      by_contra out
      exact no (Or.inr ⟨c,out,cy⟩)

abbrev Request (J R : Type*) := J × Set R

/-- All requirements assigned one color. Repetitions among a,b,c are allowed. -/
def compatible (K : J→R→C→Prop) (G : R→C→Prop) (P : Set (Request J R)) : Prop :=
  ∀a∈P,∀b∈P,∀c∈P,hood (K a.1) b.2 ⊆ hood G c.2

theorem oneClause (K : J→R→C→Prop) (G : R→C→Prop) (P : Set (Request J R)) :
    compatible K G P ↔ ∃om : Set R,∃col : Set C,
      ∀ p∈P,usable (K p.1) om col ∧ rejects G om col p.2 := by
  classical
  constructor
  · intro h
    let om : Set R := {r | ∃ p∈P,r∈p.2}
    let col : Set C := {z | ∃ p∈P,z∈hood (K p.1) om}
    refine ⟨om,col,?_⟩
    intro p hp
    constructor
    · intro z hz
      exact ⟨p,hp,hz⟩
    · refine ⟨fun _ h => ⟨p,hp,h⟩,?_⟩
      intro z hz
      obtain ⟨a,ha,r,⟨b,hb,rb⟩,edge⟩ := hz
      exact h a ha b hb p hp ⟨r,rb,edge⟩
  · rintro ⟨om,col,h⟩ a ha b hb c hc z hz
    obtain ⟨r,rb,edge⟩ := hz
    exact (h c hc).2.2 ((h a ha).1 ⟨r,(h b hb).2.1 rb,edge⟩)

def bank (om : W→Set R) (col : W→Set C) (uses : J→W→Prop)
    (j : J) (X : Set R) (Y : Set C) :=
  ∀w,uses j w → raw (om w) (col w) X Y

theorem cover_iff (G : R→C→Prop) (om : W→Set R) (col : W→Set C)
    (uses : J→W→Prop) (j : J) :
    (∀X Y,bank om col uses j X Y → hit G X Y) ↔
      ∀X,∃w,uses j w ∧ rejects G (om w) (col w) X := by
  classical
  constructor
  · intro safe X
    by_contra none
    have pass : bank om col uses j X (hood G X)ᶜ := by
      intro w u
      by_contra f
      exact none ⟨w,u,rejection.mpr f⟩
    obtain ⟨r,rx,c,out,edge⟩ := safe X _ pass
    exact out ⟨r,rx,edge⟩
  · intro witnesses X Y accepted
    obtain ⟨w,u,rs,cs⟩ := witnesses X
    rcases accepted w u with ⟨r,rx,n⟩|⟨c,cy,g⟩
    · exact False.elim (n (rs rx))
    · obtain ⟨r,rx,edge⟩ := cs g
      exact ⟨r,rx,c,cy,edge⟩

theorem exactBank (K : J→R→C→Prop) (G : R→C→Prop) :
    (∃ om : W→Set R,∃col : W→Set C,∃uses : J→W→Prop,
      (∀j X Y,hit (K j) X Y → bank om col uses j X Y) ∧
      (∀j X Y,bank om col uses j X Y → hit G X Y)) ↔
    ∃color : Request J R→W,∀w,compatible K G {p | color p=w} := by
  classical
  constructor
  · rintro ⟨om,col,uses,keep,safe⟩
    have wit (p : Request J R) := (cover_iff G om col uses p.1).mp (safe p.1) p.2
    let f (p : Request J R) := (wit p).choose
    refine ⟨f,fun w => (oneClause K G _).mpr ⟨om w,col w,?_⟩⟩
    intro p hp
    change f p=w at hp
    subst w
    have k := (wit p).choose_spec
    exact ⟨protects.mpr (fun X Y h => keep p.1 X Y h (f p) k.1),k.2⟩
  · rintro ⟨f,proper⟩
    have cls (w : W) := (oneClause K G _).mp (proper w)
    let om (w : W) := (cls w).choose
    let col (w : W) := (cls w).choose_spec.choose
    let uses (j : J) (w : W) := ∃X,f (j,X)=w
    have spec (j : J) (X : Set R) (w : W) (h : f (j,X)=w) :
        usable (K j) (om w) (col w) ∧ rejects G (om w) (col w) X :=
      (cls w).choose_spec.choose_spec (j,X) h
    refine ⟨om,col,uses,?_,?_⟩
    · intro j X Y h w u
      obtain ⟨Z,hz⟩ := u
      exact protects.mp (spec j Z w hz).1 X Y h
    · intro j
      apply (cover_iff G om col uses j).mpr
      intro X
      exact ⟨f (j,X),⟨X,rfl⟩,(spec j X _ rfl).2⟩
end PEqualNP.Outside.Shared9743
