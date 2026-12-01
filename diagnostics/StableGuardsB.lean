import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.GuardEnvelope
variable {R C : Type}
abbrev Rel (R C : Type) := R → C → Prop
def hit (G : Rel R C) (X : Set R) (Y : Set C) := ∃ r∈X, ∃ c∈Y, G r c
def hood (G : Rel R C) (X : Set R) : Set C := {c | ∃ r∈X, G r c}
def guard (K : Rel R C) (U X : Set R) (Y : Set C) :=
  (∃ r∈X, r∉U) ∨ ∃ c∈Y, c∈hood K U
def test (K : Rel R C) (B : Set (Set R)) (X : Set R) (Y : Set C) :=
  ∀ U∈B, guard K U X Y

theorem protects (K : Rel R C) (B : Set (Set R)) (X : Set R) (Y : Set C) :
    hit K X Y → test K B X Y := by
  rintro ⟨r,x,c,y,k⟩ U _
  by_cases u : r∈U
  · exact Or.inr ⟨c,y,r,u,k⟩
  · exact Or.inl ⟨r,x,u⟩

theorem safety (K G : Rel R C) (B : Set (Set R)) :
    (∀ X Y, test K B X Y → hit G X Y) ↔
      ∀ X, ∃ U∈B, X⊆U ∧ hood K U ⊆ hood G X := by
  classical
  constructor
  · intro ok X
    by_contra none
    let Y : Set C := {c | c∉hood G X}
    have accepted : test K B X Y := by
      intro U b
      by_cases sub : X⊆U
      · right
        by_contra no
        apply none
        refine ⟨U,b,sub,?_⟩
        intro c k
        by_contra g
        exact no ⟨c,g,k⟩
      · left
        by_contra n
        apply sub
        intro r x
        by_contra p
        exact n ⟨r,x,p⟩
    obtain ⟨r,x,c,y,g⟩ := ok X Y accepted
    exact y ⟨r,x,g⟩
  · intro ok X Y accepted
    obtain ⟨U,b,sub,h⟩ := ok X
    rcases accepted U b with ⟨r,x,p⟩ | ⟨c,y,k⟩
    · exact (p (sub x)).elim
    · obtain ⟨r,x,g⟩ := h k
      exact ⟨r,x,c,y,g⟩

theorem withExterior (K H G : Rel R C) (B : Set (Set R))
    (cover : ∀ r c, G r c ↔ H r c ∨ K r c) :
    (∀ X Y, (hit H X Y ∨ test K B X Y) ↔ hit G X Y) ↔
      ∀ X, ∃ U∈B, X⊆U ∧ hood K U⊆hood G X := by
  constructor
  · intro ok
    apply (safety K G B).mp
    exact fun X Y h => (ok X Y).mp (Or.inr h)
  · intro cond X Y
    constructor
    · rintro (⟨r,x,c,y,h⟩|t)
      · exact ⟨r,x,c,y,(cover _ _).mpr (Or.inl h)⟩
      · exact (safety K G B).mpr cond X Y t
    · rintro ⟨r,x,c,y,g⟩
      rcases (cover _ _).mp g with h|k
      · exact Or.inl ⟨r,x,c,y,h⟩
      · exact Or.inr (protects K B X Y ⟨r,x,c,y,k⟩)


variable {I : Type}
def rawTest (omittedRows : I → Set R) (columns : I → Set C) (X : Set R) (Y : Set C) :=
  ∀ i, (∃ r∈X, r∉omittedRows i) ∨ ∃ c∈Y,c∈columns i

theorem rawSafety (G : Rel R C) (omittedRows : I → Set R) (columns : I → Set C) :
    (∀ X Y, rawTest omittedRows columns X Y → hit G X Y) ↔
      ∀ X, ∃ i, X⊆omittedRows i ∧ columns i⊆hood G X := by
  classical
  constructor
  · intro ok X
    by_contra miss
    let Y : Set C := {c | c∉hood G X}
    have t : rawTest omittedRows columns X Y := by
      intro i
      by_cases sub : X⊆omittedRows i
      · right
        by_contra no
        apply miss
        refine ⟨i,sub,?_⟩
        intro c k
        by_contra g
        exact no ⟨c,g,k⟩
      · left
        by_contra no
        apply sub
        intro r xr
        by_contra n
        exact no ⟨r,xr,n⟩
    obtain ⟨r,x,c,y,g⟩ := ok X Y t
    exact y ⟨r,x,g⟩
  · intro ok X Y t
    obtain ⟨i,h,k⟩ := ok X
    rcases t i with ⟨r,x,m⟩|⟨c,y,l⟩
    · exact (m (h x)).elim
    · obtain ⟨r,x,g⟩ := k l
      exact ⟨r,x,c,y,g⟩

def stableOn (K G : Rel R C) (D A : Set R) :=
  A⊆D ∧ ∀ r∈D, (∀ c,K r c → c∈hood G A) → r∈A

theorem forcedPattern (K G : Rel R C) (omittedRows : I → Set R) (columns : I → Set C)
    (protect : ∀ X Y,hit K X Y → rawTest omittedRows columns X Y)
    (safe : ∀ X Y,rawTest omittedRows columns X Y → hit G X Y)
    {D A : Set R} (st : stableOn K G D A) : ∃ i, A=omittedRows i ∩ D := by
  classical
  obtain ⟨i,sub,ceil⟩ := (rawSafety G omittedRows columns).mp safe A
  refine ⟨i,Set.Subset.antisymm (fun r h => ⟨sub h,st.1 h⟩) ?_⟩
  intro r h
  apply st.2 r h.2
  intro c k
  apply ceil
  have t := protect {r} {c} (show hit K {r} {c} from ⟨r,by simp,c,by simp,k⟩)
  rcases t i with ⟨s,x,n⟩|⟨d,y,l⟩
  · have eq : s=r := Set.mem_singleton_iff.mp x
    exact (n (eq.symm ▸ h.1)).elim
  · have eq : d=c := Set.mem_singleton_iff.mp y
    exact eq ▸ l

theorem countPatterns [Fintype I] (K G : Rel R C) (omittedRows : I → Set R) (columns : I → Set C)
    (protect : ∀ X Y,hit K X Y → rawTest omittedRows columns X Y)
    (safe : ∀ X Y,rawTest omittedRows columns X Y → hit G X Y)
    (D : Set R) (Q : Finset (Set R)) (stable : ∀ A∈Q,stableOn K G D A) :
    Q.card≤Fintype.card I := by
  classical
  let all := (Finset.univ : Finset I).image (fun i => omittedRows i ∩ D)
  have incl : Q⊆all := by
    intro A a
    obtain ⟨i,hi⟩ := forcedPattern K G omittedRows columns protect safe (stable A a)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩
  exact (Finset.card_le_card incl).trans (by simpa [all] using
    (Finset.card_image_le (s:=Finset.univ) (f:=fun i => omittedRows i ∩ D)))

end PEqualNP.Outside.L_meta_9743.GuardEnvelope
