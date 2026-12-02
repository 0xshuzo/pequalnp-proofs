import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.TwoChannels

variable {V : Type} (G : SimpleGraph V)

def Hit (s : Set V) : Prop := ∃ a ∈ s, ∃ b ∈ s, G.Adj a b

def Up (f : Set V → Prop) : Prop := ∀ s t, s ⊆ t → f s → f t

def ContextUp (f : Set V → Prop → Prop → Prop) : Prop :=
  ∀ s t p q p' q', s ⊆ t → (p → p') → (q → q') → f s p q → f t p' q'

def Factors (I J O : Set V) : Prop :=
  ∃ h k : Set V → Prop, ∃ d : Set V → Prop → Prop → Prop,
    Up h ∧ Up k ∧ ContextUp d ∧
    ∀ a, Hit G a ↔ d (a ∩ O) (h (a ∩ I)) (k (a ∩ J))

def Canonical (T s : Set V) : Prop := Hit G s ∨ ∃ a ∈ s, a ∈ T

def Separates (I J O T U : Set V) : Prop :=
  ∀ a b, G.Adj a b → ∀ n : Set V, ¬Hit G n → ({a,b} : Set V) ∩ O ⊆ n →
    (Canonical G T (({a,b} : Set V) ∩ I) ∧ ¬Canonical G T (n ∩ I)) ∨
    (Canonical G U (({a,b} : Set V) ∩ J) ∧ ¬Canonical G U (n ∩ J))

theorem hitUp : Up (Hit G) := by
  rintro s t sub ⟨a,ha,b,hb,ab⟩
  exact ⟨a,sub ha,b,sub hb,ab⟩

theorem canonUp (T : Set V) : Up (Canonical G T) := by
  rintro s t sub (edge|⟨a,ha,mem⟩)
  · exact Or.inl (hitUp G s t sub edge)
  · exact Or.inr ⟨a,sub ha,mem⟩

theorem localWitness (f : Set V → Prop) (up : Up f) (I n : Set V)
    (a b : V) (ab : G.Adj a b) (neg : ¬Hit G n)
    (yes : f (({a,b} : Set V) ∩ I)) (no : ¬f (n ∩ I)) :
    Canonical G {v | f {v}} (({a,b} : Set V) ∩ I) ∧ ¬Canonical G {v | f {v}} (n ∩ I) := by
  classical
  constructor
  · by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · exact Or.inl ⟨a,⟨by simp,ha⟩,b,⟨by simp,hb⟩,ab⟩
    · apply Or.inr
      refine ⟨a,⟨by simp,ha⟩,up _ _ ?_ yes⟩
      intro v hv
      rcases (show v=a ∨ v=b by simpa using hv.1) with rfl|rfl
      · simp
      · exact (hb hv.2).elim
    · apply Or.inr
      refine ⟨b,⟨by simp,hb⟩,up _ _ ?_ yes⟩
      intro v hv
      rcases (show v=a ∨ v=b by simpa using hv.1) with rfl|rfl
      · exact (ha hv.2).elim
      · simp
    · apply False.elim
      apply no (up _ _ ?_ yes)
      intro v hv
      rcases (show v=a ∨ v=b by simpa using hv.1) with rfl|rfl
      · exact (ha hv.2).elim
      · exact (hb hv.2).elim
  · rintro (edge|⟨v,hv,single⟩)
    · exact neg (hitUp G (n ∩ I) n (fun _ z => z.1) edge)
    · exact no (up _ _ (Set.singleton_subset_iff.mpr hv) single)

theorem exactTwo (I J O : Set V) :
    Factors G I J O ↔ ∃ T U, Separates G I J O T U := by
  classical
  constructor
  · rintro ⟨h,k,d,hu,ku,du,rep⟩
    refine ⟨{v | h {v}}, {v | k {v}}, ?_⟩
    intro a b ab n neg ext
    let e : Set V := {a,b}
    have edge : Hit G e := ⟨a,by simp [e],b,by simp [e],ab⟩
    by_cases sepH : h (e ∩ I) ∧ ¬h (n ∩ I)
    · exact Or.inl (localWitness G h hu I n a b ab neg sepH.1 sepH.2)
    by_cases sepK : k (e ∩ J) ∧ ¬k (n ∩ J)
    · exact Or.inr (localWitness G k ku J n a b ab neg sepK.1 sepK.2)
    apply False.elim (neg ((rep n).mpr ?_))
    exact du _ _ _ _ _ _ (fun v z => ⟨ext z,z.2⟩)
      (fun z => by by_contra hn; exact sepH ⟨z,hn⟩)
      (fun z => by by_contra hn; exact sepK ⟨z,hn⟩) ((rep e).mp edge)
  · rintro ⟨T,U,sep⟩
    let h := Canonical G T
    let k := Canonical G U
    let d (s : Set V) (p q : Prop) : Prop := ∃ a b, G.Adj a b ∧
      ({a,b} : Set V) ∩ O ⊆ s ∧ (h (({a,b} : Set V) ∩ I) → p) ∧ (k (({a,b} : Set V) ∩ J) → q)
    refine ⟨h,k,d,canonUp G T,canonUp G U,?_,?_⟩
    · rintro s t p q p' q' sub hp hq ⟨a,b,ab,ex,x,y⟩
      exact ⟨a,b,ab,fun _ v => sub (ex v),fun v => hp (x v),fun v => hq (y v)⟩
    · intro s
      constructor
      · rintro ⟨a,ha,b,hb,ab⟩
        have pair : ({a,b} : Set V) ⊆ s := by
          intro v hv
          rcases (show v=a ∨ v=b by simpa using hv) with rfl|rfl
          · exact ha
          · exact hb
        exact ⟨a,b,ab,fun _ v => ⟨pair v.1,v.2⟩,
          canonUp G T _ _ (fun _ v => ⟨pair v.1,v.2⟩),
          canonUp G U _ _ (fun _ v => ⟨pair v.1,v.2⟩)⟩
      · rintro ⟨a,b,ab,ex,x,y⟩
        by_contra neg
        rcases sep a b ab s neg (fun _ v => (ex v).1) with hsep|ksep
        · exact hsep.2 (x hsep.1)
        · exact ksep.2 (y ksep.1)

theorem clauses (p q x y : Prop) :
    ((p ∧ ¬x) ∨ (q ∧ ¬y)) ↔ ((p ∨ q) ∧ (p ∨ ¬y) ∧ (¬x ∨ q) ∧ (¬x ∨ ¬y)) := by
  tauto

end PEqualNP.Outside.L_meta_9743.TwoChannels

namespace PEqualNP.Outside.L_meta_9743.TwoChannels

variable {V : Type} (G : SimpleGraph V)

def FiniteRows (I J O T U : Set V) : Prop :=
  ∀ a b, G.Adj a b →
    let e : Set V := {a,b}
    let w := e ∩ O
    let p := Canonical G T (e ∩ I)
    let q := Canonical G U (e ∩ J)
    ¬ Hit G w →
    (p ∨ q) ∧
    (∀ v ∈ J ∩ U, ¬Hit G (insert v w) → p) ∧
    (∀ u ∈ I ∩ T, ¬Hit G (insert u w) → q) ∧
    (∀ u ∈ I ∩ T, ∀ v ∈ J ∩ U, Hit G (insert u (insert v w)))

theorem separates_iff_small (I J O T U : Set V) :
    Separates G I J O T U ↔ FiniteRows G I J O T U := by
  classical
  constructor
  · intro step a b ab
    dsimp only
    intro wneg
    let w := ({a,b} : Set V) ∩ O
    refine ⟨?_,?_,?_,?_⟩
    · rcases step a b ab w wneg (fun _ z => z) with x|y
      · exact Or.inl x.1
      · exact Or.inr y.1
    · rintro v ⟨vJ,vU⟩ nneg
      rcases step a b ab (insert v w) nneg (Set.subset_insert _ _) with x|y
      · exact x.1
      · exact (y.2 (Or.inr ⟨v,⟨Set.mem_insert _ _,vJ⟩,vU⟩)).elim
    · rintro u ⟨uI,uT⟩ nneg
      rcases step a b ab (insert u w) nneg (Set.subset_insert _ _) with x|y
      · exact (x.2 (Or.inr ⟨u,⟨Set.mem_insert _ _,uI⟩,uT⟩)).elim
      · exact y.1
    · rintro u ⟨uI,uT⟩ v ⟨vJ,vU⟩
      by_contra neg
      have ext : w ⊆ insert u (insert v w) := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
      rcases step a b ab (insert u (insert v w)) neg ext with x|y
      · exact x.2 (Or.inr ⟨u,⟨Set.mem_insert _ _,uI⟩,uT⟩)
      · exact y.2 (Or.inr ⟨v,⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),vJ⟩,vU⟩)
  · intro rows a b ab n neg ext
    let w := ({a,b} : Set V) ∩ O
    let e : Set V := {a,b}
    have wneg : ¬Hit G w := fun z => neg (hitUp G _ _ ext z)
    obtain ⟨pq,rf,lf,both⟩ := rows a b ab wneg
    have trimmed : ∀ A : Set V, ¬Hit G (n ∩ A) := fun A z => neg (hitUp G (n ∩ A) n (fun _ h => h.1) z)
    by_cases xl : ∃ u ∈ n ∩ I, u ∈ T
    · obtain ⟨u,⟨un,ui⟩,ut⟩ := xl
      have sub : insert u w ⊆ n := Set.insert_subset un ext
      apply Or.inr
      refine ⟨lf u ⟨ui,ut⟩ (fun z => neg (hitUp G _ _ sub z)),?_⟩
      rintro (z|⟨v,⟨vn,vj⟩,vu⟩)
      · exact trimmed J z
      · exact neg (hitUp G _ _ (Set.insert_subset un (Set.insert_subset vn ext))
          (both u ⟨ui,ut⟩ v ⟨vj,vu⟩))
    · have off : ¬Canonical G T (n ∩ I) := fun z => z.elim (trimmed I) xl
      by_cases yes : Canonical G T (e ∩ I)
      · exact Or.inl ⟨yes,off⟩
      · refine Or.inr ⟨pq.resolve_left yes,?_⟩
        rintro (z|⟨v,⟨vn,vj⟩,vu⟩)
        · exact trimmed J z
        · exact yes (rf v ⟨vj,vu⟩ (fun z => neg (hitUp G _ _ (Set.insert_subset vn ext) z)))

theorem twoChannelRows (I J O : Set V) :
    Factors G I J O ↔ ∃ T U, FiniteRows G I J O T U := by
  rw [exactTwo]
  constructor <;> rintro ⟨T,U,h⟩
  · exact ⟨T,U,(separates_iff_small G I J O T U).mp h⟩
  · exact ⟨T,U,(separates_iff_small G I J O T U).mpr h⟩

end PEqualNP.Outside.L_meta_9743.TwoChannels
