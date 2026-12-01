import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18958.Bypass

variable {α : Type*}
abbrev T (α : Type*) := Set α
variable (raw : Set (T α))
def avail (L : List (T α)) (X : T α) := X∈raw ∨ X∈L
def make (L : List (T α)) (X : T α) := ∃ P, avail raw L P ∧ ∃ Q, avail raw L Q ∧ (X=P∩Q ∨ X=P∪Q)
def legal (L : List (T α)) := ∀ i X, L[i]?=some X → make raw (L.take i) X
def clean (F : T α) (L : List (T α)) := L.Nodup ∧ ∀X∈L, X∉raw ∧ X≠F
def lift (A X Y : T α) := X⊆Y ∧ A∩X=A∩Y

theorem lift_refl (A X : T α) : lift A X X := ⟨fun _ h => h,rfl⟩

theorem lift_and {A P Q R S : T α} (p : lift A P R) (q : lift A Q S) : lift A (P∩Q) (R∩S) := by
  constructor
  · exact fun _ h => ⟨p.1 h.1,q.1 h.2⟩
  · ext x
    constructor
    · exact fun h => ⟨h.1,p.1 h.2.1,q.1 h.2.2⟩
    · rintro ⟨a,r,s⟩
      have u : x∈A∩R := ⟨a,r⟩
      have v : x∈A∩S := ⟨a,s⟩
      rw [←p.2] at u
      rw [←q.2] at v
      exact ⟨a,u.2,v.2⟩

theorem lift_or {A P Q R S : T α} (p : lift A P R) (q : lift A Q S) : lift A (P∪Q) (R∪S) := by
  have sub : P∪Q⊆R∪S := fun _ h => h.elim (fun t => Or.inl (p.1 t)) (fun t => Or.inr (q.1 t))
  refine ⟨sub,?_⟩
  ext x
  constructor
  · exact fun h => ⟨h.1,sub h.2⟩
  · rintro ⟨a,r|s⟩
    · have h : x∈A∩R := ⟨a,r⟩
      rw [←p.2] at h
      exact ⟨a,Or.inl h.2⟩
    · have h : x∈A∩S := ⟨a,s⟩
      rw [←q.2] at h
      exact ⟨a,Or.inr h.2⟩

theorem lift_target {A F X : T α} (inside : F⊆A) (s : lift A X F) : X=F := by
  apply Set.Subset.antisymm s.1
  intro t h
  have h' : t∈A∩F := ⟨inside h,h⟩
  rw [←s.2] at h'
  exact h'.2

theorem legalPrefix {L M : List (T α)} (h : legal raw (L++M)) : legal raw L := by
  intro i X atI
  have hi := (List.getElem?_eq_some_iff.mp atI).1
  have step0 := h i X ((List.getElem?_append_left hi).trans atI)
  rwa [List.take_append_of_le_length hi.le] at step0

theorem snoc {L : List (T α)} (h : legal raw L) {X : T α} (hx : make raw L X) :
    legal raw (L++[X]) := by
  intro i Y atI
  by_cases lt : i<L.length
  · have old := h i Y ((List.getElem?_append_left lt).symm.trans atI)
    simpa [List.take_append_of_le_length lt.le] using old
  · have hi := (List.getElem?_eq_some_iff.mp atI).1
    have hi' : i<L.length+1 := by simpa using hi
    have e : i=L.length := by omega
    subst i
    have y : X=Y := by simpa using atI
    subst Y
    simpa using hx

theorem lift_build {A : T α} {L K : List (T α)} {X : T α}
    (restore : ∀P, avail raw L P → ∃Q,avail raw K Q ∧ lift A P Q)
    (hx : make raw L X) : ∃Y, make raw K Y ∧ lift A X Y := by
  obtain ⟨P,hP,Q,hQ,op⟩ := hx
  obtain ⟨R,hR,pr⟩ := restore _ hP
  obtain ⟨S,hS,qs⟩ := restore _ hQ
  rcases op with rfl|rfl
  · exact ⟨R∩S,⟨R,hR,S,hS,Or.inl rfl⟩,lift_and pr qs⟩
  · exact ⟨R∪S,⟨R,hR,S,hS,Or.inr rfl⟩,lift_or pr qs⟩

theorem rebuild {A F : T α} (inside : F⊆A) (pre start tail : List (T α))
    (ok : legal raw (pre++tail)) (absent : F∉pre++tail)
    (hs : legal raw start) (cs : clean raw F start)
    (init : ∀ X, avail raw pre X → ∃Y,avail raw start Y ∧ lift A X Y) :
    ∃ K : List (T α), legal raw K ∧ clean raw F K ∧ K.length≤start.length+tail.length ∧
      (∀Z∈start,Z∈K) ∧ (∀ X, avail raw (pre++tail) X → ∃Y,avail raw K Y ∧ lift A X Y) := by
  classical
  induction tail using List.reverseRecOn with
  | nil => exact ⟨start,hs,cs,by simp,fun _ h => h,by simpa using init⟩
  | append_singleton tail Z ih =>
    rw [←List.append_assoc] at ok absent ⊢
    let L := pre++tail
    have baseOK : legal raw L := legalPrefix raw ok
    have noF : F∉L := fun h => absent (List.mem_append_left _ h)
    obtain ⟨K,kok,ck,sz,keep,rep⟩ := ih baseOK noF
    have zbuild := ok L.length Z (by simp [L])
    rw [List.take_append_length] at zbuild
    obtain ⟨Y,bY,rY⟩ := lift_build raw rep zbuild
    have zy : Y≠F := by
      rintro rfl
      have e := lift_target inside rY
      apply absent
      simp [e]
    have finish (K' : List (T α)) (ko : legal raw K') (cl : clean raw F K')
        (le : K'.length≤K.length+1) (inc : ∀X∈K,X∈K') (yy : avail raw K' Y) :
        ∃ K'' : List (T α), legal raw K'' ∧ clean raw F K'' ∧ K''.length≤start.length+(tail++[Z]).length ∧
          (∀X∈start,X∈K'') ∧
          (∀X,avail raw (L++[Z]) X → ∃Y,avail raw K'' Y ∧ lift A X Y) := by
      refine ⟨K',ko,cl,by simp only [List.length_append,List.length_singleton]; omega,
        fun X h => inc X (keep X h),?_⟩
      intro X hx
      rcases hx with atom|mem
      · exact ⟨X,Or.inl atom,lift_refl A X⟩
      · rcases List.mem_append.mp mem with prior|last
        · obtain ⟨T,ht,rel⟩ := rep X (Or.inr prior)
          exact ⟨T,ht.elim Or.inl (fun h => Or.inr (inc T h)),rel⟩
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨Y,yy,rY⟩
    by_cases av : avail raw K Y
    · exact finish K kok ck (by omega) (fun _ h => h) av
    · have nr : Y∉raw := fun h => av (Or.inl h)
      have nk : Y∉K := fun h => av (Or.inr h)
      apply finish (K++[Y]) (snoc raw kok bY) ?_ (by simp) (fun _ h => List.mem_append_left _ h) (Or.inr (by simp))
      constructor
      · rw [List.nodup_append]
        refine ⟨ck.1,by simp,?_⟩
        intro a ha b hb e
        obtain rfl := List.mem_singleton.mp hb
        exact nk (e ▸ ha)
      · intro X hX
        rcases List.mem_append.mp hX with old|only
        · exact ck.2 X old
        · obtain rfl := List.mem_singleton.mp only
          exact ⟨nr,zy⟩

theorem bypass {A F P S B : T α} (top : (Set.univ : T α)∈raw)
    (pre tail : List (T α)) (whole : legal raw ((pre++[S])++tail))
    (C : clean raw F ((pre++[S])++tail)) (a : A∈pre) (p : avail raw pre P)
    (consumer : S=A∩P ∨ S=A∪P) (b : B∈(pre++[S])++tail)
    (joint : A∩B=F) (strictA : A≠F) (strictB : B≠F) :
    ∃ (K : List (T α)) (B' : T α), legal raw K ∧ clean raw F K ∧
      K.length<((pre++[S])++tail).length ∧ A∈K ∧ avail raw K B' ∧
      B⊆B' ∧ A∩B'=F ∧ B'≠F ∧ A≠B' := by
  classical
  have inside : F⊆A := by rw [←joint]; exact Set.inter_subset_left
  have old := legalPrefix raw (legalPrefix raw whole : legal raw (pre++[S]))
  have memOld {X : T α} (h : X∈pre) : X∈(pre++[S])++tail :=
    List.mem_append_left _ (List.mem_append_left _ h)
  have oldClean : clean raw F pre :=
    ⟨(List.nodup_append.mp (List.nodup_append.mp C.1).1).1,fun X h => C.2 X (memOld h)⟩
  have absent : F∉(pre++[S])++tail := fun h => (C.2 F h).2 rfl
  have initial : ∀X, avail raw (pre++[S]) X → ∃Y, avail raw pre Y ∧ lift A X Y := by
    intro X hx
    rcases hx with atom|mem
    · exact ⟨X,Or.inl atom,lift_refl A X⟩
    · rcases List.mem_append.mp mem with keep|last
      · exact ⟨X,Or.inr keep,lift_refl A X⟩
      · obtain rfl := List.mem_singleton.mp last
        rcases consumer with rfl|rfl
        · exact ⟨P,p,Set.inter_subset_right,by ext x; simp [and_assoc]⟩
        · exact ⟨Set.univ,Or.inl top,Set.subset_univ _,by ext x; simp⟩
  obtain ⟨K,k,c,sz,keep,rep⟩ := rebuild raw inside (pre++[S]) pre tail whole absent old oldClean initial
  obtain ⟨B',hb,r⟩ := rep B (Or.inr b)
  have eq : A∩B'=F := r.2.symm.trans joint
  have f : B'≠F := by
    rintro rfl
    exact strictB (lift_target inside r)
  have different : A≠B' := by
    rintro rfl
    exact strictA (by simpa using eq)
  exact ⟨K,B',k,c,by simp only [List.length_append,List.length_singleton]; omega,
    keep A a,hb,r.1,eq,f,different⟩

end PEqualNP.Outside.L_meta_18958.Bypass
