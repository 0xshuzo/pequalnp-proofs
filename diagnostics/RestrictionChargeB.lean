import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8577_aux.Restriction
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

def primitiveGraph (P : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
    (P w).card ≤ 1 ∨ (∃ i < w, P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, P w = P a ∪ P b)

def localSupport (P : ℕ → Finset α) (T : Finset α) (w : ℕ) := if P w ⊆ T then P w else ∅
def multi (P : ℕ → Finset α) (O : Finset ℕ) (T : Finset α) :=
  O.filter fun w=>P w ⊆ T ∧ 2≤(P w).card

theorem localRoots (P : ℕ → Finset α) (O : Finset ℕ) (graph : primitiveGraph P O)
    (T : Finset α) (roots : Finset ℕ) (N : ℕ) (z : α) (before : ∀ i∈roots, i<N)
    (inside : ∀ i∈roots, P i ⊆ T) :
    (roots.biUnion P).card ≤ (multi P O T).card + roots.card := by
  classical
  have ok : Admission (localSupport P T) (multi P O T) := by
    intro w
    by_cases here : P w ⊆ T
    · by_cases small : (P w).card≤1
      · exact Or.inl (by simpa [localSupport,here] using small)
      · rcases graph w with base|⟨a,ha,eq⟩|⟨pay,a,ha,b,hb,eq⟩
        · exact False.elim (small base)
        · exact Or.inr (Or.inl ⟨a,ha,by simp [localSupport,eq]⟩)
        · have ap : P a ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_left _ h)
          have bp : P b ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_right _ h)
          exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,here,by omega⟩,a,ha,b,hb,
            by simp only [localSupport,if_pos here,if_pos ap,if_pos bp]; rw [eq]⟩)
    · exact Or.inl (by simp [localSupport,here])
  have same : roots.biUnion P = roots.biUnion (localSupport P T) := by
    ext x
    simp only [Finset.mem_biUnion]
    exact exists_congr fun i=> and_congr_right (fun hi=>by simp [localSupport,inside i hi])
  rw [same]
  exact many _ _ ok z roots N before


def Black (P : ℕ→Finset α) (R : Finset α) (w : ℕ) := P w⊆R
instance (P : ℕ→Finset α) (R : Finset α) (w : ℕ) : Decidable (Black P R w) :=
  inferInstanceAs (Decidable (P w⊆R))
def boundary (P : ℕ→Finset α) (R : Finset α) (G : Finset ℕ) (l r : ℕ→ℕ) :=
  G.filter (fun w=> ¬Black P R w ∧ (Black P R (l w) ∨ Black P R (r w)))
def rootAt (P : ℕ→Finset α) (R : Finset α) (l r : ℕ→ℕ) (w : ℕ) :=
  if Black P R (l w) then l w else r w

theorem erasedCount (P : ℕ→Finset α) (R : Finset α) (G : Finset ℕ) (l r : ℕ→ℕ)
    (root N : ℕ) (z : α) (bound : ∀w∈G,w<N) (back : ∀w∈G,l w<w ∧ r w<w)
    (shape : ∀w, (P w).card≤1 ∨ (w∈G ∧ l w<w ∧ r w<w ∧ P w=P (l w)∪P (r w)))
    (needed : R⊆P root) (kept : ¬Black P R root) :
    R.card ≤ (G.filter (fun w=>Black P R (l w) ∨ Black P R (r w))).card := by
  classical
  let B := boundary P R G l r
  let collect := B.image (rootAt P R l r)
  have structure' : primitiveGraph P G := by
    intro w
    rcases shape w with h|⟨m,lt,rt,e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨m,l w,lt,r w,rt,e⟩)
  have blackAt (w) (hw:w∈B) : Black P R (rootAt P R l r w) := by
    rcases (Finset.mem_filter.mp hw).2.2 with ha|hb
    · simp [rootAt,ha]
    · by_cases ha:Black P R (l w) <;> simp [rootAt,ha,hb]
  have before (i) (hi:i∈collect) : i<N := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hi
    have hg := (Finset.mem_filter.mp hw).1
    have hn := bound w hg
    obtain ⟨la,ra⟩ := back w hg
    unfold rootAt
    split <;> omega
  have coverage (w : ℕ) : ¬Black P R w → P w∩R⊆collect.biUnion P := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro imp x hx
      obtain ⟨px,rx⟩:=Finset.mem_inter.mp hx
      rcases shape w with sm|⟨m,la,ra,e⟩
      · exfalso
        apply imp
        intro y hy
        have eq:=Finset.card_le_one_iff.mp sm hy px
        rw [eq];exact rx
      · rcases Finset.mem_union.mp (e ▸ px) with h|h
        · by_cases p:Black P R (l w)
          · have bm:w∈B := Finset.mem_filter.mpr ⟨m,imp,Or.inl p⟩
            apply Finset.mem_biUnion.mpr
            exact ⟨l w,Finset.mem_image.mpr ⟨w,bm,by simp [rootAt,p]⟩,h⟩
          · exact ih _ la p (Finset.mem_inter.mpr ⟨h,rx⟩)
        · by_cases p:Black P R (r w)
          · have np:¬Black P R (l w) := by
              intro q
              apply imp
              rw [Black,e]
              exact Finset.union_subset q p
            have bm:w∈B := Finset.mem_filter.mpr ⟨m,imp,Or.inr p⟩
            exact Finset.mem_biUnion.mpr ⟨r w,Finset.mem_image.mpr ⟨w,bm,by simp [rootAt,np]⟩,h⟩
          · exact ih _ ra p (Finset.mem_inter.mpr ⟨h,rx⟩)
  have all : R⊆collect.biUnion P := fun x hx=>coverage root kept (Finset.mem_inter.mpr ⟨needed hx,hx⟩)
  have inside (i) (hi:i∈collect) : P i⊆R := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hi
    exact blackAt w hw
  have first:= localRoots P G structure' R collect N z before inside
  have roots : collect.card≤B.card := Finset.card_image_le
  have dis : Disjoint (multi P G R) B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2.1
  have inc : multi P G R ∪ B ⊆ G.filter (fun w=>Black P R (l w) ∨ Black P R (r w)) := by
    intro w hw
    rcases Finset.mem_union.mp hw with a|b
    · obtain ⟨m,all',big⟩:=Finset.mem_filter.mp a
      rcases shape w with sm|⟨_,_,_,e⟩
      · omega
      · exact Finset.mem_filter.mpr ⟨m,Or.inl (fun x hx=>all' (e.symm ▸ Finset.mem_union_left _ hx))⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp b).1,(Finset.mem_filter.mp b).2.2⟩
  have last:=Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis] at last
  have := Finset.card_le_card all
  omega
end PEqualNP.Outside.L_meta_8577_aux.Restriction
