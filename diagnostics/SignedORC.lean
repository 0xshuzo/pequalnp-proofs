import PEqualNP.Defs
namespace PEqualNP.Outside.SignedOR136596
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


inductive Lane (P D : ℕ → Finset α) (O : Finset ℕ) (p q z : ℕ) (w : ℕ) : Prop where
  | atom (one : (P w).card≤1) (flat : D w=∅)
  | meet (a b : ℕ) (earlier : a<w ∧ b<w) (up : P w⊆P a ∨ P w⊆P b) (down : D w⊆D a∪D b)
  | join (a b : ℕ) (earlier : a<w ∧ b<w) (pay : w∈O) (up : P w⊆P a∪P b) (down : D w⊆D a∪D b)
  | inv (a : ℕ) (earlier : a<w) (site : w=p ∨ w=q) (firstInput : w=p → a=z)
      (up : P w⊆D a) (down : D w⊆P a)

theorem signedAdmission (P D : ℕ → Finset α) (O : Finset ℕ) (p q z : ℕ)
    (hz : z<p) (pq : p≤q) (lane : ∀ w,Lane P D O p q z w) : Admission P O := by
  classical
  have empty (w : ℕ) : w<p → D w=∅ := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro small
      cases lane w with
      | atom _ d => exact d
      | meet a b before _ down =>
        rw [ih _ before.1 (by omega),ih _ before.2 (by omega),Finset.empty_union] at down
        exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx=>by simpa using down hx)
      | join a b before _ _ down =>
        rw [ih _ before.1 (by omega),ih _ before.2 (by omega),Finset.empty_union] at down
        exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx=>by simpa using down hx)
      | inv a earlier site _ _ _ => rcases site with h|h <;> omega
  have bounded (w : ℕ) : w<q → D w⊆P z := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro small
      cases lane w with
      | atom _ d => simp [d]
      | meet a b before _ down =>
        exact down.trans (Finset.union_subset (ih _ before.1 (by omega)) (ih _ before.2 (by omega)))
      | join a b before _ _ down =>
        exact down.trans (Finset.union_subset (ih _ before.1 (by omega)) (ih _ before.2 (by omega)))
      | inv a earlier site first _ down =>
        have wp : w=p := site.resolve_right (by omega)
        simpa [first wp] using down
  intro w
  cases lane w with
  | atom one _ => exact Or.inl one
  | meet a b before up _ =>
    rcases up with ha|hb
    · exact Or.inr (Or.inl ⟨a,before.1,ha⟩)
    · exact Or.inr (Or.inl ⟨b,before.2,hb⟩)
  | join a b before pay up _ => exact Or.inr (Or.inr ⟨pay,a,before.1,b,before.2,up⟩)
  | inv a earlier site _ up _ =>
    rcases site with wp|wq
    · rw [empty a (by omega)] at up
      exact Or.inl ((Finset.card_le_card up).trans (by simp))
    · exact Or.inr (Or.inl ⟨z,by omega,up.trans (bounded a (by omega))⟩)

def plus {n : ℕ} (u : Bool) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i=>u=false ∧ x i=true
def minus {n : ℕ} (u : Bool) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i=>u=true ∧ x i=false

theorem boolMeet {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    (plus (a&&b) (fun i=>x i&&y i) ⊆ plus a x ∨ plus (a&&b) (fun i=>x i&&y i) ⊆ plus b y) ∧
    minus (a&&b) (fun i=>x i&&y i) ⊆ minus a x ∪ minus b y := by
  constructor
  · cases a <;> cases b
    · left; intro i; simp [plus] <;> tauto
    · left; intro i; simp [plus] <;> tauto
    · right; intro i; simp [plus]
    · left; simp [plus]
  · intro i
    cases a <;> cases b <;> cases h : x i <;> cases t : y i <;> simp [minus,h,t]
theorem boolJoin {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    plus (a||b) (fun i=>x i||y i) ⊆ plus a x ∪ plus b y ∧
    minus (a||b) (fun i=>x i||y i) ⊆ minus a x ∪ minus b y := by
  constructor <;> intro i <;> cases a <;> cases b <;> cases h : x i <;> cases t : y i <;> simp [plus,minus,h,t]
theorem boolInvert {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    plus (!a) (fun i=> !(x i))=minus a x ∧ minus (!a) (fun i=> !(x i))=plus a x := by
  constructor <;> ext i <;> cases a <;> cases t : x i <;> simp [plus,minus,t]

theorem paid (P D : ℕ → Finset (Fin 7)) (O : Finset ℕ) (p q z out : ℕ)
    (hz : z<p) (pq : p≤q) (lane : ∀ w,Lane P D O p q z w) (yes : P out=Finset.univ) : 6≤O.card := by
  have h:=many P O (signedAdmission P D O p q z hz pq lane) (0 : Fin 7) {out} (out+1)
    (by intro i hi; obtain rfl:=Finset.mem_singleton.mp hi; omega)
  simp [yes] at h
  omega
end PEqualNP.Outside.SignedOR136596
