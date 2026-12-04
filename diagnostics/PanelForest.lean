import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.PanelForest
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

theorem separate (P : ℕ → Finset α) (O : Finset ℕ) (T U : Finset α)
    (codegree : (T ∩ U).card ≤ 1) : Disjoint (multi P O T) (multi P O U) := by
  rw [Finset.disjoint_left]
  intro w ht hu
  obtain ⟨_,t,k⟩:=Finset.mem_filter.mp ht
  obtain ⟨_,u,_⟩:=Finset.mem_filter.mp hu
  have sub : P w ⊆ T∩U := fun _ h=>Finset.mem_inter.mpr ⟨t h,u h⟩
  have bound:=(Finset.card_le_card sub).trans codegree
  omega
end PEqualNP.Outside.L_meta_9838.PanelForest

namespace PEqualNP.Outside.L_meta_9838.PanelForest

variable {R C : Type} [DecidableEq R] [DecidableEq C]

theorem columnDebit (z : C) (P : ℕ → Finset C) (O : Finset ℕ)
    (graph : primitiveGraph P O)
    (rows : Finset R) (neigh covered : R → Finset C) (roots : R → Finset ℕ)
    (codegree : ∀ r ∈ rows, ∀ s ∈ rows, r ≠ s → ((neigh r) ∩ (neigh s)).card ≤ 1)
    (encl : ∀ r ∈ rows, ∀ w ∈ roots r, P w ⊆ neigh r)
    (hits : ∀ r ∈ rows, covered r ⊆ (roots r).biUnion P)
    (N : ℕ) (prior : ∀ r ∈ rows, ∀ w ∈ roots r, w < N) :
    (∑ r ∈ rows, (covered r).card) ≤
      (O.filter (fun w => 2 ≤ (P w).card)).card + ∑ r ∈ rows, (roots r).card := by
  classical
  let cost := fun r => multi P O (neigh r)
  have size (r) (hr : r ∈ rows) : (covered r).card ≤ (cost r).card + (roots r).card :=
    (Finset.card_le_card (hits r hr)).trans (localRoots P O graph (neigh r) (roots r) N z
      (prior r hr) (encl r hr))
  have split : (rows.biUnion cost).card = ∑ r ∈ rows, (cost r).card := by
    apply Finset.card_biUnion
    intro r hr s hs ne
    exact separate P O _ _ (codegree r hr s hs ne)
  have sub : rows.biUnion cost ⊆ O.filter (fun w => 2 ≤ (P w).card) := by
    intro w hw
    obtain ⟨r,_,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨pay,_,big⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨pay,big⟩
  have total := Finset.sum_le_sum (s:=rows) (fun r hr => size r hr)
  rw [Finset.sum_add_distrib, ←split] at total
  exact total.trans (Nat.add_le_add_right (Finset.card_le_card sub) _)

theorem onePanel (z : C) (P : ℕ → Finset C) (O : Finset ℕ) (graph : primitiveGraph P O)
    (rows : Finset R) (neigh covered : R → Finset C) (pick : R → ℕ)
    (codegree : ∀ r ∈ rows, ∀ s ∈ rows, r ≠ s → ((neigh r) ∩ (neigh s)).card ≤ 1)
    (sels : ∀ r ∈ rows, P (pick r) ⊆ neigh r)
    (positive : ∀ r ∈ rows, covered r ⊆ P (pick r))
    (N : ℕ) (prior : ∀ r ∈ rows, pick r < N)
    (pure : rows.card ≤ (O.filter (fun w => (P w).card < 2)).card + 1)
    (clauses matching joins : ℕ) (lower : matching+1 ≤ clauses) (assembly : clauses ≤ joins+1) :
    (∑ r ∈ rows, (covered r).card) + matching ≤ O.card + joins + 1 := by
  classical
  have h := columnDebit z P O graph rows neigh covered (fun r => {pick r}) codegree
    (by simpa using sels) (by simpa using positive) N (by simpa using prior)
  simp at h
  have split : (O.filter (fun w => 2 ≤ (P w).card)).card +
      (O.filter (fun w => (P w).card < 2)).card = O.card := by
    simpa only [Nat.not_le] using (Finset.card_filter_add_card_filter_not (s:=O)
      (p:=fun w => 2 ≤ (P w).card))
  omega

end PEqualNP.Outside.L_meta_9838.PanelForest
