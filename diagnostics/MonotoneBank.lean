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

namespace PEqualNP.Outside.L_meta_9838.MonotoneBank
open PEqualNP.Outside.L_meta_9838.PanelForest
abbrev V := Fin 20
def masks : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def N (r : V) : Finset V := Finset.univ.filter fun c => masks[r.val]!.testBit c.val
theorem overlap : ∀ r s : V, r ≠ s → ((N r) ∩ (N s)).card ≤ 1 := by decide +kernel
theorem mass : ∑ r : V, (N r).card = 95 := by decide +kernel
def outside (r : V) : Finset V := Finset.univ \ N r
noncomputable def pts (v : ℕ → Finset V → Prop) (w : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun a => v w {a})
@[simp] theorem mem_pts (v : ℕ → Finset V → Prop) (w : ℕ) (c : V) :
    c ∈ pts v w ↔ v w {c} := by classical simp [pts]
noncomputable def dark (v : ℕ → Finset V → Prop) (r : V) (w : ℕ) : Finset V := by
  classical
  exact if v w (outside r) then ∅ else pts v w

def Positive (v : ℕ → Finset V → Prop) (O : Finset ℕ) := ∀ w,
  (∀ r, ¬v w (outside r) → (pts v w).card ≤ 1) ∨
  (∃ a<w, ∃ b<w, ∀ X, v w X ↔ v a X ∧ v b X) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, ∀ X, v w X ↔ v a X ∨ v b X)

theorem debit (v : ℕ → Finset V → Prop) (O : Finset ℕ)
    (mon : ∀ w (X Y : Finset V), X ⊆ Y → v w X → v w Y)
    (graph : Positive v O) (out : V → ℕ)
    (target : ∀ r X, v (out r) X ↔ ∃ a ∈ N r, a ∈ X) : 75 ≤ O.card := by
  classical
  let cost := fun r => multi (pts v) O (N r)
  have contained (r : V) (w : ℕ) (off : ¬v w (outside r)) : pts v w ⊆ N r := by
    intro a ha
    by_contra h
    apply off
    apply mon w {a} (outside r) _ ((mem_pts ..).mp ha)
    simpa [outside] using h
  have adm (r : V) : Admission (dark v r) (cost r) := by
    intro w
    by_cases off : v w (outside r)
    · exact Or.inl (by simp [dark,off])
    by_cases sm : (pts v w).card ≤ 1
    · exact Or.inl (by simpa [dark,off] using sm)
    rcases graph w with base | ⟨a,ha,b,hb,eq⟩ | ⟨paid,a,ha,b,hb,eq⟩
    · exact (sm (base r off)).elim
    · have one : ¬v a (outside r) ∨ ¬v b (outside r) := by
        by_cases aa : v a (outside r)
        · exact Or.inr fun bb => off ((eq _).mpr ⟨aa,bb⟩)
        · exact Or.inl aa
      rcases one with aa | bb
      · refine Or.inr (Or.inl ⟨a,ha,?_⟩)
        simp only [dark,if_neg off,if_neg aa]
        intro c hc
        exact (mem_pts ..).mpr (((eq _).mp ((mem_pts ..).mp hc)).1)
      · refine Or.inr (Or.inl ⟨b,hb,?_⟩)
        simp only [dark,if_neg off,if_neg bb]
        intro c hc
        exact (mem_pts ..).mpr (((eq _).mp ((mem_pts ..).mp hc)).2)
    · have aa : ¬v a (outside r) := fun h => off ((eq _).mpr (Or.inl h))
      have bb : ¬v b (outside r) := fun h => off ((eq _).mpr (Or.inr h))
      have mem : w ∈ cost r := Finset.mem_filter.mpr ⟨paid,contained r w off,by omega⟩
      refine Or.inr (Or.inr ⟨mem,a,ha,b,hb,?_⟩)
      simp only [dark,if_neg off,if_neg aa,if_neg bb]
      intro c hc
      rcases (eq _).mp ((mem_pts ..).mp hc) with av | bv
      · exact Finset.mem_union_left _ ((mem_pts ..).mpr av)
      · exact Finset.mem_union_right _ ((mem_pts ..).mpr bv)
  have bound (r : V) : (N r).card ≤ (cost r).card + 1 := by
    have off : ¬v (out r) (outside r) := by
      intro bad
      obtain ⟨a,an,ah⟩ := (target r _).mp bad
      exact (Finset.mem_sdiff.mp ah).2 an
    have same : pts v (out r) = N r := by
      ext c
      simp [target]
    have h := many _ _ (adm r) (0 : V) {out r} (out r + 1) (by simp)
    simpa [dark,off,same] using h
  have split : (Finset.univ.biUnion cost).card = ∑ r, (cost r).card := by
    apply Finset.card_biUnion
    intro r _ s _ ne
    exact separate (pts v) O _ _ (overlap r s ne)
  have sub : Finset.univ.biUnion cost ⊆ O := by
    intro w hw
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp hr).1
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => bound r)
  rw [Finset.sum_add_distrib,mass,←split] at total
  have size := Finset.card_le_card sub
  have ones : ∑ _r : V, (1:ℕ) = 20 := by simp
  omega
end PEqualNP.Outside.L_meta_9838.MonotoneBank
