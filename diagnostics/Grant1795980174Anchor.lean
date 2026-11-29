import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.Anchor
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
        (Finset.card_le_card all).trans (Finset.card_union_le.trans (Nat.add_le_add (prior a ha) (prior b hb)))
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

theorem pair_union (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O)
    (a b c d : ℕ) (z : α) (h₁ : z∈F a ∪ F b) (h₂ : z∈F c ∪ F d) :
    ((F a ∪ F b) ∪ (F c ∪ F d)).card ≤ O.card+3 := by
  classical
  let N := a+b+c+d+1
  obtain ⟨R,size,uncharged,tiny⟩ := thinout F O h z N
  have sz : R.card ≤ O.card := size.trans (Finset.card_filter_le ..)
  have small (i j : ℕ) (hi : i<N) (hj : j<N) (hz : z∈F i ∪ F j) :
      (((F i ∪ F j) \ R).erase z).card ≤ 1 := by
    have eq : (F i ∪ F j) \ R = (F i \ R) ∪ (F j \ R) := by ext v; simp; tauto
    have two : ((F i ∪ F j) \ R).card ≤ 2 := by
      rw [eq]
      exact Finset.card_union_le.trans (Nat.add_le_add (tiny _ hi) (tiny _ hj))
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hz,uncharged⟩)]
    omega
  have ab := small a b (by dsimp [N];omega) (by dsimp [N];omega) h₁
  have cd := small c d (by dsimp [N];omega) (by dsimp [N];omega) h₂
  have sub : (F a ∪ F b) ∪ (F c ∪ F d) ⊆ insert z R ∪
      ((((F a ∪ F b) \ R).erase z) ∪ (((F c ∪ F d) \ R).erase z)) := by
    intro v
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert,Finset.mem_sdiff]
    tauto
  have count := (Finset.card_le_card sub).trans Finset.card_union_le
  have more := Finset.card_union_le (s:=((F a ∪ F b) \ R).erase z) (t:=((F c ∪ F d) \ R).erase z)
  have hx := Finset.card_insert_le z R
  omega
end PEqualNP.Outside.L_meta_7870.Anchor
