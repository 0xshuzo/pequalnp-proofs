import PEqualNP.Defs

namespace PEqualNP.Outside.Switch9740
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

abbrev I := Fin 5
abbrev Sample := Option I

def rise (v : Sample → Bool) : Finset I :=
  Finset.univ.filter (fun i => v none = false ∧ v (some i) = true)

def gate (op : Bool) (a b : Bool) : Bool := if op then a || b else a && b

theorem link (op : Bool) (a b : Sample → Bool) :
    let O := rise (fun e => gate op (a e) (b e))
    O ⊆ rise a ∨ O ⊆ rise b ∨ op = true ∧ O ⊆ rise a ∪ rise b := by
  dsimp only
  cases op with
  | false =>
    by_cases ha : a none = false
    · left
      intro i hi
      obtain ⟨_,h⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,(show a (some i)=true ∧ b (some i)=true from by simpa [gate] using h).1⟩
    · right; left
      intro i hi
      obtain ⟨z,h⟩ := (Finset.mem_filter.mp hi).2
      have hb : b none=false := by cases e : a none <;> simp_all [gate]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,(show a (some i)=true ∧ b (some i)=true from by simpa [gate] using h).2⟩
  | true =>
    right; right; refine ⟨rfl,?_⟩
    intro i hi
    obtain ⟨z,h⟩ := (Finset.mem_filter.mp hi).2
    have zz : a none=false ∧ b none=false := by simpa [gate] using z
    have hh : a (some i)=true ∨ b (some i)=true := by simpa [gate] using h
    rcases hh with l|r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zz.1,l⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zz.2,r⟩)

structure Tape where
  size : Nat
  left : Nat → Nat
  right : Nat → Nat
  op : Nat → Bool
  output : Nat
  below : ∀ w, 6 ≤ w → w < 6+size → left w < w ∧ right w < w

def paid (C : Tape) (dual : Bool) : Finset Nat :=
  (Finset.Ico 6 (6+C.size)).filter
    (fun w => (C.op w != dual) = true ∧ C.left w ≠ 0 ∧ C.right w ≠ 0)

theorem four (C : Tape) (dual : Bool) (v : Nat → Sample → Bool)
    (small : ∀ w, w<6 ∨ 6+C.size≤w → (rise (v w)).card≤1)
    (ctrl : ∀ e, v 0 e=true)
    (step : ∀ w, 6≤w → w<6+C.size → ∀ e,
      v w e = gate (C.op w != dual) (v (C.left w) e) (v (C.right w) e))
    (hit : rise (v C.output)=Finset.univ) : 4 ≤ (paid C dual).card := by
  have adm : Admission (fun w => rise (v w)) (paid C dual) := by
    intro w
    by_cases h : w<6 ∨ 6+C.size≤w
    · exact Or.inl (small w h)
    have lo : 6≤w := by omega
    have hi : w<6+C.size := by omega
    have back := C.below w lo hi
    have eq : v w = (fun e => gate (C.op w != dual) (v (C.left w) e) (v (C.right w) e)) :=
      funext (step w lo hi)
    have partial := link (C.op w != dual) (v (C.left w)) (v (C.right w))
    rw [← eq] at partial
    rcases partial with h|h|⟨hop,h⟩
    · exact Or.inr (Or.inl ⟨_,back.1,h⟩)
    · exact Or.inr (Or.inl ⟨_,back.2,h⟩)
    · by_cases hr : C.left w=0 ∨ C.right w=0
      · left
        have val : v w none=true := by
          rw [step w lo hi none,hop]
          rcases hr with h|h <;> simp [gate,h,ctrl]
        simp [rise,val]
      · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,
            hop,fun h => hr (Or.inl h),fun h => hr (Or.inr h)⟩,_,back.1,_,back.2,h⟩)
  have h := many _ _ adm (0:I) {C.output} (C.output+1) (by simp)
  have bound : 5 ≤ (paid C dual).card+1 := by simpa [hit] using h
  omega

theorem nine (C : Tape) (a : 4 ≤ (paid C false).card) (b : 4 ≤ (paid C true).card)
    (reader : ∃ w ∈ Finset.Ico 6 (6+C.size), C.left w=0 ∨ C.right w=0) : 9 ≤ C.size := by
  classical
  obtain ⟨w,hw,hc⟩ := reader
  have disj : Disjoint (paid C false) (paid C true) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h1 h2
    have p := (Finset.mem_filter.mp h1).2.1
    have q := (Finset.mem_filter.mp h2).2.1
    cases C.op z <;> simp_all
  have no : w ∉ paid C false ∪ paid C true := by
    intro zin
    rcases Finset.mem_union.mp zin with z|z <;>
      have h := (Finset.mem_filter.mp z).2.2 <;> rcases hc with hh|hh <;> simp_all
  have sub : insert w (paid C false ∪ paid C true) ⊆ Finset.Ico 6 (6+C.size) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|u
    · exact hw
    rcases Finset.mem_union.mp u with p|p <;> exact (Finset.mem_filter.mp p).1
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem no, Finset.card_union_of_disjoint disj, Nat.card_Ico] at bound
  omega
end PEqualNP.Outside.Switch9740
