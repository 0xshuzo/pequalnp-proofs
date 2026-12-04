import PEqualNP.Defs

namespace PEqualNP.Outside.Cover137050
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def Covered (touch : E → V → Prop) (s : Finset E) (r : Finset V) : Prop :=
  ∀ e ∈ s, ∃ v ∈ r, touch e v

theorem larger {touch : E → V → Prop} {s t : Finset E} {r q : Finset V}
    (small : s ⊆ t) (large : r ⊆ q) (h : Covered touch t r) : Covered touch s q := by
  intro e he
  obtain ⟨v,hv,ht⟩ := h e (small he)
  exact ⟨v,large hv,ht⟩

def Admissible (touch : E → V → Prop) (F : ℕ → Finset E) (O : Finset ℕ) : Prop :=
  ∀ w, (∃ v, Covered touch (F w) {v}) ∨
    (∃ a < w, F w ⊆ F a) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, F w ⊆ F a ∪ F b)

theorem coverBound (touch : E → V → Prop) (F : ℕ → Finset E) (O : Finset ℕ)
    (ok : Admissible touch F O) (root : ℕ) :
    ∃ s : Finset V, s.card ≤ O.card+1 ∧ Covered touch (F root) s := by
  classical
  have step (n : ℕ) : ∃ R : Finset V, R.card ≤ (O.filter (· < n)).card ∧
      ∀ i < n, ∃ v, Covered touch (F i) (insert v R) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨R,hR,prior⟩ := ih
      have weaken : (O.filter (· < n)).card ≤ (O.filter (· < n + 1)).card :=
        Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩)
      have keep (h : ∃ v, Covered touch (F n) (insert v R)) :
          ∃ R' : Finset V, R'.card ≤ (O.filter (· < n+1)).card ∧
          ∀ i < n+1, ∃ v, Covered touch (F i) (insert v R') := by
        refine ⟨R,hR.trans weaken,?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · exact prior _ lt
        · exact h
      rcases ok n with ⟨v,h⟩|⟨a,ha,sub⟩|⟨hn,a,ha,b,hb,sub⟩
      · exact keep ⟨v,larger (Finset.Subset.refl _) (by simp) h⟩
      · obtain ⟨v,h⟩ := prior a ha
        exact keep ⟨v,larger sub (Finset.Subset.refl _) h⟩
      · obtain ⟨v,hv⟩ := prior a ha
        obtain ⟨w,hw⟩ := prior b hb
        have eq : O.filter (· < n+1) = insert n (O.filter (· < n)) := by
          ext k
          simp only [Finset.mem_filter,Finset.mem_insert]
          constructor
          · rintro ⟨mem,lt⟩
            by_cases kn : k=n
            · exact Or.inl kn
            · exact Or.inr ⟨mem,by omega⟩
          · rintro (rfl|⟨mem,lt⟩)
            · exact ⟨hn,by omega⟩
            · exact ⟨mem,by omega⟩
        have inc : (O.filter (· < n+1)).card = (O.filter (· < n)).card+1 := by rw [eq]; simp
        refine ⟨insert v R,(Finset.card_insert_le ..).trans (by omega),?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · obtain ⟨p,hp⟩ := prior i lt
          exact ⟨p,larger (Finset.Subset.refl _) (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl|h
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)) hp⟩
        · refine ⟨w,?_⟩
          intro e he
          rcases Finset.mem_union.mp (sub he) with eh|eh
          · obtain ⟨p,hp,ht⟩ := hv e eh
            exact ⟨p,Finset.mem_insert_of_mem hp,ht⟩
          · obtain ⟨p,hp,ht⟩ := hw e eh
            refine ⟨p,?_,ht⟩
            rcases Finset.mem_insert.mp hp with rfl|mem
            · simp
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem)
  obtain ⟨s,hs,h⟩ := step (root+1)
  obtain ⟨v,hv⟩ := h root (by omega)
  have hsize := hs.trans (Finset.card_filter_le ..)
  exact ⟨insert v s,(Finset.card_insert_le ..).trans (by omega),hv⟩

abbrev Pin := Fin 10
abbrev Flag := Fin 15
def edges : Flag → Pin × Pin :=
  ![(0,4),(0,8),(1,3),(1,9),(2,5),(2,9),(3,6),(3,8),(4,7),(4,9),(5,8),(5,9),(6,7),(6,8),(7,9)]
def touch (e : Flag) (v : Pin) := (edges e).1=v ∨ (edges e).2=v
instance (e : Flag) (v : Pin) : Decidable (touch e v) := by unfold touch;infer_instance
def covers6 (s : Finset Pin) := decide (∀ e : Flag, (edges e).1∈s ∨ (edges e).2∈s)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem six : ∀ s ∈ ((Finset.univ : Finset Pin).powerset), covers6 s=true → 6 ≤ s.card := by
  decide +kernel

theorem five (F : ℕ → Finset Flag) (O : Finset ℕ) (root : ℕ)
    (all : F root = Finset.univ) (ok : Admissible touch F O) : 5 ≤ O.card := by
  obtain ⟨s,hs,h⟩ := coverBound touch F O ok root
  have hit : covers6 s=true := by
    apply decide_eq_true
    intro e
    obtain ⟨v,hv,side⟩ := h e (by rw [all];exact Finset.mem_univ _)
    rcases side with eq|eq
    · exact Or.inl (eq.symm ▸ hv)
    · exact Or.inr (eq.symm ▸ hv)
  have bound := six s (by simp) hit
  omega

end PEqualNP.Outside.Cover137050
