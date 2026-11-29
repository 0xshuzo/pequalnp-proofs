import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.UnitRaws
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
def bits (word : Nat) (z : V) := word.testBit (4*z.1.val+z.2.val)
def pigeon (p : Fin 5) : C := Finset.univ.image (fun h : Fin 4 => ((p,h),true))
def coll (p q : Fin 5) (h : Fin 4) : C := {((p,h),false),((q,h),false)}
def fails (s : V → Bool) (A : C) := ∀ l∈A,s l.1≠l.2
def ax : Fin 45 → C
  | 0 => pigeon 0
  | 1 => pigeon 1
  | 2 => pigeon 2
  | 3 => pigeon 3
  | 4 => pigeon 4
  | 5 => coll 0 1 0
  | 6 => coll 0 2 0
  | 7 => coll 0 3 0
  | 8 => coll 0 4 0
  | 9 => coll 1 2 0
  | 10 => coll 1 3 0
  | 11 => coll 1 4 0
  | 12 => coll 2 3 0
  | 13 => coll 2 4 0
  | 14 => coll 3 4 0
  | 15 => coll 0 1 1
  | 16 => coll 0 2 1
  | 17 => coll 0 3 1
  | 18 => coll 0 4 1
  | 19 => coll 1 2 1
  | 20 => coll 1 3 1
  | 21 => coll 1 4 1
  | 22 => coll 2 3 1
  | 23 => coll 2 4 1
  | 24 => coll 3 4 1
  | 25 => coll 0 1 2
  | 26 => coll 0 2 2
  | 27 => coll 0 3 2
  | 28 => coll 0 4 2
  | 29 => coll 1 2 2
  | 30 => coll 1 3 2
  | 31 => coll 1 4 2
  | 32 => coll 2 3 2
  | 33 => coll 2 4 2
  | 34 => coll 3 4 2
  | 35 => coll 0 1 3
  | 36 => coll 0 2 3
  | 37 => coll 0 3 3
  | 38 => coll 0 4 3
  | 39 => coll 1 2 3
  | 40 => coll 1 3 3
  | 41 => coll 1 4 3
  | 42 => coll 2 3 3
  | 43 => coll 2 4 3
  | 44 => coll 3 4 3
def key : Fin 26 → Fin 45
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 19
  | 9 => 20
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 29
  | 15 => 30
  | 16 => 31
  | 17 => 32
  | 18 => 33
  | 19 => 34
  | 20 => 39
  | 21 => 40
  | 22 => 41
  | 23 => 42
  | 24 => 43
  | 25 => 44
def word : Fin 26 → Nat
  | 0 => 541185
  | 1 => 540705
  | 2 => 525345
  | 3 => 33825
  | 4 => 541201
  | 5 => 540961
  | 6 => 529441
  | 7 => 99361
  | 8 => 541217
  | 9 => 533537
  | 10 => 164897
  | 11 => 533057
  | 12 => 164417
  | 13 => 141377
  | 14 => 533569
  | 15 => 541249
  | 16 => 295489
  | 17 => 541729
  | 18 => 295969
  | 19 => 280609
  | 20 => 272513
  | 21 => 295553
  | 22 => 541313
  | 23 => 296993
  | 24 => 542753
  | 25 => 558113

theorem rowsListed : ∀ p : Fin 5, ∃ i : Fin 45, ax i=pigeon p := by
  intro p; fin_cases p <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩
theorem colsListed : ∀ (p q : Fin 5) (h : Fin 4), p≠q → ∃ i : Fin 45, ax i=coll p q h := by
  intro p q h ne
  fin_cases p <;> fin_cases q <;> first | exact False.elim (ne rfl) | (fin_cases h <;> decide +kernel)
theorem listed {A : C} (raw : A ∈ PHP 5 4) : ∃ i : Fin 45, ax i=A := by
  rcases raw with ⟨p,rfl⟩ | ⟨p,q,h,ne,rfl⟩
  · exact rowsListed p
  · exact colsListed p q h ne

def misses (w : Nat) (A : C) := decide (∀ l : V × Bool, l∈A → bits w l.1≠l.2)
theorem misses_iff {w : Nat} {A : C} : misses w A=true ↔ fails (bits w) A := by
  simp [misses,fails]

theorem one (i : Fin 26) : bits (word i) (0,0)=true := by fin_cases i <;> decide +kernel
theorem unique (i : Fin 26) (j : Fin 45) (h : misses (word i) (ax j)=true) : j=key i := by
  have checked : ∀ (k : Fin 26), (List.finRange 45).all
      (fun j => !(misses (word k) (ax j)) || j==key k)=true := by
    intro k; fin_cases k <;> decide +kernel
  have q := (List.all_eq_true.mp (checked i)) j (by simp)
  simpa [h] using q
theorem labels : Function.Injective (fun i : Fin 26 => ax (key i)) := by
  intro a b
  have checked : ∀ i : Fin 26, (List.finRange 26).all
      (fun j=> decide (ax (key i) ≠ ax (key j)) || i==j)=true := by
    intro i; fin_cases i <;> decide +kernel
  intro e
  have q := (List.all_eq_true.mp (checked a)) b (by simp)
  simpa [e] using q

theorem backing {π : List C} {s : V→Bool} {A : C}
    (d : IsDerivation (PHP 5 4) π) (mem : A∈π) (bad : fails s A) :
    ∃ B∈π,B∈PHP 5 4 ∧ fails s B := by
  induction d generalizing A with
  | nil => simp at mem
  | @ax l C pre raw ih =>
    rcases List.mem_cons.mp mem with eq|old
    · subst A; exact ⟨C,by simp,raw,bad⟩
    · obtain ⟨B,b,f,k⟩ := ih old bad
      exact ⟨B,List.mem_cons_of_mem _ b,f,k⟩
  | @res l C D R pre mc md rule ih =>
    have prev : ∃ B∈l,B∈PHP 5 4 ∧ fails s B := by
      rcases List.mem_cons.mp mem with eq|old
      · subst A
        obtain ⟨v,_,_,e⟩ := rule
        cases hv : s v with
        | false =>
          apply ih mc
          intro t ht
          by_cases pos : t=(v,true)
          · subst t; simp [hv]
          · exact bad t (by rw [e];exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨pos,ht⟩))
        | true =>
          apply ih md
          intro t ht
          by_cases neg : t=(v,false)
          · subst t; simp [hv]
          · exact bad t (by rw [e];exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨neg,ht⟩))
      · exact ih old bad
    obtain ⟨B,b,f,k⟩ := prev
    exact ⟨B,List.mem_cons_of_mem _ b,f,k⟩

theorem protected26 {π : List C} (d : IsDerivation (PHP 5 4) π)
    (unit : ({(((0,0) : V),false)} : C)∈π) :
    ∀ i : Fin 26, ax (key i)∈π := by
  intro i
  have fail : fails (bits (word i)) ({(((0,0) : V),false)} : C) := by
    intro t mem
    obtain rfl := Finset.mem_singleton.mp mem
    simpa using one i
  obtain ⟨B,mem,raw,bad⟩ := backing d unit fail
  obtain ⟨j,rfl⟩ := listed raw
  rw [← unique i j (misses_iff.mpr bad)]
  exact mem
end PEqualNP.Outside.L_pcx_166.UnitRaws
