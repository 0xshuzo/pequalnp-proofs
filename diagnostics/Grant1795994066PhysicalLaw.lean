import PEqualNP.Defs

namespace UnionLaw
open Finset

/-- Counts on an upper-triangular table uniquely determine a boolean
decoder. Repeated occurrences of a signature do not affect the argument. -/
theorem unique {n : Nat} {J : Type*} [Fintype J] (join : Fin n → J → Fin n)
    (above : ∀ a b, a ≤ join a b) (diagonal : ∀ a, ∃ b, join a b = a)
    (D E : Fin n → Bool)
    (same : ∀ a, (univ.filter fun b => D (join a b) = true).card =
                  (univ.filter fun b => E (join a b) = true).card) :
    D = E := by
  classical
  funext a
  induction score : n-a.val using Nat.strong_induction_on generalizing a with
  | ind v ih =>
    have higher (c : Fin n) (hc : a < c) : D c = E c := by
      have cv := c.isLt
      have av : a.val < c.val := hc
      have sm : n-c.val < v := by omega
      exact ih _ sm c rfl
    obtain ⟨zero,base⟩ := diagonal a
    have force (P Q : Fin n → Bool) (hP : P a = false) (hQ : Q a = true)
        (other : ∀ c, a < c → P c = Q c) :
        (univ.filter fun b => P (join a b) = true).card <
          (univ.filter fun b => Q (join a b) = true).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro x hx
        obtain ⟨_,yes⟩ := mem_filter.mp hx
        have yn : join a x ≠ a := by
          intro eq
          simp [eq,hP] at yes
        have gt : a < join a x := lt_of_le_of_ne (above a x) (Ne.symm yn)
        exact mem_filter.mpr ⟨mem_univ _,(other _ gt).symm.trans yes⟩
      · intro eq
        have zr : zero ∈ univ.filter (fun b => Q (join a b) = true) :=
          mem_filter.mpr ⟨mem_univ _,by simpa [base] using hQ⟩
        rw [← eq] at zr
        simpa [base,hP] using (mem_filter.mp zr).2
    cases p : D a <;> cases q : E a
    · rfl
    · exact False.elim ((Nat.ne_of_lt (force D E p q higher)) (same a))
    · exact False.elim ((Nat.ne_of_lt (force E D q p (fun c z => (higher c z).symm))) (same a).symm)
    · rfl
end UnionLaw

namespace UnionBoard
open Finset
abbrev V := Fin 64
def combine (a b : V) : V := ⟨(a.val ||| b.val) % 64, Nat.mod_lt _ (by decide)⟩
def bits (r : V) := (univ : Finset (Fin 6)).filter fun i => r.val.testBit i.val
def dot (a b : V) := ((bits a ∩ bits b).card % 2 == 1)
def parity (a : V) := ((bits a).card % 2 == 1)
def wt (h : V → Bool) := (univ.filter fun j => h j = true).card
theorem above : ∀ x y : V, x ≤ combine x y := by decide +kernel
theorem ident : ∀ x : V, combine x 0 = x := by decide +kernel
theorem ceiling : ∀ x : V, combine 63 x = 63 := by decide +kernel
def rowOK (a : V) := wt (dot a) = (if a=0 then 0 else 32) ∧
  wt (fun b => parity (combine a b)) = (if a=63 then 0 else 32)
instance (a : V) : Decidable (rowOK a) := by unfold rowOK; infer_instance
private theorem r0 : rowOK 0 := by decide +kernel
private theorem r1 : rowOK 1 := by decide +kernel
private theorem r2 : rowOK 2 := by decide +kernel
private theorem r3 : rowOK 3 := by decide +kernel
private theorem r4 : rowOK 4 := by decide +kernel
private theorem r5 : rowOK 5 := by decide +kernel
private theorem r6 : rowOK 6 := by decide +kernel
private theorem r7 : rowOK 7 := by decide +kernel
private theorem r8 : rowOK 8 := by decide +kernel
private theorem r9 : rowOK 9 := by decide +kernel
private theorem r10 : rowOK 10 := by decide +kernel
private theorem r11 : rowOK 11 := by decide +kernel
private theorem r12 : rowOK 12 := by decide +kernel
private theorem r13 : rowOK 13 := by decide +kernel
private theorem r14 : rowOK 14 := by decide +kernel
private theorem r15 : rowOK 15 := by decide +kernel
private theorem r16 : rowOK 16 := by decide +kernel
private theorem r17 : rowOK 17 := by decide +kernel
private theorem r18 : rowOK 18 := by decide +kernel
private theorem r19 : rowOK 19 := by decide +kernel
private theorem r20 : rowOK 20 := by decide +kernel
private theorem r21 : rowOK 21 := by decide +kernel
private theorem r22 : rowOK 22 := by decide +kernel
private theorem r23 : rowOK 23 := by decide +kernel
private theorem r24 : rowOK 24 := by decide +kernel
private theorem r25 : rowOK 25 := by decide +kernel
private theorem r26 : rowOK 26 := by decide +kernel
private theorem r27 : rowOK 27 := by decide +kernel
private theorem r28 : rowOK 28 := by decide +kernel
private theorem r29 : rowOK 29 := by decide +kernel
private theorem r30 : rowOK 30 := by decide +kernel
private theorem r31 : rowOK 31 := by decide +kernel
private theorem r32 : rowOK 32 := by decide +kernel
private theorem r33 : rowOK 33 := by decide +kernel
private theorem r34 : rowOK 34 := by decide +kernel
private theorem r35 : rowOK 35 := by decide +kernel
private theorem r36 : rowOK 36 := by decide +kernel
private theorem r37 : rowOK 37 := by decide +kernel
private theorem r38 : rowOK 38 := by decide +kernel
private theorem r39 : rowOK 39 := by decide +kernel
private theorem r40 : rowOK 40 := by decide +kernel
private theorem r41 : rowOK 41 := by decide +kernel
private theorem r42 : rowOK 42 := by decide +kernel
private theorem r43 : rowOK 43 := by decide +kernel
private theorem r44 : rowOK 44 := by decide +kernel
private theorem r45 : rowOK 45 := by decide +kernel
private theorem r46 : rowOK 46 := by decide +kernel
private theorem r47 : rowOK 47 := by decide +kernel
private theorem r48 : rowOK 48 := by decide +kernel
private theorem r49 : rowOK 49 := by decide +kernel
private theorem r50 : rowOK 50 := by decide +kernel
private theorem r51 : rowOK 51 := by decide +kernel
private theorem r52 : rowOK 52 := by decide +kernel
private theorem r53 : rowOK 53 := by decide +kernel
private theorem r54 : rowOK 54 := by decide +kernel
private theorem r55 : rowOK 55 := by decide +kernel
private theorem r56 : rowOK 56 := by decide +kernel
private theorem r57 : rowOK 57 := by decide +kernel
private theorem r58 : rowOK 58 := by decide +kernel
private theorem r59 : rowOK 59 := by decide +kernel
private theorem r60 : rowOK 60 := by decide +kernel
private theorem r61 : rowOK 61 := by decide +kernel
private theorem r62 : rowOK 62 := by decide +kernel
private theorem r63 : rowOK 63 := by decide +kernel
theorem rows (a : V) : rowOK a := by
  fin_cases a
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact r42
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact r52
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63

lemma reweight (e : V ≃ V) (f : V → Bool) : wt (fun b => f (e b)) = wt f := by
  classical
  unfold wt
  have img : ((univ : Finset V).filter (fun b => f (e b) = true)).image e =
      univ.filter (fun b => f b = true) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b,h,rfl⟩
      exact h
    · intro h
      exact ⟨e.symm z,by simpa using h,by simp⟩
  rw [← img,card_image_of_injective _ e.injective]

theorem classifies (row col : V ≃ V) (D : V → Bool)
    (rep : ∀ x y, D (combine (row x) (col y)) = dot x y) :
    D = parity := by
  classical
  have weights (x : V) : wt (fun b => D (combine (row x) b)) = (if x=0 then 0 else 32) := by
    rw [← reweight col (fun b => D (combine (row x) b))]
    change wt (fun b => D (combine (row x) (col b))) = _
    simp only [rep]
    exact (rows x).1
  let top : V := row.symm 63
  have c : row top = 63 := by simp [top]
  have topzero : top = 0 := by
    by_contra nz
    have k := weights top
    rw [c,if_neg nz] at k
    simp only [ceiling] at k
    cases h : D 63 <;> simp [wt,h] at k
  apply UnionLaw.unique combine above (fun a => ⟨0,ident a⟩)
  intro z
  change wt (fun b => D (combine z b)) = wt (fun b => parity (combine z b))
  have hz := weights (row.symm z)
  rw [row.apply_symm_apply] at hz
  rw [hz,(rows z).2]
  have iff : row.symm z = 0 ↔ z = 63 := by
    rw [← topzero]
    change row.symm z = row.symm 63 ↔ z = 63
    exact row.symm.injective.eq_iff
  by_cases h : z=63
  · rw [if_pos h,if_pos (iff.mpr h)]
  · rw [if_neg h,if_neg (fun p => h (iff.mp p))]
end UnionBoard
