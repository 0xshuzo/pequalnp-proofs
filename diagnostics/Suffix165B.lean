import PEqualNP.Defs
namespace PEqualNP.Outside.Suffix165
open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4
abbrev C := Clause V
def axPHP (m n : ℕ) (C : Clause (Fin m × Fin n)) : Bool :=
  decide (∃ i : Fin m, C = Finset.univ.image (fun j : Fin n => ((i, j), true))) ||
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ j : Fin n, i ≠ i' ∧ C = {((i, j), false), ((i', j), false)})

theorem axPHP_sound (m n : ℕ) : ∀ C, axPHP m n C = true → C ∈ PHP m n := by
  intro C h
  simp only [axPHP, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hi⟩ | ⟨i, i', j, hne, hC⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, i', j, hne, hC⟩


def col (h : Fin 4) : C := {((0,h),true), ((1,h),true), ((2,h),true), ((3,h),true)}
def c1 : C := {((0,0),false), ((4,0),false)}
def c2 : C := {((1,0),true), ((2,0),true), ((3,0),true), ((4,0),false)}
def c3 : C := {((1,0),false), ((4,0),false)}
def c4 : C := {((2,0),true), ((3,0),true), ((4,0),false)}
def c5 : C := {((2,0),false), ((4,0),false)}
def c6 : C := {((3,0),true), ((4,0),false)}
def c7 : C := {((3,0),false), ((4,0),false)}
def c8 : C := {((4,0),false)}
def c9 : C := {((0,1),false), ((4,1),false)}
def c10 : C := {((1,1),true), ((2,1),true), ((3,1),true), ((4,1),false)}
def c11 : C := {((1,1),false), ((4,1),false)}
def c12 : C := {((2,1),true), ((3,1),true), ((4,1),false)}
def c13 : C := {((2,1),false), ((4,1),false)}
def c14 : C := {((3,1),true), ((4,1),false)}
def c15 : C := {((3,1),false), ((4,1),false)}
def c16 : C := {((4,1),false)}
def c17 : C := {((0,2),false), ((4,2),false)}
def c18 : C := {((1,2),true), ((2,2),true), ((3,2),true), ((4,2),false)}
def c19 : C := {((1,2),false), ((4,2),false)}
def c20 : C := {((2,2),true), ((3,2),true), ((4,2),false)}
def c21 : C := {((2,2),false), ((4,2),false)}
def c22 : C := {((3,2),true), ((4,2),false)}
def c23 : C := {((3,2),false), ((4,2),false)}
def c24 : C := {((4,2),false)}
def c25 : C := {((0,3),false), ((4,3),false)}
def c26 : C := {((1,3),true), ((2,3),true), ((3,3),true), ((4,3),false)}
def c27 : C := {((1,3),false), ((4,3),false)}
def c28 : C := {((2,3),true), ((3,3),true), ((4,3),false)}
def c29 : C := {((2,3),false), ((4,3),false)}
def c30 : C := {((3,3),true), ((4,3),false)}
def c31 : C := {((3,3),false), ((4,3),false)}
def c32 : C := {((4,3),false)}
def c33 : C := {((4,0),true), ((4,1),true), ((4,2),true), ((4,3),true)}
def c34 : C := {((4,1),true), ((4,2),true), ((4,3),true)}
def c35 : C := {((4,2),true), ((4,3),true)}
def c36 : C := {((4,3),true)}
def c37 : C := ∅
def suffix : List C := [c37, c36, c35, c34, c33, c32, c31, c30, c29, c28, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
theorem build (π : List C) (der : IsDerivation (PHP 5 4) π) (cols : ∀ h, col h ∈ π) : IsDerivation (PHP 5 4) (suffix ++ π) := by
  let l1 := c1 :: π
  have d1 : IsDerivation (PHP 5 4) l1 := .ax der (axPHP_sound 5 4 _ (by decide +kernel))
  let l2 := c2 :: l1
  have d2 : IsDerivation (PHP 5 4) l2 := .res d1 (List.mem_cons_of_mem c1 (cols 0)) ((show c1 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l3 := c3 :: l2
  have d3 : IsDerivation (PHP 5 4) l3 := .ax d2 (axPHP_sound 5 4 _ (by decide +kernel))
  let l4 := c4 :: l3
  have d4 : IsDerivation (PHP 5 4) l4 := .res d3 (List.mem_cons_of_mem c3 ((show c2 ∈ _ :: _ from List.mem_cons_self))) ((show c3 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l5 := c5 :: l4
  have d5 : IsDerivation (PHP 5 4) l5 := .ax d4 (axPHP_sound 5 4 _ (by decide +kernel))
  let l6 := c6 :: l5
  have d6 : IsDerivation (PHP 5 4) l6 := .res d5 (List.mem_cons_of_mem c5 ((show c4 ∈ _ :: _ from List.mem_cons_self))) ((show c5 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l7 := c7 :: l6
  have d7 : IsDerivation (PHP 5 4) l7 := .ax d6 (axPHP_sound 5 4 _ (by decide +kernel))
  let l8 := c8 :: l7
  have d8 : IsDerivation (PHP 5 4) l8 := .res d7 (List.mem_cons_of_mem c7 ((show c6 ∈ _ :: _ from List.mem_cons_self))) ((show c7 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l9 := c9 :: l8
  have d9 : IsDerivation (PHP 5 4) l9 := .ax d8 (axPHP_sound 5 4 _ (by decide +kernel))
  let l10 := c10 :: l9
  have d10 : IsDerivation (PHP 5 4) l10 := .res d9 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 1)))))))))) ((show c9 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l11 := c11 :: l10
  have d11 : IsDerivation (PHP 5 4) l11 := .ax d10 (axPHP_sound 5 4 _ (by decide +kernel))
  let l12 := c12 :: l11
  have d12 : IsDerivation (PHP 5 4) l12 := .res d11 (List.mem_cons_of_mem c11 ((show c10 ∈ _ :: _ from List.mem_cons_self))) ((show c11 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l13 := c13 :: l12
  have d13 : IsDerivation (PHP 5 4) l13 := .ax d12 (axPHP_sound 5 4 _ (by decide +kernel))
  let l14 := c14 :: l13
  have d14 : IsDerivation (PHP 5 4) l14 := .res d13 (List.mem_cons_of_mem c13 ((show c12 ∈ _ :: _ from List.mem_cons_self))) ((show c13 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l15 := c15 :: l14
  have d15 : IsDerivation (PHP 5 4) l15 := .ax d14 (axPHP_sound 5 4 _ (by decide +kernel))
  let l16 := c16 :: l15
  have d16 : IsDerivation (PHP 5 4) l16 := .res d15 (List.mem_cons_of_mem c15 ((show c14 ∈ _ :: _ from List.mem_cons_self))) ((show c15 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l17 := c17 :: l16
  have d17 : IsDerivation (PHP 5 4) l17 := .ax d16 (axPHP_sound 5 4 _ (by decide +kernel))
  let l18 := c18 :: l17
  have d18 : IsDerivation (PHP 5 4) l18 := .res d17 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 2)))))))))))))))))) ((show c17 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l19 := c19 :: l18
  have d19 : IsDerivation (PHP 5 4) l19 := .ax d18 (axPHP_sound 5 4 _ (by decide +kernel))
  let l20 := c20 :: l19
  have d20 : IsDerivation (PHP 5 4) l20 := .res d19 (List.mem_cons_of_mem c19 ((show c18 ∈ _ :: _ from List.mem_cons_self))) ((show c19 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l21 := c21 :: l20
  have d21 : IsDerivation (PHP 5 4) l21 := .ax d20 (axPHP_sound 5 4 _ (by decide +kernel))
  let l22 := c22 :: l21
  have d22 : IsDerivation (PHP 5 4) l22 := .res d21 (List.mem_cons_of_mem c21 ((show c20 ∈ _ :: _ from List.mem_cons_self))) ((show c21 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l23 := c23 :: l22
  have d23 : IsDerivation (PHP 5 4) l23 := .ax d22 (axPHP_sound 5 4 _ (by decide +kernel))
  let l24 := c24 :: l23
  have d24 : IsDerivation (PHP 5 4) l24 := .res d23 (List.mem_cons_of_mem c23 ((show c22 ∈ _ :: _ from List.mem_cons_self))) ((show c23 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l25 := c25 :: l24
  have d25 : IsDerivation (PHP 5 4) l25 := .ax d24 (axPHP_sound 5 4 _ (by decide +kernel))
  let l26 := c26 :: l25
  have d26 : IsDerivation (PHP 5 4) l26 := .res d25 (List.mem_cons_of_mem c25 (List.mem_cons_of_mem c24 (List.mem_cons_of_mem c23 (List.mem_cons_of_mem c22 (List.mem_cons_of_mem c21 (List.mem_cons_of_mem c20 (List.mem_cons_of_mem c19 (List.mem_cons_of_mem c18 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 (List.mem_cons_of_mem c8 (List.mem_cons_of_mem c7 (List.mem_cons_of_mem c6 (List.mem_cons_of_mem c5 (List.mem_cons_of_mem c4 (List.mem_cons_of_mem c3 (List.mem_cons_of_mem c2 (List.mem_cons_of_mem c1 (cols 3)))))))))))))))))))))))))) ((show c25 ∈ _ :: _ from List.mem_cons_self)) ⟨(0,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l27 := c27 :: l26
  have d27 : IsDerivation (PHP 5 4) l27 := .ax d26 (axPHP_sound 5 4 _ (by decide +kernel))
  let l28 := c28 :: l27
  have d28 : IsDerivation (PHP 5 4) l28 := .res d27 (List.mem_cons_of_mem c27 ((show c26 ∈ _ :: _ from List.mem_cons_self))) ((show c27 ∈ _ :: _ from List.mem_cons_self)) ⟨(1,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l29 := c29 :: l28
  have d29 : IsDerivation (PHP 5 4) l29 := .ax d28 (axPHP_sound 5 4 _ (by decide +kernel))
  let l30 := c30 :: l29
  have d30 : IsDerivation (PHP 5 4) l30 := .res d29 (List.mem_cons_of_mem c29 ((show c28 ∈ _ :: _ from List.mem_cons_self))) ((show c29 ∈ _ :: _ from List.mem_cons_self)) ⟨(2,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l31 := c31 :: l30
  have d31 : IsDerivation (PHP 5 4) l31 := .ax d30 (axPHP_sound 5 4 _ (by decide +kernel))
  let l32 := c32 :: l31
  have d32 : IsDerivation (PHP 5 4) l32 := .res d31 (List.mem_cons_of_mem c31 ((show c30 ∈ _ :: _ from List.mem_cons_self))) ((show c31 ∈ _ :: _ from List.mem_cons_self)) ⟨(3,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l33 := c33 :: l32
  have d33 : IsDerivation (PHP 5 4) l33 := .ax d32 (axPHP_sound 5 4 _ (by decide +kernel))
  let l34 := c34 :: l33
  have d34 : IsDerivation (PHP 5 4) l34 := .res d33 ((show c33 ∈ _ :: _ from List.mem_cons_self)) (List.mem_cons_of_mem c33 (List.mem_cons_of_mem c32 (List.mem_cons_of_mem c31 (List.mem_cons_of_mem c30 (List.mem_cons_of_mem c29 (List.mem_cons_of_mem c28 (List.mem_cons_of_mem c27 (List.mem_cons_of_mem c26 (List.mem_cons_of_mem c25 (List.mem_cons_of_mem c24 (List.mem_cons_of_mem c23 (List.mem_cons_of_mem c22 (List.mem_cons_of_mem c21 (List.mem_cons_of_mem c20 (List.mem_cons_of_mem c19 (List.mem_cons_of_mem c18 (List.mem_cons_of_mem c17 (List.mem_cons_of_mem c16 (List.mem_cons_of_mem c15 (List.mem_cons_of_mem c14 (List.mem_cons_of_mem c13 (List.mem_cons_of_mem c12 (List.mem_cons_of_mem c11 (List.mem_cons_of_mem c10 (List.mem_cons_of_mem c9 ((show c8 ∈ _ :: _ from List.mem_cons_self))))))))))))))))))))))))))) ⟨(4,0), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l35 := c35 :: l34
  have d35 : IsDerivation (PHP 5 4) l35 := .res d34 ((show c34 ∈ _ :: _ from List.mem_cons_self)) (List.mem_cons_of_mem c34 (List.mem_cons_of_mem c33 (List.mem_cons_of_mem c32 (List.mem_cons_of_mem c31 (List.mem_cons_of_mem c30 (List.mem_cons_of_mem c29 (List.mem_cons_of_mem c28 (List.mem_cons_of_mem c27 (List.mem_cons_of_mem c26 (List.mem_cons_of_mem c25 (List.mem_cons_of_mem c24 (List.mem_cons_of_mem c23 (List.mem_cons_of_mem c22 (List.mem_cons_of_mem c21 (List.mem_cons_of_mem c20 (List.mem_cons_of_mem c19 (List.mem_cons_of_mem c18 (List.mem_cons_of_mem c17 ((show c16 ∈ _ :: _ from List.mem_cons_self)))))))))))))))))))) ⟨(4,1), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l36 := c36 :: l35
  have d36 : IsDerivation (PHP 5 4) l36 := .res d35 ((show c35 ∈ _ :: _ from List.mem_cons_self)) (List.mem_cons_of_mem c35 (List.mem_cons_of_mem c34 (List.mem_cons_of_mem c33 (List.mem_cons_of_mem c32 (List.mem_cons_of_mem c31 (List.mem_cons_of_mem c30 (List.mem_cons_of_mem c29 (List.mem_cons_of_mem c28 (List.mem_cons_of_mem c27 (List.mem_cons_of_mem c26 (List.mem_cons_of_mem c25 ((show c24 ∈ _ :: _ from List.mem_cons_self))))))))))))) ⟨(4,2), by decide +kernel, by decide +kernel, by decide +kernel⟩
  let l37 := c37 :: l36
  have d37 : IsDerivation (PHP 5 4) l37 := .res d36 ((show c36 ∈ _ :: _ from List.mem_cons_self)) (List.mem_cons_of_mem c36 (List.mem_cons_of_mem c35 (List.mem_cons_of_mem c34 (List.mem_cons_of_mem c33 ((show c32 ∈ _ :: _ from List.mem_cons_self)))))) ⟨(4,3), by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact d37

theorem knownMem (π t : List C) (x : C) :
    x ∈ t.filter (fun y => decide (y ∉ π)) ++ π ↔ x ∈ t ++ π := by
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

theorem knownDeriv (π t : List C) (der : IsDerivation (PHP 5 4) (t ++ π)) :
    IsDerivation (PHP 5 4) (t.filter (fun y => decide (y ∉ π)) ++ π) := by
  induction t with
  | nil => exact der
  | cons a t ih =>
    change IsDerivation _ (a :: (t ++ π)) at der
    cases der with
    | ax prev raw =>
      by_cases mem : a ∈ π
      · simpa [mem] using ih prev
      · simpa [mem] using IsDerivation.ax (ih prev) raw
    | res prev hp hn join =>
      by_cases mem : a ∈ π
      · simpa [mem] using ih prev
      · have step := IsDerivation.res (ih prev) ((knownMem π t _).2 hp) ((knownMem π t _).2 hn) join
        simpa [mem] using step

theorem transfer (π : List C) (der : IsDerivation (PHP 5 4) π) (cols : ∀h,col h ∈ π) :
    ∃proof, IsRefutation (PHP 5 4) proof ∧
      proof.length = π.length + (suffix.filter (fun y => decide (y ∉ π))).length := by
  refine ⟨_,⟨knownDeriv π suffix (build π der cols),?_⟩,?_⟩
  · apply (knownMem π suffix ∅).2
    exact List.mem_append_left _ (show (∅ : C)∈suffix from List.mem_cons_self)
  · simp [Nat.add_comm]

theorem short (π : List C) (der : IsDerivation (PHP 5 4) π) (cols : ∀h,col h ∈ π)
    (budget : π.length + (suffix.filter (fun y => decide (y ∉ π))).length ≤ 129) :
    ∃proof, IsRefutation (PHP 5 4) proof ∧ proof.length ≤ 129 := by
  obtain ⟨proof, valid, hlen⟩ := transfer π der cols
  exact ⟨proof, valid, hlen ▸ budget⟩

end PEqualNP.Outside.Suffix165
