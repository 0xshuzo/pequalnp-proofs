import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_119_aux.AffineFill

abbrev Hole := Fin 3
abbrev Row := Fin 4
abbrev Word := BitVec 4
abbrev Board := Hole → Word

def one (r : Row) : Word :=
  if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 4 else 8
def unit (w : Word) : Prop := ∃ r : Row, w = one r
instance (w : Word) : Decidable (unit w) := inferInstanceAs (Decidable (∃ r : Row, w = one r))
def occupied (x : Board) := ∀ j, unit (x j)
def safe (x : Board) := ∀ j, x j = 0 ∨ unit (x j)
def base : Board := fun _ => one 0
def single (j : Hole) (v : Word) : Board := fun k => if k = j then v else one 0
def mix (a b c : Board) : Board := fun j => a j ^^^ b j ^^^ c j
def affine (F : Board → Board) := ∀ a b c, F (mix a b c) = mix (F a) (F b) (F c)
def completion (d : Hole → Row) (x : Board) : Board :=
  fun j => if x j = 0 then one (d j) else x j

private theorem unitShift : ∀ w : Word,
    (∀ r : Row, unit (w ^^^ one r ^^^ one 0)) → w = one 0 := by decide +kernel
private theorem oneNonzero : ∀ r : Row, one r ≠ 0 := by decide +kernel
private theorem singleUnit (j : Hole) (r : Row) : occupied (single j (one r)) := by
  intro k
  by_cases e : k = j
  · exact ⟨r,by simp [single,e]⟩
  · exact ⟨0,by simp [single,e]⟩

private theorem mixedSafe : ∀ (j k : Hole) (r : Row), k ≠ j →
    ∀ i : Hole, mix (single j 0) (single k (one r)) base i = 0 ∨
      unit (mix (single j 0) (single k (one r)) base i) := by decide +kernel

private theorem baseSafe (j : Hole) : safe (single j 0) := by
  intro k
  by_cases e : k = j
  · left; simp [single,e]
  · right; exact ⟨0,by simp [single,e]⟩

private theorem join_eq (x : Board) :
    mix (single 0 (x 0)) (single 1 (x 1)) (single 2 (x 2)) = x := by
  let val : ∀ a : Word, a ^^^ one 0 ^^^ one 0 = a ∧
    one 0 ^^^ a ^^^ one 0 = a ∧ one 0 ^^^ one 0 ^^^ a = a := by decide +kernel
  funext k
  fin_cases k
  · exact (val _).1
  · exact (val _).2.1
  · exact (val _).2.2

theorem classify (F : Board → Board) (linear : affine F)
    (fixes : ∀ x : Board, occupied x → F x = x)
    (extends : ∀ x : Board, safe x → occupied (F x)) :
    ∃ d : Hole → Row, ∀ x : Board, safe x → F x = completion d x := by
  have hb : F base = base := fixes base (fun _ => ⟨0,rfl⟩)
  have noCross (j k : Hole) (ne : k ≠ j) : F (single j 0) k = one 0 := by
    apply unitShift
    intro r
    have h := extends _ (mixedSafe j k r ne) k
    rw [linear,fixes _ (singleUnit k r),hb] at h
    simpa only [mix,single,if_pos rfl,base] using h
  have make (j : Hole) := extends (single j 0) (baseSafe j) j
  change ∀ j : Hole, ∃ r : Row, F (single j 0) j = one r at make
  choose d hd using make
  refine ⟨d,fun x small => ?_⟩
  have rewriteOne (j : Hole) : F (single j (x j)) = single j (completion d x j) := by
    rcases small j with e | ⟨r,e⟩
    · have h : completion d x j = one (d j) := if_pos e
      rw [h,e]
      funext k
      by_cases eq : k = j
      · subst k
        simpa [single] using hd j
      · simpa [single,eq] using noCross j k eq
    · have nz : x j ≠ 0 := by simpa only [e] using oneNonzero r
      have h : completion d x j = x j := if_neg nz
      rw [h,e]
      exact fixes _ (singleUnit j r)
  calc
    F x = F (mix (single 0 (x 0)) (single 1 (x 1)) (single 2 (x 2))) :=
      congrArg F (join_eq x).symm
    _ = _ := linear _ _ _
    _ = _ := congrArg₂ (fun a b => mix a b (F (single 2 (x 2)))) (rewriteOne 0) (rewriteOne 1)
    _ = _ := congrArg (mix (single 0 (completion d x 0)) (single 1 (completion d x 1))) (rewriteOne 2)
    _ = completion d x := join_eq (completion d x)

end PEqualNP.Outside.L_pcx_119_aux.AffineFill
