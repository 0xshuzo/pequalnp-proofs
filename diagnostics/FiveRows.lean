import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9806.FiveRows

abbrev Row := Fin 64
abbrev Word := Fin 32
def rowLe (r s : Row) : Bool := (r.val &&& s.val) == r.val
def wordLe (u v : Word) : Bool := (u.val &&& v.val) == u.val
def band (u : Word) : Finset Word := Finset.univ.filter fun v => wordLe u v
def wide : Finset Word := Finset.univ.filter fun u => 9 ≤ (band u).card
private theorem wideSize : wide.card = 6 := by decide +kernel
def atRow (r : Row) (i : Fin 7) : Bool :=
  if i.val = 6 then (r.val &&& 5) != 0 else (r.val &&& (![34,49,24,44,22,11] : Fin 6 → Nat) ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩) != 0
def base : Fin 7 → Row := ![0,1,2,4,8,16,32]
def ext : Fin 7 → Fin 9 → Row := ![![0,1,2,3,4,5,6,7,8],
![1,3,5,7,9,11,13,17,19],
![2,3,6,7,10,11,14,18,19],
![4,5,6,7,12,13,14,15,20],
![8,9,10,11,12,13,14,24,26],
![16,17,18,19,20,21,22,24,26],
![32,33,34,35,36,40,41,42,43]]

private theorem above : ∀ i j, rowLe (base i) (ext i j) = true := by decide +kernel
private theorem separatesBase : ∀ a b : Fin 7, a ≠ b →
    ∃ q : Fin 7, atRow (base a) q ≠ atRow (base b) q := by decide +kernel
private theorem group0 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 0 a) q ≠ atRow (ext 0 b) q := by decide +kernel
private theorem group1 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 1 a) q ≠ atRow (ext 1 b) q := by decide +kernel
private theorem group2 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 2 a) q ≠ atRow (ext 2 b) q := by decide +kernel
private theorem group3 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 3 a) q ≠ atRow (ext 3 b) q := by decide +kernel
private theorem group4 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 4 a) q ≠ atRow (ext 4 b) q := by decide +kernel
private theorem group5 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 5 a) q ≠ atRow (ext 5 b) q := by decide +kernel
private theorem group6 : ∀ a b : Fin 9, a ≠ b → ∃ q : Fin 7, atRow (ext 6 a) q ≠ atRow (ext 6 b) q := by decide +kernel

private theorem separatesExt (i : Fin 7) : ∀ a b : Fin 9, a ≠ b →
    ∃ q : Fin 7, atRow (ext i a) q ≠ atRow (ext i b) q := by
  fin_cases i <;> first | exact group0 | exact group1 | exact group2 | exact group3 | exact group4 | exact group5 | exact group6

theorem noEncoder (E : Row → Word) (D : Word → Fin 7 → Bool)
    (mono : ∀ r s, rowLe r s = true → wordLe (E r) (E s) = true)
    (reads : ∀ r q, D (E r) q = atRow r q) : False := by
  have distinct {r s : Row} (h : ∃ q, atRow r q ≠ atRow s q) : E r ≠ E s := by
    rintro eq
    obtain ⟨q,n⟩ := h
    exact n ((reads r q).symm.trans ((congrArg (fun w => D w q) eq).trans (reads s q)))
  have big (i : Fin 7) : E (base i) ∈ wide := by
    let m (j : Fin 9) : ↥(band (E (base i))) :=
      ⟨E (ext i j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, mono _ _ (above i j)⟩⟩
    have hm : Function.Injective m := by
      intro a b eq
      by_contra ne
      exact distinct (separatesExt i a b ne) (congrArg Subtype.val eq)
    have h := Fintype.card_le_of_injective m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩
  let m (i : Fin 7) : ↥wide := ⟨E (base i), big i⟩
  have hm : Function.Injective m := by
    intro a b eq
    by_contra ne
    exact distinct (separatesBase a b ne) (congrArg Subtype.val eq)
  have h := Fintype.card_le_of_injective m hm
  have impossible : 7 ≤ wide.card := by simpa using h
  rw [wideSize] at impossible
  omega

end PEqualNP.Outside.L_meta_9806.FiveRows
