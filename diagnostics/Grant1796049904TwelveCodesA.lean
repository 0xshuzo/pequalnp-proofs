import PEqualNP.Defs
namespace Grant1796049904.Capacity
def low (r : Fin 16) := r.val % 4 == 3
def high (r : Fin 16) := r.val / 4 == 3
def exposed (skip : Fin 4) (r : Fin 16) : Nat := r.val &&& (15 ^^^ (1 <<< skip.val))
def one (skip : Fin 4) : Nat :=
  (Finset.univ.image (fun r : Fin 16 => (exposed skip r, low r, high r))).card
def noneShared (skip : Fin 4) (s t : Bool) : Nat :=
  (Finset.univ.image (fun r : Fin 16 => (exposed skip r, ((low r != s) && (high r != t))))).card

theorem two_inside (skip : Fin 4) : one skip ≤ 12 := by fin_cases skip <;> decide +kernel
theorem three_inside_last_only (skip : Fin 4) (s t : Bool) : noneShared skip s t ≤ 11 := by
  fin_cases skip <;> cases s <;> cases t <;> decide +kernel

theorem biased (f : Fin 16 → Fin 8) :
    (Finset.univ.image (fun r : Fin 16 => (low r,f r))).card ≤ 12 := by
  classical
  let rare := Finset.univ.filter (fun r : Fin 16 => low r)
  let targets := Finset.univ.image (fun j : Fin 8 => (false,j))
  let g := fun r : Fin 16 => (low r,f r)
  have four : rare.card = 4 := by
    change ((Finset.univ : Finset (Fin 16)).filter (fun r => low r)).card = 4
    decide +kernel
  have eight : targets.card ≤ 8 := by
    calc
      targets.card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
      _ = 8 := by decide
  have incl : Finset.univ.image g ⊆ rare.image g ∪ targets := by
    intro v mem
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp mem
    cases h : low r with
    | false =>
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨f r,Finset.mem_univ _,by simp [g,h]⟩
    | true =>
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have h1 := Finset.card_le_card incl
  have h2 := Finset.card_union_le (rare.image g) targets
  have h3 : (rare.image g).card ≤ rare.card := Finset.card_image_le
  change (Finset.univ.image g).card ≤ 12
  omega
end Grant1796049904.Capacity
