import PEqualNP.Defs
namespace SixModels
abbrev R := Fin 5
abbrev H := Fin 4
abbrev V := R×H

def kept (i j : R) (h : H) : Bool :=
  decide (i ≠ j) && !(h == 0 && ((i == 0 && j == 1) || (i == 1 && j == 0)))
def Model (s : V → Bool) : Prop :=
  (∀ i : R, ∃ h : H, s (i,h)=true) ∧
  (∀ i j h, kept i j h=true → s (i,h)=true → s (j,h)=false)
def fit (f : R → H) := ∀ i j h, kept i j h=true → f i=h → f j≠h
instance (f : R→H) : Decidable (fit f) := by unfold fit; infer_instance

def boards : List Nat := [541201,295441,533521,164881,272401,149521]
def bit (w : Nat) (v : V) := w.testBit (4*v.1.val+v.2.val)
def rowReport (f : R→H) : Bool := boards.any fun w =>
  (List.finRange 5).all fun i => (List.finRange 4).all fun h => bit w (i,h) == decide (f i=h)
def extraReport (f : R→H) : Bool := (List.finRange 5).all fun i =>
  (List.finRange 4).all fun h => f i == h || (List.finRange 5).any fun j =>
    kept i j h && f j == h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem tables : ∀ f : R→H, fit f → rowReport f=true ∧ extraReport f=true := by decide +kernel

theorem concrete (w : Nat) (hw : w∈boards) : Model (bit w) := by
  have H : boards.all (fun w => decide (∀ i : R, ∃h : H, bit w (i,h)=true) &&
    decide (∀ i j h, kept i j h=true → bit w (i,h)=true → bit w (j,h)=false))=true := by decide +kernel
  simpa [Model] using List.all_eq_true.mp H w hw

theorem classification (s : V→Bool) : Model s ↔ ∃ w∈boards, s=bit w := by
  constructor
  · intro hm
    choose f hf using hm.1
    have comp : fit f := by
      intro i j h keep fi fj
      have a : s (i,h)=true := fi ▸ hf i
      have b : s (j,h)=true := fj ▸ hf j
      rw [hm.2 i j h keep a] at b
      contradiction
    obtain ⟨tab,extra⟩ := tables f comp
    obtain ⟨w, hw, same⟩ := List.any_eq_true.mp tab
    refine ⟨w,hw,?_⟩
    funext z
    obtain ⟨i,h⟩ := z
    have e := List.all_eq_true.mp (List.all_eq_true.mp same i (by simp)) h (by simp)
    have b : bit w (i,h)=decide (f i=h) := by simpa using e
    by_cases v : f i=h
    · simpa [b,v] using (v ▸ hf i : s (i,h)=true)
    · have info := List.all_eq_true.mp (List.all_eq_true.mp extra i (by simp)) h (by simp)
      have found : (List.finRange 5).any (fun j => kept i j h && f j == h)=true := by
        simpa [v] using info
      obtain ⟨j,_,hj⟩ := List.any_eq_true.mp found
      have pair : kept i j h=true ∧ f j=h := by simpa using hj
      obtain ⟨keep, fj⟩ := pair
      have b' : f j=h := fj
      have opposite : s (j,h)=true := b' ▸ hf j
      have no : s (i,h)=false := by
        cases hh : s (i,h) with
        | false => rfl
        | true => rw [hm.2 i j h keep hh] at opposite; contradiction
      simpa [b,v] using no
  · rintro ⟨w,hw,rfl⟩
    exact concrete w hw

theorem coreUnits {s : V→Bool} (hm : Model s) : s (0,0)=true ∧ s (1,0)=true := by
  obtain ⟨w,hw,rfl⟩ := (classification s).mp hm
  have data : boards.all (fun v => bit v (0,0) && bit v (1,0))=true := by decide +kernel
  simpa using List.all_eq_true.mp data w hw
end SixModels
