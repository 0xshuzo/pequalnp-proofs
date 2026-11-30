import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Toggle

open scoped BigOperators

section
variable {E : Type*} [DecidableEq E]

def flip (e : E) (x : Finset E) : Finset E :=
  if e ∈ x then x.erase e else insert e x

theorem flip_twice (e : E) (x : Finset E) : flip e (flip e x) = x := by
  by_cases h : e ∈ x
  · simp [flip, h]
  · simp [flip, h]

def move (F : Finset (Finset E)) (e : E) (x : {M // M ∈ F}) : {M // M ∈ F} :=
  if h : flip e x.val ∈ F then ⟨flip e x.val, h⟩ else x

theorem move_twice (F : Finset (Finset E)) (e : E) (x : {M // M ∈ F}) :
    move F e (move F e x) = x := by
  by_cases h : flip e x.val ∈ F
  · apply Subtype.ext
    have h' : flip e (flip e x.val) ∈ F := by simpa only [flip_twice] using x.property
    simp [move, h, h', flip_twice]
  · simp [move, h]

def step (F : Finset (Finset E)) (slot : Option E) (x : {M // M ∈ F}) : {M // M ∈ F} :=
  match slot with
  | none => x
  | some e => move F e x

theorem step_twice (F : Finset (Finset E)) (slot : Option E) (x : {M // M ∈ F}) :
    step F slot (step F slot x) = x := by
  cases slot with
  | none => rfl
  | some e => exact move_twice F e x

def shuffle (F : Finset (Finset E)) (rows : List (Option E)) :
    Equiv.Perm {M // M ∈ F} :=
  match rows with
  | [] => Equiv.refl _
  | e :: t =>
    (⟨step F e, step F e, step_twice F e, step_twice F e⟩ :
        Equiv.Perm {M // M ∈ F}).trans (shuffle F t)

theorem shuffle_cons (F : Finset (Finset E)) (e : Option E)
    (t : List (Option E)) (x : {M // M ∈ F}) :
    shuffle F (e :: t) x = shuffle F t (step F e x) := rfl

def destinationEquiv (F : Finset (Finset E)) {T : Type*} (decode : T → List (Option E))
    (y : {M // M ∈ F}) :
    {p : {M // M ∈ F} × T // shuffle F (decode p.2) p.1 = y} ≃ T where
  toFun p := p.val.2
  invFun t := ⟨⟨(shuffle F (decode t)).symm y,t⟩, Equiv.apply_symm_apply _ y⟩
  left_inv := by
    rintro ⟨⟨x,t⟩,hh⟩
    apply Subtype.ext
    change ((shuffle F (decode t)).symm y,t) = (x,t)
    have e : (shuffle F (decode t)).symm y = x := (Equiv.symm_apply_eq _).2 hh.symm
    rw [e]
  right_inv := fun _ => rfl

theorem stationary_bits (F : Finset (Finset E)) (L : Nat)
    (decode : (Fin L → Bool) → List (Option E)) (y : {M // M ∈ F}) :
    Nat.card {p : {M // M ∈ F} × (Fin L → Bool) // shuffle F (decode p.2) p.1 = y}
      = 2^L := by
  rw [Nat.card_congr (destinationEquiv F decode y)]
  simp

end

end PEqualNP.Outside.L_meta_32577.Toggle
