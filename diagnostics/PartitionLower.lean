import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_177.PartitionLower

abbrev Cell := Fin 5 × Fin 4
abbrev Board := Cell → Bool
def mix {ι : Type} (x y : ι → Bool) : ι → Bool := fun i => x i != y i
def Rows (x : Board) := ∀ i : Fin 5, ∃ h : Fin 4, x (i,h) = true
variable {K : Type} [DecidableEq K]
def Left (color : Cell → K) (y : Board) := Rows y ∧ ∀ i j : Fin 5, ∀ h : Fin 4,
  color (i,h)=color (j,h) → y (i,h)=true → y (j,h)=true → i=j
def Right (color : Cell → K) (x : Board) := ∀ i j : Fin 5, ∀ h : Fin 4,
  x (i,h)=true → x (j,h)=true → color (i,h)=color (j,h)

theorem allot : ∀ (r b : Fin 5) (h : Fin 4), r ≠ b → ∃ t : Fin 4 → Fin 5,
    t h=b ∧ ∀ j : Fin 5, j≠r → ∃ k : Fin 4, t k=j := by decide +kernel

def place (color : Cell → K) (v : Board) (t : Fin 4 → Fin 5) : Board := fun z =>
  if color z = color (t z.2,z.2) then decide (z.1=t z.2) else v z

def Unique (P : Finset Cell) (color : Cell → K) :=
  ∀ i j : Fin 5, ∀ h : Fin 4, (i,h) ∈ P → (j,h) ∈ P → color (i,h)=color (j,h) → i=j
def Active (P : Finset Cell) (color : Cell → K) :=
  ∀ p ∈ P, ∃ b : Fin 5, color p ≠ color (b,p.2)

theorem bridge {color : Cell → K} {P : Finset Cell} (uniq : Unique P color)
    (active : Active P color) (v : Board) (support : ∀ z, v z=true → z ∈ P)
    (nonzero : ∃ z, v z=true) : ∃ y, Left color y ∧ Right color (mix y v) := by
  obtain ⟨⟨r,h⟩,at_r⟩ := nonzero
  obtain ⟨b,apart⟩ := active (r,h) (support _ at_r)
  have rb : r ≠ b := by rintro rfl; exact apart rfl
  obtain ⟨t,tb,others⟩ := allot r b h rb
  refine ⟨place color v t,⟨?_,?_⟩,?_⟩
  · intro j
    by_cases same : j=r
    · subst j
      exact ⟨h,by simpa [place,tb,apart] using at_r⟩
    · obtain ⟨k,tk⟩ := others j same
      exact ⟨k,by simp [place,tk]⟩
  · intro i j k ij hi hj
    by_cases a : color (i,k)=color (t k,k)
    · have b := ij.symm.trans a
      have i_eq : i=t k := by simpa [place,a] using hi
      have j_eq : j=t k := by simpa [place,b] using hj
      exact i_eq.trans j_eq.symm
    · have b : color (j,k)≠color (t k,k) := fun e => a (ij.trans e)
      exact uniq i j k (support _ (by simpa [place,a] using hi))
        (support _ (by simpa [place,b] using hj)) ij
  · intro i j k hi hj
    have same (r : Fin 5) (hr : mix (place color v t) v (r,k)=true) :
        color (r,k)=color (t k,k) := by
      by_contra no
      simpa [mix,place,no] using hr
    exact (same i hi).trans (same j hj).symm

def lift (P : Finset Cell) (a : ↥P → Bool) : Board := fun z =>
  if h : z ∈ P then a ⟨z,h⟩ else false

theorem dimension {color : Cell → K} (P : Finset Cell) (uniq : Unique P color)
    (active : Active P color) (k : Nat) (sig : Board → Fin k → Bool)
    (affine : ∀ x a b, sig (mix x (mix a b))=mix (sig x) (mix (sig a) (sig b)))
    (separates : ∀ y x, Left color y → Right color x → sig y ≠ sig x) : P.card ≤ k := by
  have inj : Function.Injective (fun a : ↥P → Bool => sig (lift P a)) := by
    intro a b eq
    funext j
    by_contra opposite
    let v := mix (lift P a) (lift P b)
    have nonzero : ∃ z, v z=true := ⟨j.val,by simpa [v,mix,lift,j.property] using opposite⟩
    have supp : ∀ z, v z=true → z ∈ P := by
      intro z yes
      by_contra no
      simpa [v,mix,lift,no] using yes
    obtain ⟨y,hL,hR⟩ := bridge uniq active v supp nonzero
    apply separates y (mix y v) hL hR
    change sig y = sig (mix y (mix (lift P a) (lift P b)))
    change sig (lift P a)=sig (lift P b) at eq
    rw [affine,eq]
    funext i
    simp [mix]
  have count := Fintype.card_le_of_injective _ inj
  have bd : 2^P.card ≤ 2^k := by simpa using count
  by_contra! h
  have p : 2^(k+1) ≤ 2^P.card := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < (2:Nat)^k := by positivity
  rw [pow_succ] at p
  omega

end PEqualNP.Outside.L_pcx_177.PartitionLower
