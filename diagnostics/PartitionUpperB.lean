import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_177.PartitionUpper

abbrev Cell := Fin 5 × Fin 4
abbrev Board := Cell → Bool
def mix {ι : Type} (x y : ι → Bool) : ι → Bool := fun i => x i != y i
def Rows (x : Board) := ∀ i : Fin 5, ∃ h : Fin 4, x (i,h) = true
variable {K : Type} [DecidableEq K]
def Left (color : Cell → K) (y : Board) := Rows y ∧ ∀ i j : Fin 5, ∀ h : Fin 4,
  color (i,h)=color (j,h) → y (i,h)=true → y (j,h)=true → i=j
def Right (color : Cell → K) (x : Board) := ∀ i j : Fin 5, ∀ h : Fin 4,
  x (i,h)=true → x (j,h)=true → color (i,h)=color (j,h)


def parity (a : Fin 5 → Bool) := ((((a 0 != a 1) != a 2) != a 3) != a 4)
theorem parity_mix : ∀ a b : Fin 5 → Bool, parity (mix a b) = (parity a != parity b) := by
  decide +kernel
theorem parity_one : ∀ a : Fin 5 → Bool, (∃ i, a i=true) →
    (∀ i j, a i=true → a j=true → i=j) → parity a=true := by decide +kernel
theorem parity_hit : ∀ a : Fin 5 → Bool, parity a=true → ∃ i, a i=true := by decide +kernel

def masked (color : Cell → K) (x : Board) (p : Cell) (i : Fin 5) : Bool :=
  if color (i,p.2) = color p then x (i,p.2) else false
def sig (color : Cell → K) (P : Finset Cell) (x : Board) (p : ↥P) := parity (masked color x p.val)
theorem sig_mix (color : Cell → K) (P : Finset Cell) (a b : Board) :
    sig color P (mix a b) = mix (sig color P a) (sig color P b) := by
  funext p
  have eq : masked color (mix a b) p.val = mix (masked color a p.val) (masked color b p.val) := by
    funext i
    by_cases h : color (i,p.val.2) = color p.val <;> simp [masked,mix,h]
  exact (congrArg parity eq).trans (parity_mix _ _)

def Cover (P : Finset Cell) (color : Cell → K) := ∀ i j : Fin 5, ∀ h : Fin 4,
  color (i,h) ≠ color (j,h) → ∃ p ∈ P, p.2=h ∧ color p=color (i,h)

theorem sig_separates {color : Cell → K} {P : Finset Cell} (cover : Cover P color)
    (y x : Board) (l : Left color y) (r : Right color x) : sig color P y ≠ sig color P x := by
  intro eq
  have unique : ∀ i j : Fin 5, ∀ h : Fin 4, y (i,h)=true → y (j,h)=true → i=j := by
    intro i j h yi yj
    by_cases same : color (i,h)=color (j,h)
    · exact l.2 i j h same yi yj
    have hit (u v : Fin 5) (diff : color (u,h) ≠ color (v,h)) (yu : y (u,h)=true) :
        ∃ b : Fin 5, x (b,h)=true ∧ color (b,h)=color (u,h) := by
      obtain ⟨p,hp,ph,pc⟩ := cover u v h diff
      have at_u : masked color y p u = true := by simp [masked,ph,pc,yu]
      have one : parity (masked color y p)=true := parity_one _ ⟨u,at_u⟩ (by
        intro a b ha hb
        by_cases ca : color (a,p.2)=color p
        · by_cases cb : color (b,p.2)=color p
          · exact l.2 a b p.2 (ca.trans cb.symm) (by simpa [masked,ca] using ha)
              (by simpa [masked,cb] using hb)
          · simp [masked,cb] at hb
        · simp [masked,ca] at ha)
      have ex : parity (masked color x p)=true := (congrFun eq ⟨p,hp⟩).symm.trans one
      obtain ⟨b,hb⟩ := parity_hit _ ex
      by_cases cb : color (b,h)=color (u,h)
      · exact ⟨b,by simpa [masked,ph,pc,cb] using hb,cb⟩
      · simp [masked,ph,pc,cb] at hb
    obtain ⟨b,bx,bc⟩ := hit i j same yi
    obtain ⟨c,cx,cc⟩ := hit j i (fun e => same e.symm) yj
    exact False.elim (same (bc.symm.trans ((r b c h bx cx).trans cc)))
  choose hs occ using l.1
  have inj : Function.Injective hs := fun a b e => unique a b (hs a) (occ a) (by simpa [e] using occ b)
  have impossible := Fintype.card_le_of_injective hs inj
  simpa using impossible
end PEqualNP.Outside.L_pcx_177.PartitionUpper
