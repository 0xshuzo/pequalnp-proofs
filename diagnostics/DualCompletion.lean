import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.DualCompletion
abbrev P := Fin 25
abbrev L := Fin 30
abbrev Box := Finset P × Finset L
def rows : List Nat := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
def inc (p : P) (l : L) := (rows.getD p.val 0).testBit l.val
def blank {k : Nat} (R : Fin k → Box) := ∀ t,∀ q∈(R t).1,∀ l∈(R t).2,inc q l=false
def covers {k : Nat} (R : Fin k → Box) := ∀ p l,inc p l=false → ∃ t,p∈(R t).1 ∧ l∈(R t).2

def pencil (p : P) := Finset.univ.filter (fun j : L => inc p j = true)
def avoidance {k : Nat} (Y : Fin k → Finset L) (p : P) (t : Fin k) : Prop :=
  ∀ j ∈ pencil p, j ∉ Y t
def closed {k : Nat} (Y : Fin k → Finset L) (S : Finset L) :=
  ∀ j : L, j ∉ S → ∃ t, j ∈ Y t ∧ ∀ a ∈ S, a ∉ Y t
noncomputable def maximal {k : Nat} (Y : Fin k → Finset L) : Fin k → Box := by
  classical
  exact fun t => (Finset.univ.filter (fun p => avoidance Y p t),Y t)
theorem physicalIff {k : Nat} (Y : Fin k → Finset L) :
    (∃ R : Fin k → Box, blank R ∧ covers R ∧ ∀ t,(R t).2 = Y t) ↔
      ∀ p, closed Y (pencil p) := by
  classical
  constructor
  · rintro ⟨R,legal,all,cols⟩ p j outside
    have d : inc p j = false := by cases h : inc p j <;> simp_all [pencil]
    obtain ⟨t,pt,jt⟩ := all p j d
    refine ⟨t,cols t ▸ jt,?_⟩
    intro a ha used
    have bad := legal t p pt a ((cols t).symm ▸ used)
    have yes : inc p a = true := (Finset.mem_filter.mp ha).2
    simp_all
  · intro every
    refine ⟨maximal Y,?_,?_,fun _ => rfl⟩
    · intro t p pt j jt
      have avoid : avoidance Y p t := (Finset.mem_filter.mp pt).2
      cases yes : inc p j with
      | false => rfl
      | true => exact (avoid j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩) jt).elim
    · intro p j no
      obtain ⟨t,jt,skip⟩ := every p j (by simp [pencil,no])
      exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,skip⟩,jt⟩

theorem pencilSize : ∀ p : P, (pencil p).card = 6 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem pencilIntersection : ∀ p q : P, p ≠ q → (pencil p ∩ pencil q).card=1 := by decide +kernel

theorem pointsGivePacking {k : Nat} (R : Fin k → Box) (leg : blank R) (cov : covers R) :
    ∃ f : P → Finset L, (∀ p, (f p).card=6 ∧ closed (fun t => (R t).2) (f p)) ∧
      (∀ p q, p≠q → (f p ∩ f q).card=1) := by
  have h := (physicalIff (fun t => (R t).2)).mp ⟨R,leg,cov,fun _ => rfl⟩
  exact ⟨pencil,fun p => ⟨pencilSize p,h p⟩,pencilIntersection⟩
end PEqualNP.Outside.L_meta_10025.DualCompletion
