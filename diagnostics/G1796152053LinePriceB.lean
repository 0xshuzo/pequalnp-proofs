import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025_price
open scoped BigOperators
noncomputable section
abbrev Cell := Fin 30
abbrev Point := Fin 25
abbrev Slot := Fin 15
structure Test where
  line : Cell
  point : Point
  tags : Nat
def tagged (w : Test) (p : Cell) : Bool := w.tags.testBit p.val
def tests : Fin 30 → Test := ![⟨6,21,8258⟩,
⟨13,9,8464⟩,
⟨14,11,53248⟩,
⟨14,11,53248⟩,
⟨7,12,65668⟩,
⟨17,23,132104⟩,
⟨17,10,655616⟩,
⟨17,10,655616⟩,
⟨20,4,1049104⟩,
⟨14,14,2113552⟩,
⟨5,14,2359328⟩,
⟨10,6,4195360⟩,
⟨22,0,4227073⟩,
⟨19,2,4718596⟩,
⟨9,7,8389124⟩,
⟨24,17,17827840⟩,
⟨24,17,17827840⟩,
⟨25,20,33816577⟩,
⟨26,23,67110400⟩,
⟨16,5,67182592⟩,
⟨24,5,83886081⟩,
⟨27,1,134219778⟩,
⟨12,13,134221832⟩,
⟨21,12,136380416⟩,
⟨7,19,268435648⟩,
⟨7,19,268435648⟩,
⟨18,18,268697608⟩,
⟨29,6,536870946⟩,
⟨29,3,578813952⟩,
⟨29,3,578813952⟩]
def old (t : Slot) (i : Cell) : Bool := (![577314865,205591747,138020390,103109132,85206136,575969562,177252565,315230795,411849046,286831373,813991076,270739848,79873296,421578785,629213954] : Fin 15 → Nat) t |>.testBit i.val
def incident (i : Cell) (j : Point) : Bool := (![34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688] : Fin 25 → Nat) j |>.testBit i.val

def verified : Prop :=
  (∀ t, let w := tests t
        incident w.line w.point=false ∧ tagged w w.line=true ∧
        ∀ s,old s w.line=true → ∃ u, tagged w u=true ∧ old s u=true ∧ incident u w.point=true) ∧
  ∀ u, (∑ t : Fin 30, if tagged (tests t) u=true then 1 else 0) ≤ (3:Nat)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tables : verified := by
  unfold verified
  decide +kernel

theorem line_changes (bank : Slot → Finset Cell) (S : Finset Cell)
    (same : ∀ i, i∉S → ∀ t, old t i=true ↔ i∈bank t)
    (physical : ∀ i j, incident i j=false → ∃ t, i∈bank t ∧ ∀ u∈bank t, incident u j=false) :
    10 ≤ S.card := by
  classical
  have hits (t : Fin 30) : ∃ p∈S, tagged (tests t) p=true := by
    by_contra miss
    have fixed (p : Cell) (hp : tagged (tests t) p=true) : p∉S := fun h => miss ⟨p,h,hp⟩
    obtain ⟨empty,main,cover⟩ := tables.1 t
    obtain ⟨s,has,ok⟩ := physical _ _ empty
    obtain ⟨p,mem,initial,bad⟩ := cover s ((same _ (fixed _ main) s).mpr has)
    have off := ok p ((same p (fixed p mem) s).mp initial)
    rw [off] at bad
    contradiction
  let cost (t : Fin 30) (p : Cell) : Nat := if tagged (tests t) p=true then 1 else 0
  have one (t : Fin 30) : 1 ≤ ∑ p∈S,cost t p := by
    obtain ⟨p,hp,mem⟩ := hits t
    have bound := Finset.single_le_sum (f:=cost t) (fun u _ => Nat.zero_le (cost t u)) hp
    simpa [cost,mem] using bound
  have lower : (∑ _t : Fin 30,(1:Nat)) ≤ ∑ t : Fin 30,∑ p∈S,cost t p :=
    Finset.sum_le_sum (fun t _ => one t)
  rw [Finset.sum_comm] at lower
  have upper : (∑ p∈S,∑ t : Fin 30,cost t p) ≤ ∑ _p∈S,(3:Nat) :=
    Finset.sum_le_sum (fun p _ => tables.2 p)
  have both := lower.trans upper
  simp at both
  omega

end
end PEqualNP.Outside.L_meta_10025_price
