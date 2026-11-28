import PEqualNP.Defs
namespace PEqualNP.Outside.Shore9743
open Finset
abbrev V := Fin 21
def nb (p : V) : Finset V := univ.filter fun q => (#[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480][p.val]!).testBit q.val
def mate (p : V) : V := p+5
def back (p : V) : V := p-5
def step (c : V) : V := c+2
def visit : Nat → V → V
 | 0,c => c
 | n+1,c => step (visit n c)
theorem orbit : ∀ i j : V, ∃ n : V, visit n.val i=j := by decide +kernel
theorem inverse : ∀ c, mate (back c)=c := by decide +kernel
theorem inj : Function.Injective mate := by
  have h : ∀ x y, mate x=mate y → x=y := by decide +kernel
  exact fun _ _ e => h _ _ e
theorem edges : ∀ r, mate r ∈ nb r ∧ step (mate r) ∈ nb r := by decide +kernel
theorem minimumCover (rows cols : Finset V)
    (cover : ∀ r c, c∈nb r → r∈rows ∨ c∈cols)
    (budget : rows.card+cols.card≤21) (nonempty : cols.Nonempty) :
    cols=univ ∧ rows=∅ := by
  classical
  let S : Finset V := univ \ rows
  have sub : S.image mate ⊆ cols := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact (cover _ _ (edges r).1).resolve_left ((mem_sdiff.mp hr).2)
  have cardS : S.card+rows.card=21 := by
    simpa [S] using card_sdiff_add_card_eq_card (subset_univ rows)
  have eq : S.image mate=cols := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ inj]
    omega
  have close (c : V) (hc : c∈cols) : step c∈cols := by
    rw [←eq] at hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact (cover _ _ (edges r).2).resolve_left ((mem_sdiff.mp hr).2)
  obtain ⟨seed,hs⟩ := nonempty
  have always (n : Nat) : visit n seed ∈ cols := by
    induction n with
    | zero => exact hs
    | succ n ih => exact close _ ih
  have full : cols=univ := by
    apply eq_univ_iff_forall.mpr
    intro c
    obtain ⟨n,e⟩ := orbit seed c
    exact e ▸ always n.val
  have count : cols.card=21 := by simp [full]
  exact ⟨full,card_eq_zero.mp (by omega)⟩
end PEqualNP.Outside.Shore9743
