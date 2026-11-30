import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.HalfArea
open Finset
abbrev P := Fin 25
abbrev I := Fin 5
abbrev D := Fin 3
def lab (d : D) (p : P) : I := ⟨
  if d.val=2 then p.val/5 else (p.val%5 + (2-d.val)*(p.val/5))%5,by split <;> omega⟩
def touched (d : D) (S : Finset I) := univ.filter (fun p : P => lab d p ∈ S)
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem size : ∀ d (S : Finset I), (touched d S).card=5*S.card := by decide +kernel
theorem joints : ∀ (d e : D), d≠e → ∀ A B : Finset I,
    (touched d A ∩ touched e B).card=A.card*B.card := by decide +kernel
theorem prices : ∀ a b c : Fin 6, ∀ n : Fin 26,
    n.val+5*(a.val+b.val)≤25+a.val*b.val →
    n.val+5*(a.val+c.val)≤25+a.val*c.val →
    n.val+5*(b.val+c.val)≤25+b.val*c.val →
    n.val+5*(a.val+b.val+c.val)≤25+a.val*b.val+a.val*c.val+b.val*c.val →
    n.val*(a.val+b.val+c.val)≤42 := by decide +kernel
theorem pairBill (R X Y : Finset P) (hX : Disjoint R X) (hY : Disjoint R Y) :
    R.card+X.card+Y.card≤25+(X∩Y).card := by
  have dis : Disjoint R (X∪Y) := Finset.disjoint_union_right.mpr ⟨hX,hY⟩
  have room := Finset.card_le_univ (R∪(X∪Y))
  rw [Finset.card_union_of_disjoint dis] at room
  have sum := Finset.card_union_add_card_inter X Y
  norm_num at room
  omega
theorem tripleBill (R X Y Z : Finset P) (hX : Disjoint R X) (hY : Disjoint R Y)
    (hZ : Disjoint R Z) :
    R.card+X.card+Y.card+Z.card≤25+(X∩Y).card+(X∩Z).card+(Y∩Z).card := by
  have dis : Disjoint R (X∪Y) := Finset.disjoint_union_right.mpr ⟨hX,hY⟩
  have h := pairBill R (X∪Y) Z dis hZ
  have sum := Finset.card_union_add_card_inter X Y
  have cover : (X∪Y)∩Z ⊆ (X∩Z)∪(Y∩Z) := by intro v; simp only [mem_inter,mem_union]; tauto
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega
theorem area (R : Finset P) (a b c : Finset I)
    (ha : Disjoint R (touched 0 a)) (hb : Disjoint R (touched 1 b))
    (hc : Disjoint R (touched 2 c)) : R.card*(a.card+b.card+c.card)≤42 := by
  have ab := pairBill R _ _ ha hb
  have ac := pairBill R _ _ ha hc
  have bc := pairBill R _ _ hb hc
  have abc := tripleBill R _ _ _ ha hb hc
  have t01 := joints 0 1 (by decide) a b
  have t02 := joints 0 2 (by decide) a c
  have t12 := joints 1 2 (by decide) b c
  simp only [size,t01,t02,t12] at ab ac bc abc
  have al := Finset.card_le_univ a
  have bl := Finset.card_le_univ b
  have cl := Finset.card_le_univ c
  have rl := Finset.card_le_univ R
  norm_num at al bl cl rl
  exact prices ⟨a.card,by omega⟩ ⟨b.card,by omega⟩ ⟨c.card,by omega⟩ ⟨R.card,by omega⟩
    (by omega) (by omega) (by omega) (by omega)
end PEqualNP.Outside.L_meta_10025.HalfArea
