import PEqualNP.Defs
namespace ExceptionalPalette9829
abbrev W := BitVec 6
def basis : List W := [0,8,16,32,1,9,17,33,2,10,18,34,4,12,20,36]
def med (h : W) : Bool := ((h &&& 7) != 7) && ((h &&& 56) != 56)
def alu (q : Fin 8) (x y : W) : W :=
  (if q.val.testBit 0 then x &&& ~~~y else 0) |||
  (if q.val.testBit 1 then y &&& ~~~x else 0) |||
  (if q.val.testBit 2 then x &&& y else 0)
def op (h d : W) : Bool := basis.any fun w => (List.finRange 8).any fun q =>
  alu q h w == d || alu q w h == d
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
theorem baseSmall : ∀ x ∈ basis, ∀ y ∈ basis, ∀ q, med (alu q x y) = true := by decide +kernel
theorem baseMed : ∀ x ∈ basis, med x = true := by decide +kernel
theorem unique : ∀ h : W, med h = true → (op h 7 && op h 56) = false := by decide +kernel
theorem twice : ∀ h : W, med h = true → ∀ q, med (alu q h h) = true := by decide +kernel
theorem transfer : ∀ h : W, med h = true → ∀ q, alu q 7 h ≠ 56 ∧ alu q h 7 ≠ 56 ∧
    alu q 56 h ≠ 7 ∧ alu q h 56 ≠ 7 := by decide +kernel
def choice (h w : W) : Prop := w = h ∨ w ∈ basis
theorem smallOr (h x y : W) (q : Fin 8) (mh : med h = true)
    (hx : choice h x) (hy : choice h y) {t : W}
    (large : med t = false) (e : alu q x y = t) : op h t = true := by
  rcases hx with ex | hx <;> rcases hy with ey | hy
  · subst x
    subst y
    have m := twice h mh q
    rw [e,large] at m
    contradiction
  · subst x
    apply List.any_eq_true.mpr
    refine ⟨y,hy,List.any_eq_true.mpr ⟨q,List.mem_finRange q,?_⟩⟩
    simp [e]
  · subst y
    apply List.any_eq_true.mpr
    refine ⟨x,hx,List.any_eq_true.mpr ⟨q,List.mem_finRange q,?_⟩⟩
    simp [e]
  · have m := baseSmall x hx y hy q
    rw [e,large] at m
    contradiction
theorem choiceMed {h v : W} (mh : med h = true) (hv : choice h v) : med v = true := by
  rcases hv with rfl | hv
  · exact mh
  · exact baseMed _ hv

theorem outputOrder {u v h i j : W} {q : Fin 8}
    (uh : med u = false) (vh : med v = false) (mh : med h = true)
    (fail : ∀ z, med z = true → ∀ q, alu q u z ≠ v ∧ alu q z u ≠ v)
    (both : ∀ q, alu q u u ≠ v)
    (hx : i = u ∨ choice h i) (hy : j = u ∨ choice h j)
    (first : op h u = true) (second : alu q i j = v) :
    (op h u && op h v) = true := by
  rw [first,Bool.true_and]
  rcases hx with ex | hx <;> rcases hy with ey | hy
  · subst i
    subst j
    exact False.elim (both q second)
  · subst i
    exact False.elim ((fail _ (choiceMed mh hy) q).1 second)
  · subst j
    exact False.elim ((fail _ (choiceMed mh hx) q).2 second)
  · exact smallOr h i j q mh hx hy vh second

theorem ruledOut {h : W} (mh : med h = true) (q r : Fin 8) (a b i j : W)
    (ha : choice h a) (hb : choice h b)
    (pair : (alu q a b = 7 ∧ (i=7 ∨ choice h i) ∧ (j=7 ∨ choice h j) ∧ alu r i j = 56) ∨
      (alu q a b = 56 ∧ (i=56 ∨ choice h i) ∧ (j=56 ∨ choice h j) ∧ alu r i j = 7)) : False := by
  have no := unique h mh
  rcases pair with ⟨e,hi,hj,f⟩ | ⟨e,hi,hj,f⟩
  · have one := smallOr h a b q mh ha hb (t:=7) (by decide) e
    have two := outputOrder (u:=7) (v:=56) (by decide) (by decide) mh
      (fun z hz q => ⟨(transfer z hz q).1,(transfer z hz q).2.1⟩) (by decide +kernel) hi hj one f
    rw [two] at no
    contradiction
  · have one := smallOr h a b q mh ha hb (t:=56) (by decide) e
    have two := outputOrder (u:=56) (v:=7) (by decide) (by decide) mh
      (fun z hz q => (transfer z hz q).2.2) (by decide +kernel) hi hj one f
    rw [Bool.and_comm] at two
    rw [two] at no
    contradiction
end ExceptionalPalette9829
