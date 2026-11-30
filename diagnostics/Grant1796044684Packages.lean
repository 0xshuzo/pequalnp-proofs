import PEqualNP.Defs
namespace Cover18963
abbrev Input (n:ℕ) := Fin n→Bool
structure Clause (n:ℕ) where
  holds : Input n→Prop
  split : ∀x y z:Input n,(∀v,x v=true→y v=true∨z v=true)→holds x→holds y∨holds z
variable {n:ℕ}
def raw (S:Fin n→Prop) : Clause n where
  holds x := ∃v,S v ∧ x v=true
  split _ _ _ under := by
    rintro ⟨v,sv,on⟩
    rcases under v on with a|b
    · exact Or.inl ⟨v,sv,a⟩
    · exact Or.inr ⟨v,sv,b⟩
def unit : Clause n where
  holds _ := True
  split _ _ _ _ _ := Or.inl trivial
def plus (a b:Clause n) : Clause n where
  holds x := a.holds x ∨ b.holds x
  split x y z under h := by
    rcases h with ha|hb
    · exact (a.split x y z under ha).imp Or.inl Or.inl
    · exact (b.split x y z under hb).imp Or.inr Or.inr
abbrev Pack (n:ℕ) := Fin 4 → Clause n
def fits (P:Pack n) (x:Input n) := ∀i,(P i).holds x
def four (a b c d:Clause n) : Pack n := ![a,b,c,d]
lemma fitsFour (a b c d:Clause n) (x:Input n) :
 fits (four a b c d) x ↔ a.holds x ∧ b.holds x ∧ c.holds x ∧ d.holds x := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨ha,hb,hc,hd⟩ i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
def selected (x y a b u v:Clause n) (d e p:Prop) (z:Input n) : Prop :=
  let g := x.holds z ∧ y.holds z
  let h := (a.holds z ∨ d ∧ g) ∧ (b.holds z ∨ e ∧ g)
  (g ∧ u.holds z) ∨ (h ∧ v.holds z) ∨ (p ∧ g ∧ h)
theorem twoPacks (x y a b u v:Clause n) (d e p:Prop) :
  ∃K H:Pack n,∀z:Input n,(fits K z ∨ fits H z) ↔ selected x y a b u v d e p z := by
  classical
  by_cases hp:p <;> by_cases hd:d <;> by_cases he:e
  · refine ⟨four a b v unit,four x y unit unit,?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y unit (plus u b),?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y (plus u a) unit,?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y (plus u a) (plus u b),?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y unit (plus u v),?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y (plus u b) (plus u v),?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y (plus u a) (plus u v),?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
  · refine ⟨four a b v unit,four x y u unit,?_⟩
    intro z
    simp only [fitsFour,selected,plus,unit,hp,hd,he] <;> tauto
theorem noFive {P:Pack n} (Y:Fin 5→Input n) (neg:∀r,¬fits P (Y r))
    (cross:∀r t,r≠t→∃x:Input n,fits P x ∧ ∀v,x v=true→Y r v=true∨Y t v=true) : False := by
  classical
  have misses (r:Fin 5) : ∃i:Fin 4,¬(P i).holds (Y r) := by
    by_contra! h
    exact neg r h
  choose f loses using misses
  have inj : Function.Injective f := by
    intro r t eq
    by_contra ne
    obtain ⟨x,h,under⟩:=cross r t ne
    rcases (P (f r)).split x _ _ under (h (f r)) with a|b
    · exact loses r a
    · exact loses t (eq ▸ b)
  have := Fintype.card_le_of_injective f inj
  simpa using this
end Cover18963
