import Mathlib

namespace MatchingRectangleFloor.FourUpper

abbrev V := Fin 4
abbrev Col := Finset V × Finset V
abbrev Unordered := {p : V × V // p.1 < p.2}
abbrev Ordered := {p : V × V // p.1 ≠ p.2}
abbrev Local := V ⊕ (Unordered ⊕ Ordered)
abbrev Label := Bool × Local

def first (b : Bool) : V := if b then 2 else 0
def second (b : Bool) : V := if b then 3 else 1
def usesFirst : Local → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr _) => false

def rowOK (x y : V) : Local → Bool
  | .inl w => decide (x = w)
  | .inr (.inl p) => decide ((x=p.val.1 ∧ y=p.val.2) ∨ (x=p.val.2 ∧ y=p.val.1))
  | .inr (.inr p) => decide (x=p.val.1 ∧ y=p.val.2)

def colOK (a b : Bool) (Q : Finset V) : Local → Bool
  | .inl w => a && b && decide (w∈Q)
  | .inr (.inl p) => a && !b && decide (p.val.1∈Q ∧ p.val.2∈Q)
  | .inr (.inr p) => b && decide (p.val.2∈Q) && (a != decide (p.val.1∈Q))

def candidates (x y : V) (a b : Bool) (Q : Finset V) : Finset Local :=
  Finset.univ.filter (fun l => rowOK x y l && colOK a b Q l)

def bit (s : Finset V) (v : V) := (decide (v ∈ s)).toNat
def price (x y : V) (a b : Bool) (Q : Finset V) :=
  a.toNat+b.toNat+bit Q x+bit Q y

set_option maxHeartbeats 2000000 in
theorem local_card : ∀ x y : V, x≠y → ∀ (a b : Bool) (Q : Finset V),
    (candidates x y a b Q).card = (if 2 < price x y a b Q then 1 else 0) := by decide

set_option maxHeartbeats 2000000 in
theorem local_good : ∀ x y : V, ∀ a b : Bool, ∀ Q : Finset V, ∀ l : Local,
    rowOK x y l=true → colOK a b Q l=true →
    (if usesFirst l then a=true ∧ x∈Q else b=true ∧ y∈Q) := by decide

theorem label_count : Fintype.card Label = 44 := by decide

theorem card_four : ∀ S : Finset V, bit S 0 + bit S 1 + bit S 2 + bit S 3 = S.card := by decide

def live (π : Equiv.Perm V) (c : Col) (s : Bool) : Finset Local :=
  candidates (π (first s)) (π (second s)) (decide (first s∈c.1)) (decide (second s∈c.1)) c.2

def amount (π : Equiv.Perm V) (c : Col) (s : Bool) :=
  price (π (first s)) (π (second s)) (decide (first s∈c.1)) (decide (second s∈c.1)) c.2

theorem live_card (π : Equiv.Perm V) (c : Col) (s : Bool) :
    (live π c s).card = if 2 < amount π c s then 1 else 0 :=
  local_card _ _ (fun h => (show first s ≠ second s by cases s <;> decide) (π.injective h)) _ _ _

theorem amount_sum (π : Equiv.Perm V) (c : Col) (legal : c.1.card+c.2.card=5) :
    amount π c false + amount π c true = 5 := by
  let S := c.2.map π.symm.toEmbedding
  have mem (v : V) : v∈S ↔ π v∈c.2 := by
    constructor
    · intro h
      obtain ⟨w,hw,e⟩ := Finset.mem_map.mp h
      rw [←e]
      simpa using hw
    · intro h
      exact Finset.mem_map.mpr ⟨π v,h,π.symm_apply_apply v⟩
  have bit_eq (v : V) : bit S v = bit c.2 (π v) := by simp [bit,mem]
  have eq := card_four S
  simp only [bit_eq] at eq
  have hs : S.card = c.2.card := Finset.card_map _
  have hp := card_four c.1
  change bit c.1 0+bit c.1 1+bit c.2 (π 0)+bit c.2 (π 1) +
    (bit c.1 2+bit c.1 3+bit c.2 (π 2)+bit c.2 (π 3))=5
  omega

def winning (π : Equiv.Perm V) (c : Col) : Bool := decide (2 < amount π c true)

theorem unique_side (π : Equiv.Perm V) (c : Col) (hc : c.1.card+c.2.card=5)
    (s : Bool) : 2 < amount π c s ↔ s = winning π c := by
  have h := amount_sum π c hc
  cases s <;> by_cases ht : 2 < amount π c true <;> simp [winning,ht] <;> omega

theorem chosen_card (π : Equiv.Perm V) (c : Col) (hc : c.1.card+c.2.card=5) :
    (live π c (winning π c)).card=1 := by
  rw [live_card,if_pos ((unique_side π c hc _).mpr rfl)]

def active (π : Equiv.Perm V) (c : Col) (l : Label) : Prop := l.2∈live π c l.1

theorem partition (π : Equiv.Perm V) (c : Col) (hc : c.1.card+c.2.card=5) :
    ∃! l : Label, active π c l := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (chosen_card π c hc)
  refine ⟨(winning π c,k),?_,?_⟩
  · change k∈live π c (winning π c)
    simp [hk]
  · rintro ⟨s,l⟩ hl
    change l∈live π c s at hl
    have nz := Finset.card_pos.mpr ⟨l,hl⟩
    rw [live_card] at nz
    have wt : 2 < amount π c s := by
      by_contra h
      simp [h] at nz
    have eq := (unique_side π c hc s).mp wt
    subst s
    simpa [hk] using hl

def answer (l : Label) := if usesFirst l.2 then first l.1 else second l.1

theorem upper :
    ∃ (leaf : Equiv.Perm V → Col → Label) (ans : Label → V),
      Fintype.card Label=44 ∧
      (∀ π σ c d, c.1.card+c.2.card=5 → d.1.card+d.2.card=5 →
        leaf π c=leaf σ d → leaf π d=leaf π c) ∧
      (∀ π c, c.1.card+c.2.card=5 → ans (leaf π c)∈c.1 ∧ π (ans (leaf π c))∈c.2) := by
  classical
  let label := fun (π : Equiv.Perm V) (c : Col) =>
    if hc : c.1.card+c.2.card=5 then (partition π c hc).exists.choose else (false,Sum.inl 0)
  have hit (π : Equiv.Perm V) (c : Col) (hc : c.1.card+c.2.card=5) :
      active π c (label π c) := by simpa [label,hc] using (partition π c hc).exists.choose_spec
  have parts (π : Equiv.Perm V) (c : Col) (l : Label) :
      active π c l ↔ rowOK (π (first l.1)) (π (second l.1)) l.2 = true ∧
        colOK (decide (first l.1∈c.1)) (decide (second l.1∈c.1)) c.2 l.2 = true := by
    simp [active,live,candidates]
  refine ⟨label,answer,label_count,?_,?_⟩
  · intro π σ c d hc hd e
    have r := (parts π c _).mp (hit π c hc)
    have t := (parts σ d _).mp (hit σ d hd)
    rw [← e] at t
    exact (partition π d hd).unique (hit π d hd) ((parts π d _).mpr ⟨r.1,t.2⟩)
  · intro π c hc
    let l := label π c
    have z := (parts π c l).mp (hit π c hc)
    have h := local_good _ _ _ _ _ _ z.1 z.2
    change answer l∈c.1 ∧ π (answer l)∈c.2
    cases E : usesFirst l.2 <;> simpa [answer,E] using h

end MatchingRectangleFloor.FourUpper
