import Mathlib

namespace Choice805.DisjointPrice

inductive Tree (α : Type) where
  | atom (i : α)
  | meet (a b : Tree α)
  | join (a b : Tree α)

variable {α : Type} [DecidableEq α]

def Holds : Tree α → Finset α → Prop
  | .atom i, x => i ∈ x
  | .meet a b, x => Holds a x ∧ Holds b x
  | .join a b, x => Holds a x ∨ Holds b x

def leaves : Tree α → ℕ
  | .atom _ => 1
  | .meet a b | .join a b => leaves a + leaves b

def labels : Tree α → Finset α
  | .atom i => {i}
  | .meet a b | .join a b => labels a ∪ labels b

theorem transfer (t : Tree α) (x y : Finset α) :
    (∀ j ∈ labels t, j ∈ x → j ∈ y) → Holds t x → Holds t y := by
  induction t with
  | atom j => exact fun h => h j (by simp [labels])
  | meet a b ha hb =>
    exact fun h hx => ⟨ha (fun j hj => h j (Finset.mem_union_left _ hj)) hx.1,
      hb (fun j hj => h j (Finset.mem_union_right _ hj)) hx.2⟩
  | join a b ha hb =>
    intro h hx
    exact hx.elim (fun q => Or.inl (ha (fun j hj => h j (Finset.mem_union_left _ hj)) q))
      (fun q => Or.inr (hb (fun j hj => h j (Finset.mem_union_right _ hj)) q))

def run : Option (Tree α) → Finset α → Prop
  | none, _ => False
  | some t, x => Holds t x

def price : Option (Tree α) → ℕ
  | none => 0
  | some t => leaves t

def meet : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | some a, some b => some (.meet a b)
  | _, _ => none

def join : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | some a, some b => some (.join a b)
  | some a, none => some a
  | none, b => b

def restrict (i : Finset α) : Tree α → Option (Tree α)
  | .atom j => if j ∈ i then none else some (.atom j)
  | .meet a b => meet (restrict i a) (restrict i b)
  | .join a b => join (restrict i a) (restrict i b)

private theorem meet_spec (a b : Option (Tree α)) (x : Finset α) :
    (run (meet a b) x ↔ run a x ∧ run b x) ∧ price (meet a b) ≤ price a + price b := by
  cases a <;> cases b <;> simp [meet, run, Holds, price, leaves]

private theorem join_spec (a b : Option (Tree α)) (x : Finset α) :
    (run (join a b) x ↔ run a x ∨ run b x) ∧ price (join a b) ≤ price a + price b := by
  cases a <;> cases b <;> simp [join, run, Holds, price, leaves]

theorem restrict_eval (i x : Finset α) (t : Tree α) :
    run (restrict i t) x ↔ Holds t (x \ i) := by
  induction t with
  | atom j => by_cases h : j ∈ i <;> simp [restrict, run, Holds, h]
  | meet a b ha hb =>
    exact (meet_spec _ _ _).1.trans (and_congr ha hb)
  | join a b ha hb =>
    exact (join_spec _ _ _).1.trans (or_congr ha hb)

private theorem card_split (i a b : Finset α) :
    ((a ∪ b) ∩ i).card ≤ (a ∩ i).card + (b ∩ i).card := by
  have eqn : (a ∪ b) ∩ i = (a ∩ i) ∪ (b ∩ i) := by ext x; simp; tauto
  rw [eqn]
  exact Finset.card_union_le _ _

theorem restrict_price (i : Finset α) (t : Tree α) :
    price (restrict i t) + (labels t ∩ i).card ≤ leaves t := by
  induction t with
  | atom j => by_cases h : j ∈ i <;> simp [restrict, labels, price, leaves, h]
  | meet a b ha hb =>
    have hp := (meet_spec (restrict i a) (restrict i b) ∅).2
    have hc := card_split i (labels a) (labels b)
    change price (meet _ _) + ((_ ∪ _) ∩ i).card ≤ leaves a + leaves b
    omega
  | join a b ha hb =>
    have hp := (join_spec (restrict i a) (restrict i b) ∅).2
    have hc := card_split i (labels a) (labels b)
    change price (join _ _) + ((_ ∪ _) ∩ i).card ≤ leaves a + leaves b
    omega

/-- Cutting the coordinates of a private positive board pays for each coordinate once.
A surviving positive board ensures the restricted circuit is a formula. -/
theorem private_board_cut (t : Tree α) (i x : Finset α)
    (hx : Holds t i) (neighbor : ∀ j ∈ i, ∃ y, i.erase j ⊆ y ∧ ¬Holds t y)
    (survives : Holds t (x \ i)) :
    ∃ r : Tree α, (∀ z, Holds r z ↔ Holds t (z \ i)) ∧ leaves r + i.card ≤ leaves t := by
  have all : i ⊆ labels t := by
    intro j hj
    by_contra hn
    obtain ⟨y, hy, hb⟩ := neighbor j hj
    apply hb
    apply transfer t i y _ hx
    intro k hk hki
    apply hy
    exact Finset.mem_erase.mpr ⟨fun eqn => hn (eqn ▸ hk), hki⟩
  have e : labels t ∩ i = i := by ext k; simp only [Finset.mem_inter]; exact ⟨And.right, fun h => ⟨all h, h⟩⟩
  have cost := restrict_price i t
  rw [e] at cost
  cases q : restrict i t with
  | none =>
    have h := (restrict_eval i x t).2 survives
    rw [q] at h
    exact h.elim
  | some r =>
    refine ⟨r, ?_, ?_⟩
    · intro z
      simpa only [q, run] using restrict_eval i z t
    · simpa only [q, price] using cost


def Separates (p n : Finset α → Prop) (t : Tree α) : Prop :=
  (∀ x, p x → Holds t x) ∧ ∀ y, n y → ¬Holds t y

def SeparatesOutside (i : Finset α) (p n : Finset α → Prop) (r : Tree α) : Prop :=
  (∀ x, p x → ¬i ⊆ x → Holds r (x \ i)) ∧ ∀ y, n y → ¬Holds r (y \ i)

private theorem monomial (i : Finset α) (hi : i.Nonempty) :
    ∃ t : Tree α, (∀ x, Holds t x ↔ i ⊆ x) ∧ leaves t = i.card := by
  induction i using Finset.induction_on with
  | empty => simp at hi
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨t, ht, hc⟩ := ih hs
      refine ⟨.meet (.atom a) t, ?_, ?_⟩
      · intro x
        simp only [Holds, ht, Finset.insert_subset_iff]
      · simp [leaves, hc, ha, Nat.add_comm]
    · have se : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨.atom a, by simp [Holds], by simp [leaves]⟩

/-- Positive separator budgets split exactly into the size of the private word and
the budget for rows outside it after restriction. -/
theorem outside_budget (i : Finset α) (p n : Finset α → Prop) (k : ℕ)
    (hi : i.Nonempty) (hit : p i)
    (privateRows : ∀ j ∈ i, ∃ y, i.erase j ⊆ y ∧ n y)
    (neg : ∀ y, n y → ¬i ⊆ y)
    (proj : ∀ x, p x → ¬i ⊆ x → p (x \ i))
    (other : ∃ w, p w ∧ ¬i ⊆ w) :
    (∃ t : Tree α, Separates p n t ∧ leaves t ≤ k) ↔
      ∃ r : Tree α, SeparatesOutside i p n r ∧ leaves r + i.card ≤ k := by
  obtain ⟨w, pw, nw⟩ := other
  have twice (x : Finset α) : (x \ i) \ i = x \ i := by ext j; simp
  constructor
  · rintro ⟨t, ⟨tp, tn⟩, ht⟩
    obtain ⟨r, hr, hc⟩ := private_board_cut t i w (tp _ hit) (by
      intro j hj
      obtain ⟨y, hy, ny⟩ := privateRows j hj
      exact ⟨y, hy, tn _ ny⟩) (tp _ (proj w pw nw))
    refine ⟨r, ⟨?_, ?_⟩, hc.trans ht⟩
    · intro x px away
      rw [hr, twice]
      exact tp _ (proj x px away)
    · intro y ny actual
      have z : Holds t (y \ i) := by simpa only [hr, twice] using actual
      exact tn _ ny (transfer t _ y (fun _ _ hj => (Finset.mem_sdiff.mp hj).1) z)
  · rintro ⟨r, ⟨rp, rn⟩, hk⟩
    obtain ⟨m, hm, mc⟩ := monomial i hi
    have alive := (restrict_eval i w r).2 (rp w pw nw)
    cases q : restrict i r with
    | none => rw [q] at alive; exact alive.elim
    | some s =>
      have se (x : Finset α) : Holds s x ↔ Holds r (x \ i) := by
        simpa only [q, run] using restrict_eval i x r
      have sc := restrict_price i r
      simp only [q, price] at sc
      refine ⟨.join m s, ⟨?_, ?_⟩, ?_⟩
      · intro x px
        by_cases h : i ⊆ x
        · exact Or.inl ((hm x).2 h)
        · exact Or.inr ((se x).2 (rp x px h))
      · intro y ny hy
        exact hy.elim (fun h => neg y ny ((hm y).1 h)) (fun h => rn y ny ((se y).1 h))
      · change leaves m + leaves s ≤ k
        omega


namespace FourBlock

abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3

def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ)) % 3 = 0
def Good (x : S) : Prop := ∃ s : Pick, legal s ∧ word s ⊆ x
def band (x : S) : Prop := 4 ≤ x.card ∧ x.card ≤ 6
def e : S := {0,3,6,9}

private theorem goodE : Good e := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · unfold legal
    decide +kernel
  · unfold word e
    decide +kernel

private theorem good_mono {x y : S} (h : x ⊆ y) : Good x → Good y := by
  rintro ⟨s, l, w⟩
  exact ⟨s, l, w.trans h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem complete_bad : ∀ w : S, Disjoint w e → w.Nonempty → w.card ≤ 3 →
    ∃ s ∈ e.powerset, (w ∪ s).card = 4 ∧ ¬Good (w ∪ s) := by
  unfold Good word legal e
  decide +kernel

set_option maxHeartbeats 0 in
private theorem privateE : ∀ j ∈ e, ∃ y ∈ ({({3,4,6,7,9,10} : S), {0,5,6,9},
      {0,1,3,4,9}, {0,1,3,4,5,6}} : Finset S),
    e.erase j ⊆ y ∧ band y ∧ ¬Good y := by
  unfold e band Good word legal
  decide +kernel

def Pos (a : S → Prop) (z : S) := band z ∧ a (z \ e)
def Neg (z : S) := band z ∧ ¬Good z

theorem concrete_budget (a : S → Prop) (k : ℕ) (atZero : a ∅)
    (sound : ∀ z, Pos a z → Good z)
    (survives : ∃ z, Pos a z ∧ ¬e ⊆ z) :
    (∃ t : Tree V, Separates (Pos a) Neg t ∧ leaves t ≤ k) ↔
    ∃ r : Tree V, SeparatesOutside e (Pos a) Neg r ∧ leaves r + 4 ≤ k := by
  have ce : e.card = 4 := by decide +kernel
  rw [← ce]
  apply outside_budget
  · decide +kernel
  · exact ⟨by unfold band; omega, by simpa using atZero⟩
  · intro j hj
    obtain ⟨y, _, hy, hb⟩ := privateE j hj
    exact ⟨y, hy, hb⟩
  · intro y hn sub
    exact hn.2 (good_mono sub goodE)
  · intro x hx away
    obtain ⟨⟨lo, hi⟩, sat⟩ := hx
    let w := x \ e
    have we : Disjoint w e := Finset.disjoint_left.mpr (fun _ h he => (Finset.mem_sdiff.mp h).2 he)
    have ww : w \ e = w := by ext j; simp [w]
    have nw : w.Nonempty := by
      by_contra empty
      have he := Finset.not_nonempty_iff_eq_empty.mp empty
      have sub : x ⊆ e := by
        intro j hj
        by_contra hje
        have mem : j ∈ w := Finset.mem_sdiff.mpr ⟨hj, hje⟩
        simpa [he] using mem
      have eqn : x = e := Finset.eq_of_subset_of_card_le sub (by omega)
      exact away (eqn.ge)
    have large : 4 ≤ w.card := by
      by_contra small
      obtain ⟨s, hs, hw, bad⟩ := complete_bad w we nw (by omega)
      have se : s ⊆ e := Finset.mem_powerset.mp hs
      have cut : (w ∪ s) \ e = w := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, he⟩
          · exact h
          · exact False.elim (he (se h))
        · exact fun h => ⟨Or.inl h, (Finset.mem_sdiff.mp h).2⟩
      apply bad (sound _ ⟨by unfold band; omega, ?_⟩)
      rwa [cut]
    have upper : w.card ≤ x.card := Finset.card_le_card Finset.sdiff_subset
    exact ⟨⟨large, upper.trans hi⟩, by change a (w \ e); rwa [ww]⟩
  · exact survives

end FourBlock

end Choice805.DisjointPrice
