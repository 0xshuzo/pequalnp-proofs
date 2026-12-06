import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171496.Clb

namespace Plan

open PEqualNP.CircuitLowerBounds

abbrev BF (V : Type) := (V → Bool) → Bool

def Cert1 {V : Type} (w : ℕ) (f : BF V) : Prop :=
  ∀ x, f x = true → ∃ S : Finset V, S.card ≤ w ∧ ∀ y : V → Bool, (∀ i ∈ S, y i = x i) → f y = true

def Cert0 {V : Type} (w : ℕ) (f : BF V) : Prop :=
  ∀ x, f x = false → ∃ S : Finset V, S.card ≤ w ∧ ∀ y : V → Bool, (∀ i ∈ S, y i = x i) → f y = false

def Low {V : Type} (w : ℕ) (f : BF V) : Prop := Cert1 w f ∧ Cert0 w f

def cnt {V : Type} [Fintype V] (x : V → Bool) : ZMod 2 := ∑ v, if x v = true then 1 else 0

def par {V : Type} [Fintype V] (x : V → Bool) : Bool := decide (cnt x = 1)

def IsPar {V : Type} [Fintype V] (f : BF V) : Prop := ∃ b : Bool, ∀ x, f x = xor b (par x)

abbrev Restr (V : Type) := V → Option Bool

abbrev Stars {V : Type} (ρ : Restr V) := {v : V // ρ v = none}

def fill {V : Type} (ρ : Restr V) (y : Stars ρ → Bool) : V → Bool :=
  fun v => if h : ρ v = none then y ⟨v, h⟩ else (ρ v).getD false

def restr {V : Type} (ρ : Restr V) (f : BF V) : BF (Stars ρ) := fun y => f (fill ρ y)

def IsCirc {V : Type} (w k : ℕ) (G : Finset (BF V)) (lev : BF V → ℕ) : Prop :=
  ∀ g ∈ G, 2 ≤ lev g ∧ lev g ≤ k ∧ ∃ I : Set (BF V),
    (∀ h ∈ I, (h ∈ G ∧ lev h < lev g) ∨ Low w h) ∧
    ((∀ x, g x = true ↔ ∃ h ∈ I, h x = true) ∨ (∀ x, g x = true ↔ ∀ h ∈ I, h x = true))

open scoped Classical in
def SwitchingSem : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w t l : ℕ) (f : BF V), Cert1 w f →
    (Finset.univ.filter fun ρ : Restr V =>
        Fintype.card (Stars ρ) = l ∧ ¬ Low t (restr ρ f)).card * (Fintype.card V - l) ^ t ≤
      (Finset.univ.filter fun ρ : Restr V => Fintype.card (Stars ρ) = l).card * (8 * w * l) ^ t

def Round : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w t k l : ℕ) (G : Finset (BF V)) (lev : BF V → ℕ),
    1 ≤ t → w ≤ t → 3 ≤ k → IsCirc w k G lev → G.card < 2 ^ t → l ≤ Fintype.card V →
    16 * w * l ≤ Fintype.card V - l →
    ∃ (ρ : Restr V) (G' : Finset (BF (Stars ρ))) (lev' : BF (Stars ρ) → ℕ),
      Fintype.card (Stars ρ) = l ∧ G'.card ≤ G.card ∧ IsCirc t (k - 1) G' lev' ∧
      ∀ f : BF V, (f ∈ G ∨ Low w f) → (restr ρ f ∈ G' ∨ Low t (restr ρ f))

def Iterate : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K t : ℕ) (G : Finset (BF V)) (lev : BF V → ℕ)
    (f : BF V), 3 ≤ K → 1 ≤ t → IsCirc 1 K G lev → G.card < 2 ^ t → (f ∈ G ∨ Low 1 f) → IsPar f →
    Fintype.card V / (17 * (16 * t + 1) ^ (K - 3)) ≤ t

def RoundOfSwitching : Prop := SwitchingSem → Round

def IterateOfRound : Prop := Round → Iterate

end Plan

namespace Plan

open PEqualNP.CircuitLowerBounds

theorem zmod2_flip (c : ZMod 2) : decide (c + 1 = 1) = !decide (c = 1) := by
  revert c; decide

theorem cnt_update {V : Type} [Fintype V] [DecidableEq V] (x : V → Bool) (v : V) :
    cnt (Function.update x v (!x v)) = cnt x + 1 := by
  unfold cnt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have h : ∑ u ∈ Finset.univ.erase v, (if Function.update x v (!x v) u = true then (1 : ZMod 2) else 0)
      = ∑ u ∈ Finset.univ.erase v, (if x u = true then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [h, Function.update_self]
  generalize (∑ u ∈ Finset.univ.erase v, (if x u = true then (1 : ZMod 2) else 0)) = s
  cases x v <;> revert s <;> decide

theorem par_update {V : Type} [Fintype V] [DecidableEq V] (x : V → Bool) (v : V) :
    par (Function.update x v (!x v)) = !par x := by
  unfold par; rw [cnt_update, zmod2_flip]

theorem exists_notMem_of_card_lt {V : Type} [Fintype V] (S : Finset V)
    (h : S.card < Fintype.card V) : ∃ v, v ∉ S := by
  by_contra hc
  push_neg at hc
  have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hc
  rw [this, Finset.card_univ] at h
  exact lt_irrefl _ h

theorem base {V : Type} [Fintype V] [DecidableEq V] (w : ℕ) (f : BF V) (hp : IsPar f)
    (hc : Cert1 w f ∨ Cert0 w f) : Fintype.card V ≤ w := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨b, hb⟩ := hp
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne

  have hx : ∀ c : Bool, ∃ x : V → Bool, f x = c := by
    intro c
    by_cases h0 : f (fun _ => false) = c
    · exact ⟨_, h0⟩
    · refine ⟨Function.update (fun _ => false) v0 (!((fun _ : V => false) v0)), ?_⟩
      rw [hb, par_update]
      have := hb (fun _ => false)
      rw [this] at h0
      revert h0
      cases b <;> cases par (fun _ : V => false) <;> cases c <;> simp
  rcases hc with hc | hc
  · obtain ⟨x, hx1⟩ := hx true
    obtain ⟨S, hS, hcert⟩ := hc x hx1
    obtain ⟨v, hv⟩ := exists_notMem_of_card_lt S (by omega)
    have h1 := hcert (Function.update x v (!x v)) (fun i hi => by
      rw [Function.update_of_ne]; rintro rfl; exact hv hi)
    rw [hb, par_update] at h1
    rw [hb] at hx1
    revert h1 hx1
    cases b <;> cases par x <;> simp
  · obtain ⟨x, hx1⟩ := hx false
    obtain ⟨S, hS, hcert⟩ := hc x hx1
    obtain ⟨v, hv⟩ := exists_notMem_of_card_lt S (by omega)
    have h1 := hcert (Function.update x v (!x v)) (fun i hi => by
      rw [Function.update_of_ne]; rintro rfl; exact hv hi)
    rw [hb, par_update] at h1
    rw [hb] at hx1
    revert h1 hx1
    cases b <;> cases par x <;> simp

theorem zmod2_shift (a c : ZMod 2) : decide (a + c = 1) = xor (decide (c = 1)) (decide (a = 1)) := by
  revert a c; decide

theorem cnt_fill {V : Type} [Fintype V] [DecidableEq V] (ρ : Restr V) (y : Stars ρ → Bool) :
    cnt (fill ρ y) = cnt y +
      ∑ v ∈ Finset.univ.filter (fun v => ¬ ρ v = none), (if (ρ v).getD false = true then 1 else 0) := by
  unfold cnt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => ρ v = none)]
  congr 1
  · rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [fill, x.2]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have h := (Finset.mem_filter.mp hv).2
    simp [fill, h]

theorem isPar_restr {V : Type} [Fintype V] [DecidableEq V] (ρ : Restr V) (f : BF V)
    (hp : IsPar f) : IsPar (restr ρ f) := by
  obtain ⟨b, hb⟩ := hp
  refine ⟨xor b (decide ((∑ v ∈ Finset.univ.filter (fun v => ¬ ρ v = none),
    (if (ρ v).getD false = true then (1 : ZMod 2) else 0)) = 1)), fun y => ?_⟩
  unfold restr
  rw [hb]
  unfold par
  rw [cnt_fill, zmod2_shift, Bool.xor_assoc]

theorem cert1_or {V : Type} {w : ℕ} {g : BF V} {I : Set (BF V)} (hI : ∀ h ∈ I, Cert1 w h)
    (hg : ∀ x, g x = true ↔ ∃ h ∈ I, h x = true) : Cert1 w g := by
  intro x hx
  obtain ⟨h, hh, hhx⟩ := (hg x).mp hx
  obtain ⟨S, hS, hc⟩ := hI h hh x hhx
  exact ⟨S, hS, fun y hy => (hg y).mpr ⟨h, hh, hc y hy⟩⟩

theorem cert0_and {V : Type} {w : ℕ} {g : BF V} {I : Set (BF V)} (hI : ∀ h ∈ I, Cert0 w h)
    (hg : ∀ x, g x = true ↔ ∀ h ∈ I, h x = true) : Cert0 w g := by
  intro x hx
  have : ¬ ∀ h ∈ I, h x = true := fun hall => by rw [(hg x).mpr hall] at hx; cases hx
  push_neg at this
  obtain ⟨h, hh, hhx⟩ := this
  obtain ⟨S, hS, hc⟩ := hI h hh x (by simpa using hhx)
  refine ⟨S, hS, fun y hy => ?_⟩
  by_contra hgy
  have hgy' : g y = true := by simpa using hgy
  have := (hg y).mp hgy' h hh
  rw [hc y hy] at this; cases this

theorem level_two {V : Type} {w k : ℕ} {G : Finset (BF V)} {lev : BF V → ℕ}
    (hG : IsCirc w k G lev) {g : BF V} (hg : g ∈ G) (h2 : lev g ≤ 2) : Cert1 w g ∨ Cert0 w g := by
  obtain ⟨-, -, I, hI, hor | hand⟩ := hG g hg
  · left
    refine cert1_or (fun h hh => ?_) hor
    rcases hI h hh with ⟨hh', hlt⟩ | hl
    · have := (hG h hh').1; omega
    · exact hl.1
  · right
    refine cert0_and (fun h hh => ?_) hand
    rcases hI h hh with ⟨hh', hlt⟩ | hl
    · have := (hG h hh').1; omega
    · exact hl.2

theorem iterateGen (hR : Round) : ∀ (j : ℕ) (V : Type) [Fintype V] [DecidableEq V] (w t : ℕ)
    (G : Finset (BF V)) (lev : BF V → ℕ) (f : BF V), 1 ≤ t → w ≤ t → IsCirc w (j + 2) G lev →
    G.card < 2 ^ t → (f ∈ G ∨ Low w f) → IsPar f → Fintype.card V / (16 * t + 1) ^ j ≤ t := by
  intro j
  induction j with
  | zero =>
    intro V _ _ w t G lev f ht hw hG hcard hf hp
    have hc : Cert1 w f ∨ Cert0 w f := by
      rcases hf with hf | hf
      · exact level_two hG hf (hG f hf).2.1
      · exact Or.inl hf.1
    have := base w f hp hc
    simp only [pow_zero, Nat.div_one]
    omega
  | succ j ih =>
    intro V _ _ w t G lev f ht hw hG hcard hf hp
    set N := Fintype.card V with hN
    set l := N / (16 * t + 1) with hl
    have h1 : l ≤ N := Nat.div_le_self _ _
    have h2 : (16 * t + 1) * l ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have h3 : 16 * w * l ≤ N - l := by
      have : 16 * w * l ≤ 16 * t * l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
      have : (16 * t + 1) * l = 16 * t * l + l := by ring
      omega
    obtain ⟨ρ, G', lev', hst, hc', hG', hf'⟩ :=
      hR V w t (j + 1 + 2) l G lev ht hw (by omega) hG hcard h1 h3
    have := ih (Stars ρ) t t G' lev' (restr ρ f) ht le_rfl hG' (lt_of_le_of_lt hc' hcard)
      (hf' f hf) (isPar_restr ρ f hp)
    rw [hst] at this
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact this

theorem iterate_of_round : IterateOfRound := by
  intro hR V _ _ K t G lev f hK ht hG hcard hf hp
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 3 := ⟨K - 3, by omega⟩
  set N := Fintype.card V with hN
  have h1 : N / 17 ≤ N := Nat.div_le_self _ _
  have h2 : 17 * (N / 17) ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  obtain ⟨ρ, G', lev', hst, hc', hG', hf'⟩ :=
    hR V 1 t (j + 3) (N / 17) G lev ht ht (by omega) hG hcard h1 (by omega)
  have := iterateGen hR j (Stars ρ) t t G' lev' (restr ρ f) ht le_rfl hG'
    (lt_of_le_of_lt hc' hcard) (hf' f hf) (isPar_restr ρ f hp)
  rw [hst] at this
  rw [← Nat.div_div_eq_div_mul]
  simpa using this

theorem pre_arith (t d n : ℕ) (ht : 1 ≤ t) (hd : 2 ≤ d)
    (h : n / (17 * (16 * t + 1) ^ (d - 2)) ≤ t) : n ≤ (34 * t) ^ (d - 1) := by
  have hpos : 0 < 17 * (16 * t + 1) ^ (d - 2) := by positivity
  have h1 : n < (t + 1) * (17 * (16 * t + 1) ^ (d - 2)) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
  have h2 : (16 * t + 1) ^ (d - 2) ≤ (34 * t) ^ (d - 2) := Nat.pow_le_pow_left (by omega) _
  have h3 : (t + 1) * 17 ≤ 34 * t := by omega
  have h4 : (34 * t) ^ (d - 1) = 34 * t * (34 * t) ^ (d - 2) := by
    have : d - 1 = (d - 2) + 1 := by omega
    rw [this, pow_succ']
  calc n ≤ (t + 1) * (17 * (16 * t + 1) ^ (d - 2)) := h1.le
    _ = (t + 1) * 17 * (16 * t + 1) ^ (d - 2) := by ring
    _ ≤ 34 * t * (34 * t) ^ (d - 2) := Nat.mul_le_mul h3 h2
    _ = (34 * t) ^ (d - 1) := h4.symm

end Plan

namespace Round

open PEqualNP.CircuitLowerBounds Plan

open scoped Classical

def neg {V : Type} (f : BF V) : BF V := fun x => !f x

theorem cert1_neg {V : Type} {w : ℕ} {f : BF V} (h : Cert0 w f) : Cert1 w (neg f) := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x (by simpa [neg] using hx)
  exact ⟨S, hS, fun y hy => by simp [neg, hc y hy]⟩

theorem cert0_neg {V : Type} {w : ℕ} {f : BF V} (h : Cert1 w f) : Cert0 w (neg f) := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x (by simpa [neg] using hx)
  exact ⟨S, hS, fun y hy => by simp [neg, hc y hy]⟩

theorem neg_neg' {V : Type} (f : BF V) : neg (neg f) = f := by
  funext x; simp [neg]

theorem low_neg {V : Type} {w : ℕ} {f : BF V} (h : Low w f) : Low w (neg f) :=
  ⟨cert1_neg h.2, cert0_neg h.1⟩

theorem low_of_neg {V : Type} {w : ℕ} {f : BF V} (h : Low w (neg f)) : Low w f := by
  have := low_neg h
  rwa [neg_neg'] at this

theorem restr_neg {V : Type} (ρ : Restr V) (f : BF V) : restr ρ (neg f) = neg (restr ρ f) := rfl

theorem cert1_mono {V : Type} {w t : ℕ} (hwt : w ≤ t) {f : BF V} (h : Cert1 w f) : Cert1 t f := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x hx
  exact ⟨S, hS.trans hwt, hc⟩

theorem cert0_mono {V : Type} {w t : ℕ} (hwt : w ≤ t) {f : BF V} (h : Cert0 w f) : Cert0 t f := by
  intro x hx
  obtain ⟨S, hS, hc⟩ := h x hx
  exact ⟨S, hS.trans hwt, hc⟩

theorem low_mono {V : Type} {w t : ℕ} (hwt : w ≤ t) {f : BF V} (h : Low w f) : Low t f :=
  ⟨cert1_mono hwt h.1, cert0_mono hwt h.2⟩

theorem fill_agree {V : Type} (ρ : Restr V) (S : Finset V) (y y' : Stars ρ → Bool)
    (h : ∀ i ∈ S.subtype (fun v => ρ v = none), y' i = y i) :
    ∀ i ∈ S, fill ρ y' i = fill ρ y i := by
  intro i hi
  unfold fill
  by_cases hρ : ρ i = none
  · rw [dif_pos hρ, dif_pos hρ]
    exact h ⟨i, hρ⟩ (by simpa [Finset.mem_subtype] using hi)
  · rw [dif_neg hρ, dif_neg hρ]

theorem card_subtype_le' {V : Type} (ρ : Restr V) (S : Finset V) :
    (S.subtype (fun v => ρ v = none)).card ≤ S.card := by
  rw [Finset.card_subtype]
  exact Finset.card_filter_le _ _

theorem cert1_restr {V : Type} {w : ℕ} (ρ : Restr V) {f : BF V} (h : Cert1 w f) :
    Cert1 w (restr ρ f) := by
  intro y hy
  obtain ⟨S, hS, hc⟩ := h (fill ρ y) hy
  exact ⟨S.subtype (fun v => ρ v = none), (card_subtype_le' ρ S).trans hS,
    fun y' hy' => hc _ (fill_agree ρ S y y' hy')⟩

theorem cert0_restr {V : Type} {w : ℕ} (ρ : Restr V) {f : BF V} (h : Cert0 w f) :
    Cert0 w (restr ρ f) := by
  intro y hy
  obtain ⟨S, hS, hc⟩ := h (fill ρ y) hy
  exact ⟨S.subtype (fun v => ρ v = none), (card_subtype_le' ρ S).trans hS,
    fun y' hy' => hc _ (fill_agree ρ S y y' hy')⟩

theorem low_restr {V : Type} {w : ℕ} (ρ : Restr V) {f : BF V} (h : Low w f) :
    Low w (restr ρ f) :=
  ⟨cert1_restr ρ h.1, cert0_restr ρ h.2⟩

theorem low_zero_of_cert1 {V : Type} {f : BF V} (h : Cert1 0 f) : Low 0 f := by
  refine ⟨h, fun x hx => ⟨∅, le_rfl, fun y _ => ?_⟩⟩
  by_contra hy
  have hy' : f y = true := by simpa using hy
  obtain ⟨S, hS, hc⟩ := h y hy'
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  have := hc x (by simp [hS0])
  rw [hx] at this; cases this

theorem low_zero_of_cert0 {V : Type} {f : BF V} (h : Cert0 0 f) : Low 0 f :=
  low_of_neg (low_zero_of_cert1 (cert1_neg h))

theorem low_of_isEmpty {V : Type} [IsEmpty V] (t : ℕ) (f : BF V) : Low t f := by
  have key : ∀ x y : V → Bool, y = x := fun x y => funext fun v => isEmptyElim v
  exact ⟨fun x hx => ⟨∅, Nat.zero_le _, fun y _ => by rw [key x y]; exact hx⟩,
    fun x hx => ⟨∅, Nat.zero_le _, fun y _ => by rw [key x y]; exact hx⟩⟩

noncomputable def starOn {V : Type} (S : Finset V) : Restr V := fun v => if v ∈ S then none else some false

theorem card_stars_starOn {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card (Stars (starOn S)) = S.card := by
  rw [Fintype.card_subtype]
  congr 1
  ext v
  simp [starOn]

theorem exists_restr_card {V : Type} [Fintype V] [DecidableEq V] {l : ℕ}
    (hl : l ≤ Fintype.card V) : ∃ ρ : Restr V, Fintype.card (Stars ρ) = l := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hl)
  exact ⟨starOn S, by rw [card_stars_starOn, hS]⟩

theorem exists_good (hS : SwitchingSem) (V : Type) [Fintype V] [DecidableEq V] (w t k l : ℕ)
    (G : Finset (BF V)) (lev : BF V → ℕ) (ht : 1 ≤ t) (hwt : w ≤ t)
    (hG : IsCirc w k G lev) (hcard : G.card < 2 ^ t) (hl : l ≤ Fintype.card V)
    (hwl : 16 * w * l ≤ Fintype.card V - l) :
    ∃ ρ : Restr V, Fintype.card (Stars ρ) = l ∧
      ∀ g ∈ G, lev g ≤ 2 → Low t (restr ρ g) := by
  by_cases hN : Fintype.card V - l = 0
  ·
    obtain ⟨ρ, hρ⟩ := exists_restr_card (V := V) hl
    refine ⟨ρ, hρ, fun g hg h2 => ?_⟩
    have hwl0 : w * l = 0 := by
      have : 16 * w * l = 0 := Nat.le_zero.mp (hN ▸ hwl)
      have : 16 * (w * l) = 0 := by rw [← mul_assoc]; exact this
      omega
    rcases Nat.mul_eq_zero.mp hwl0 with hw | hl0
    · subst hw
      refine low_restr ρ (low_mono (Nat.zero_le t) ?_)
      rcases level_two hG hg h2 with h1 | h0
      · exact low_zero_of_cert1 h1
      · exact low_zero_of_cert0 h0
    · subst hl0
      have hV : Fintype.card V = 0 := by omega
      haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
      haveI : IsEmpty (Stars ρ) := ⟨fun v => isEmptyElim v.1⟩
      exact low_of_isEmpty t _
  · have hNpos : 0 < Fintype.card V - l := Nat.pos_of_ne_zero hN
    set R : Finset (Restr V) :=
      Finset.univ.filter fun ρ : Restr V => Fintype.card (Stars ρ) = l with hR
    have hRpos : 0 < R.card := by
      obtain ⟨ρ, hρ⟩ := exists_restr_card (V := V) hl
      exact Finset.card_pos.mpr ⟨ρ, by simp [hR, hρ]⟩
    let G2 : Finset (BF V) := G.filter fun g => lev g ≤ 2
    let bad : BF V → Finset (Restr V) := fun g =>
      Finset.univ.filter fun ρ : Restr V => Fintype.card (Stars ρ) = l ∧ ¬ Low t (restr ρ g)

    have hsmall : ∀ g ∈ G2, (bad g).card * 2 ^ t ≤ R.card := by
      intro g hg
      have hgG : g ∈ G := (Finset.mem_filter.mp hg).1
      have h2 : lev g ≤ 2 := (Finset.mem_filter.mp hg).2

      obtain ⟨f, hf1, hfbad⟩ : ∃ f : BF V, Cert1 w f ∧
          ∀ ρ : Restr V, Low t (restr ρ f) ↔ Low t (restr ρ g) := by
        rcases level_two hG hgG h2 with h1 | h0
        · exact ⟨g, h1, fun _ => Iff.rfl⟩
        · refine ⟨neg g, cert1_neg h0, fun ρ => ?_⟩
          rw [restr_neg]
          exact ⟨low_of_neg, low_neg⟩
      have hsw := hS V w t l f hf1
      have hbadeq : (Finset.univ.filter fun ρ : Restr V =>
          Fintype.card (Stars ρ) = l ∧ ¬ Low t (restr ρ f)) = bad g := by
        ext ρ
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, hfbad ρ]
      have hsw' : (bad g).card * (Fintype.card V - l) ^ t ≤ R.card * (8 * w * l) ^ t := by
        rw [← hbadeq]; convert hsw using 2
      have hpow : (8 * w * l) ^ t * 2 ^ t ≤ (Fintype.card V - l) ^ t := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by nlinarith [hwl]) t
      by_cases h8 : 8 * w * l = 0
      · rw [h8, zero_pow (by omega), mul_zero] at hsw'
        have hb0 : (bad g).card = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hsw') with h | h
          · exact h
          · exact absurd h (by positivity)
        rw [hb0, zero_mul]; exact Nat.zero_le _
      · have hpos : 0 < (8 * w * l) ^ t := by positivity
        have : (bad g).card * 2 ^ t * (8 * w * l) ^ t ≤ R.card * (8 * w * l) ^ t := by
          calc (bad g).card * 2 ^ t * (8 * w * l) ^ t
              = (bad g).card * ((8 * w * l) ^ t * 2 ^ t) := by ring
            _ ≤ (bad g).card * (Fintype.card V - l) ^ t := Nat.mul_le_mul_left _ hpow
            _ ≤ R.card * (8 * w * l) ^ t := hsw'
        exact Nat.le_of_mul_le_mul_right this hpos

    have hG2card : G2.card < 2 ^ t := lt_of_le_of_lt (Finset.card_filter_le _ _) hcard
    have hunion : (G2.biUnion bad).card < R.card := by
      have h1 : (G2.biUnion bad).card * 2 ^ t ≤ G2.card * R.card := by
        calc (G2.biUnion bad).card * 2 ^ t
            ≤ (∑ g ∈ G2, (bad g).card) * 2 ^ t :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ g ∈ G2, (bad g).card * 2 ^ t := by rw [Finset.sum_mul]
          _ ≤ ∑ _g ∈ G2, R.card := Finset.sum_le_sum hsmall
          _ = G2.card * R.card := by rw [Finset.sum_const, smul_eq_mul]
      have h2 : G2.card * R.card < 2 ^ t * R.card := Nat.mul_lt_mul_of_pos_right hG2card hRpos
      have h3 : (G2.biUnion bad).card * 2 ^ t < R.card * 2 ^ t := by
        rw [mul_comm R.card]; exact lt_of_le_of_lt h1 h2
      exact Nat.lt_of_mul_lt_mul_right h3
    obtain ⟨ρ, hρR, hρbad⟩ : ∃ ρ ∈ R, ρ ∉ G2.biUnion bad := by
      by_contra hcon
      push_neg at hcon
      exact absurd (Finset.card_le_card (fun ρ hρ => hcon ρ hρ)) (not_le.mpr hunion)
    have hρl : Fintype.card (Stars ρ) = l := by
      have := (Finset.mem_filter.mp hρR).2
      convert this
    refine ⟨ρ, hρl, fun g hg h2 => ?_⟩
    by_contra hlow
    apply hρbad
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, h2⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlow⟩
    convert hρl

theorem roundOfSwitching : RoundOfSwitching := by
  intro hS V _ _ w t k l G lev ht hwt hk hG hcard hl hwl
  obtain ⟨ρ, hρl, hgood⟩ := exists_good hS V w t k l G lev ht hwt hG hcard hl hwl

  let G3 : Finset (BF V) := G.filter fun g => 3 ≤ lev g
  let G' : Finset (BF (Stars ρ)) := G3.image (restr ρ)

  let P : BF (Stars ρ) → ℕ → Prop := fun h n => ∃ g ∈ G, 3 ≤ lev g ∧ restr ρ g = h ∧ lev g = n
  let lev' : BF (Stars ρ) → ℕ := fun h =>
    if hh : ∃ n, P h n then Nat.find hh - 1 else 0
  have hmemG' : ∀ g ∈ G, 3 ≤ lev g → restr ρ g ∈ G' := fun g hg h3 =>
    Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, h3⟩, rfl⟩
  have hlev'le : ∀ g ∈ G, 3 ≤ lev g → lev' (restr ρ g) ≤ lev g - 1 := by
    intro g hg h3
    have hh : ∃ n, P (restr ρ g) n := ⟨lev g, g, hg, h3, rfl, rfl⟩
    have hmin : Nat.find hh ≤ lev g := Nat.find_min' hh ⟨g, hg, h3, rfl, rfl⟩
    show (if hh : ∃ n, P (restr ρ g) n then Nat.find hh - 1 else 0) ≤ lev g - 1
    rw [dif_pos hh]; omega
  have hlast : ∀ f : BF V, (f ∈ G ∨ Low w f) → (restr ρ f ∈ G' ∨ Low t (restr ρ f)) := by
    intro f hf
    rcases hf with hf | hf
    · by_cases h3 : 3 ≤ lev f
      · exact Or.inl (hmemG' f hf h3)
      · exact Or.inr (hgood f hf (by omega))
    · exact Or.inr (low_restr ρ (low_mono hwt hf))
  refine ⟨ρ, G', lev', hρl, ?_, ?_, hlast⟩
  · exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  · intro h hh'
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hh'
    have hg0G : g0 ∈ G := (Finset.mem_filter.mp hg0).1
    have hg03 : 3 ≤ lev g0 := (Finset.mem_filter.mp hg0).2
    have hh : ∃ n, P (restr ρ g0) n := ⟨lev g0, g0, hg0G, hg03, rfl, rfl⟩
    obtain ⟨g, hgG, hg3, hgeq, hglev⟩ := Nat.find_spec hh
    have hlev'eq : lev' (restr ρ g0) = lev g - 1 := by
      show (if hh : ∃ n, P (restr ρ g0) n then Nat.find hh - 1 else 0) = lev g - 1
      rw [dif_pos hh, hglev]
    obtain ⟨-, hgk, I, hI, hform⟩ := hG g hgG
    refine ⟨by rw [hlev'eq]; omega, by rw [hlev'eq]; omega, (restr ρ) '' I, ?_, ?_⟩
    · rintro h' ⟨i, hi, rfl⟩
      rcases hI i hi with ⟨hiG, hilt⟩ | hlow
      · by_cases h3 : 3 ≤ lev i
        · left
          refine ⟨hmemG' i hiG h3, ?_⟩
          have := hlev'le i hiG h3
          rw [hlev'eq]; omega
        · exact Or.inr (hgood i hiG (by omega))
      · exact Or.inr (low_restr ρ (low_mono hwt hlow))
    · rw [← hgeq]
      rcases hform with hor | hand
      · left
        intro y
        show g (fill ρ y) = true ↔ _
        rw [hor]
        constructor
        · rintro ⟨i, hi, hix⟩
          exact ⟨restr ρ i, ⟨i, hi, rfl⟩, hix⟩
        · rintro ⟨h', ⟨i, hi, rfl⟩, hix⟩
          exact ⟨i, hi, hix⟩
      · right
        intro y
        show g (fill ρ y) = true ↔ _
        rw [hand]
        constructor
        · rintro hall h' ⟨i, hi, rfl⟩
          exact hall i hi
        · intro hall i hi
          exact hall (restr ρ i) ⟨i, hi, rfl⟩

end Round

namespace Core

variable {n : ℕ}

abbrev Lit (n : ℕ) := Fin n × Bool

abbrev Term (n : ℕ) := List (Lit n)

abbrev DNF (n : ℕ) := List (Term n)

abbrev Restr (n : ℕ) := Fin n → Option Bool

def stars (ρ : Restr n) : ℕ := (Finset.univ.filter fun v => ρ v = none).card

def R (n l : ℕ) : Finset (Restr n) := Finset.univ.filter fun ρ => stars ρ = l

def Term.eval (T : Term n) (x : Fin n → Bool) : Bool := T.all fun p => x p.1 == p.2

def DNF.eval (F : DNF n) (x : Fin n → Bool) : Bool := F.any fun T => T.eval x

def Compat (ρ : Restr n) (x : Fin n → Bool) : Prop := ∀ v b, ρ v = some b → x v = b

def Term.Dead (T : Term n) (ρ : Restr n) : Prop :=
  ∃ p ∈ T, ρ p.1 = some (!p.2) ∨ (p.1, !p.2) ∈ T

instance (T : Term n) (ρ : Restr n) : Decidable (T.Dead ρ) := by
  unfold Term.Dead; infer_instance

def Term.free (T : Term n) (ρ : Restr n) : List (Fin n) :=
  ((T.map Prod.fst).dedup).filter fun v => ρ v = none

def firstLive (F : DNF n) (ρ : Restr n) : Option (Term n) :=
  F.find? fun T => decide (¬ T.Dead ρ)

def ext (ρ : Restr n) (V : List (Fin n)) (f : Fin n → Bool) : Restr n :=
  fun v => if v ∈ V then some (f v) else ρ v

def cdtAux : ℕ → DNF n → Restr n → ℕ
  | 0, _, _ => 0
  | k + 1, F, ρ =>
    match firstLive F ρ with
    | none => 0
    | some T =>
      if T.free ρ = [] then 0
      else (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π)

def cdt (F : DNF n) (ρ : Restr n) : ℕ := cdtAux n F ρ

def bad (F : DNF n) (l t : ℕ) : Finset (Restr n) := (R n l).filter fun ρ => t ≤ cdt F ρ

theorem cdtAux_zero (F : DNF n) (ρ : Restr n) : cdtAux 0 F ρ = 0 := rfl

theorem cdtAux_succ_none {k : ℕ} {F : DNF n} {ρ : Restr n} (h : firstLive F ρ = none) :
    cdtAux (k + 1) F ρ = 0 := by
  simp only [cdtAux, h]

theorem cdtAux_succ_some {k : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) :
    cdtAux (k + 1) F ρ = if T.free ρ = [] then 0
      else (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) := by
  simp only [cdtAux, h]

theorem firstLive_mem {F : DNF n} {ρ : Restr n} {T : Term n} (h : firstLive F ρ = some T) :
    T ∈ F := List.mem_of_find?_eq_some h

theorem firstLive_not_dead {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) : ¬ T.Dead ρ := by
  have := List.find?_some h
  simpa using this

theorem mem_free {T : Term n} {ρ : Restr n} {v : Fin n} :
    v ∈ T.free ρ ↔ (∃ b, (v, b) ∈ T) ∧ ρ v = none := by
  simp [Term.free, List.mem_filter]

theorem free_nodup (T : Term n) (ρ : Restr n) : (T.free ρ).Nodup :=
  (List.nodup_dedup _).filter _

theorem free_star {T : Term n} {ρ : Restr n} {v : Fin n} (h : v ∈ T.free ρ) : ρ v = none :=
  (mem_free.1 h).2

theorem ext_of_mem {ρ : Restr n} {V : List (Fin n)} {f : Fin n → Bool} {v : Fin n}
    (h : v ∈ V) : ext ρ V f v = some (f v) := by simp [ext, h]

theorem ext_of_not_mem {ρ : Restr n} {V : List (Fin n)} {f : Fin n → Bool} {v : Fin n}
    (h : v ∉ V) : ext ρ V f v = ρ v := by simp [ext, h]

theorem ext_nil (ρ : Restr n) (f : Fin n → Bool) : ext ρ [] f = ρ := by
  funext v; simp [ext]

theorem ext_congr {ρ : Restr n} {V : List (Fin n)} {f g : Fin n → Bool}
    (h : ∀ v ∈ V, f v = g v) : ext ρ V f = ext ρ V g := by
  funext v
  by_cases hv : v ∈ V
  · simp [ext, hv, h v hv]
  · simp [ext, hv]

theorem stars_ext {ρ : Restr n} {V : List (Fin n)} (f : Fin n → Bool) (hV : V.Nodup)
    (hs : ∀ v ∈ V, ρ v = none) : stars (ext ρ V f) + V.length = stars ρ := by
  classical
  unfold stars
  have h1 : (Finset.univ.filter fun v => ext ρ V f v = none)
      = (Finset.univ.filter fun v => ρ v = none) \ V.toFinset := by
    ext v
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, List.mem_toFinset]
    by_cases hv : v ∈ V
    · simp [ext, hv]
    · simp [ext, hv]
  have h2 : V.toFinset ⊆ Finset.univ.filter fun v => ρ v = none := by
    intro v hv
    simp only [List.mem_toFinset] at hv
    simp [hs v hv]
  rw [h1, Finset.card_sdiff_of_subset h2, List.toFinset_card_of_nodup hV]
  have := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup hV] at this
  omega

theorem stars_ext_fixed {ρ : Restr n} {V : List (Fin n)} (f : Fin n → Bool)
    (hs : ∀ v ∈ V, ρ v ≠ none) : stars (ext ρ V f) = stars ρ := by
  unfold stars
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases hv : v ∈ V
  · simp [ext, hv, hs v hv]
  · simp [ext, hv]

theorem stars_le (ρ : Restr n) : stars ρ ≤ n := by
  unfold stars
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem dead_mono {T : Term n} {ρ θ : Restr n} (h : ∀ v b, ρ v = some b → θ v = some b)
    (hd : T.Dead ρ) : T.Dead θ := by
  obtain ⟨p, hp, h1 | h2⟩ := hd
  · exact ⟨p, hp, Or.inl (h _ _ h1)⟩
  · exact ⟨p, hp, Or.inr h2⟩

theorem firstLive_of_mono {F : DNF n} {ρ θ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) (hm : ∀ T' : Term n, T'.Dead ρ → T'.Dead θ)
    (hT : ¬ T.Dead θ) : firstLive F θ = some T := by
  unfold firstLive at h ⊢
  induction F with
  | nil => simp at h
  | cons A F ih =>
    rw [List.find?_cons] at h ⊢
    by_cases hA : A.Dead ρ
    · have hA' : A.Dead θ := hm A hA
      simp only [hA, not_true_eq_false, decide_false] at h
      simp only [hA', not_true_eq_false, decide_false]
      exact ih h
    · simp only [hA, not_false_eq_true, decide_true, Option.some.injEq] at h
      subst h
      simp [hT]

end Core

namespace Core

variable {n : ℕ}

def Term.sat (T : Term n) : Fin n → Bool := fun v =>
  match T.find? (fun p => decide (p.1 = v)) with
  | some p => p.2
  | none => false

theorem sat_of_mem {T : Term n} {ρ : Restr n} (hT : ¬ T.Dead ρ) {v : Fin n} {b : Bool}
    (h : (v, b) ∈ T) : T.sat v = b := by
  unfold Term.sat
  cases hf : T.find? (fun p => decide (p.1 = v)) with
  | none =>
    have := List.find?_eq_none.1 hf (v, b) h
    simp at this
  | some p =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hp
    show p.2 = b
    by_contra hne
    apply hT
    refine ⟨(v, b), h, Or.inr ?_⟩
    have : p = (v, !b) := by
      refine Prod.ext hp ?_
      show p.2 = !b
      cases hb : p.2 <;> cases b <;> simp_all
    rw [← this]; exact hm

def pos (T : Term n) (v : Fin n) : ℕ := T.findIdx (fun p => decide (p.1 = v))

theorem pos_lt {T : Term n} {v : Fin n} (h : ∃ b, (v, b) ∈ T) : pos T v < T.length := by
  obtain ⟨b, hb⟩ := h
  exact List.findIdx_lt_length_of_exists ⟨(v, b), hb, by simp⟩

theorem getElem?_pos {T : Term n} {v : Fin n} (h : ∃ b, (v, b) ∈ T) :
    (T[pos T v]?).map Prod.fst = some v := by
  have hlt := pos_lt h
  have := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at this
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some this

def codeBlock (T : Term n) (π : Fin n → Bool) : List (Fin n) → List (ℕ × Bool × Bool)
  | [] => []
  | [v] => [(pos T v, π v, true)]
  | v :: v' :: V => (pos T v, π v, false) :: codeBlock T π (v' :: V)

theorem codeBlock_length (T : Term n) (π : Fin n → Bool) :
    ∀ V : List (Fin n), (codeBlock T π V).length = V.length
  | [] => rfl
  | [_] => rfl
  | _ :: v' :: V => by
    simp only [codeBlock, List.length_cons, codeBlock_length T π (v' :: V)]

theorem codeBlock_fst_lt (T : Term n) (π : Fin n → Bool) :
    ∀ V : List (Fin n), (∀ v ∈ V, ∃ b, (v, b) ∈ T) → ∀ e ∈ codeBlock T π V, e.1 < T.length
  | [], _, e, he => by simp [codeBlock] at he
  | [v], hV, e, he => by
    simp only [codeBlock, List.mem_singleton] at he
    subst he
    exact pos_lt (hV v (by simp))
  | v :: v' :: V, hV, e, he => by
    simp only [codeBlock, List.mem_cons] at he
    rcases he with rfl | he
    · exact pos_lt (hV v (by simp))
    · exact codeBlock_fst_lt T π (v' :: V) (fun u hu => hV u (by simp [List.mem_cons] at hu ⊢; tauto)) e
        (by simpa [List.mem_cons] using he)

theorem codeBlock_inj (T : Term n) (π π₂ : Fin n → Bool) :
    ∀ (V V₂ : List (Fin n)) (c c₂ : List (ℕ × Bool × Bool)), V ≠ [] → V₂ ≠ [] →
      codeBlock T π V ++ c = codeBlock T π₂ V₂ ++ c₂ →
      V.map (fun v => (pos T v, π v)) = V₂.map (fun v => (pos T v, π₂ v)) ∧ c = c₂
  | [], _, _, _, h, _, _ => absurd rfl h
  | _ :: _, [], _, _, _, h, _ => absurd rfl h
  | [v], [v₂], c, c₂, _, _, h => by
    simp only [codeBlock, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [h1, h2, h3]
  | [v], v₂ :: v₂' :: W, c, c₂, _, _, h => by
    simp [codeBlock] at h
  | v :: v' :: V, [v₂], c, c₂, _, _, h => by
    simp [codeBlock] at h
  | v :: v' :: V, v₂ :: v₂' :: W, c, c₂, _, _, h => by
    simp only [codeBlock, List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := codeBlock_inj T π π₂ (v' :: V) (v₂' :: W) c c₂ (by simp) (by simp) h3
    refine ⟨?_, ih.2⟩
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨h1, h2⟩, by simpa using ih.1⟩

theorem eq_of_map_pos {T : Term n} {π π₂ : Fin n → Bool} :
    ∀ {V V₂ : List (Fin n)}, (∀ v ∈ V, ∃ b, (v, b) ∈ T) → (∀ v ∈ V₂, ∃ b, (v, b) ∈ T) →
      V.map (fun v => (pos T v, π v)) = V₂.map (fun v => (pos T v, π₂ v)) →
      V = V₂ ∧ ∀ v ∈ V, π v = π₂ v
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | v :: V, v₂ :: V₂, hV, hV₂, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hv : v = v₂ := by
      have a := getElem?_pos (hV v (by simp))
      have b := getElem?_pos (hV₂ v₂ (by simp))
      rw [h1] at a
      rw [a] at b
      exact Option.some.inj b
    subst hv
    have ih := eq_of_map_pos (fun u hu => hV u (by simp [hu])) (fun u hu => hV₂ u (by simp [hu])) h3
    refine ⟨by rw [ih.1], ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h2
    · exact ih.2 u hu

open Classical in

noncomputable def pick (k m : ℕ) (F : DNF n) (ρ : Restr n) (V : List (Fin n)) : Fin n → Bool :=
  if h : ∃ π : Fin n → Bool, m ≤ cdtAux k F (ext ρ V π) then h.choose else fun _ => false

theorem pick_spec {k m : ℕ} {F : DNF n} {ρ : Restr n} {V : List (Fin n)}
    (h : m ≤ Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ V π)) :
    m ≤ cdtAux k F (ext ρ V (pick k m F ρ V)) := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun π : Fin n → Bool => cdtAux k F (ext ρ V π))
  have hex : ∃ π : Fin n → Bool, m ≤ cdtAux k F (ext ρ V π) := ⟨π, hπ ▸ h⟩
  unfold pick
  rw [dif_pos hex]
  exact hex.choose_spec

noncomputable def enc : ℕ → ℕ → DNF n → Restr n → Restr n × List (ℕ × Bool × Bool)
  | 0, _, _, ρ => (ρ, [])
  | k + 1, s, F, ρ =>
    match firstLive F ρ with
    | none => (ρ, [])
    | some T =>
      if s ≤ (T.free ρ).length then
        (ext ρ ((T.free ρ).take s) T.sat, codeBlock T (fun _ => false) ((T.free ρ).take s))
      else
        (ext (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1
          (T.free ρ) T.sat,
         codeBlock T (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) (T.free ρ) ++
          (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).2)

theorem enc_zero (s : ℕ) (F : DNF n) (ρ : Restr n) : enc 0 s F ρ = (ρ, []) := rfl

theorem enc_succ_none {k s : ℕ} {F : DNF n} {ρ : Restr n} (h : firstLive F ρ = none) :
    enc (k + 1) s F ρ = (ρ, []) := by
  simp only [enc, h]

theorem enc_succ_some {k s : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) :
    enc (k + 1) s F ρ =
      if s ≤ (T.free ρ).length then
        (ext ρ ((T.free ρ).take s) T.sat, codeBlock T (fun _ => false) ((T.free ρ).take s))
      else
        (ext (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1
          (T.free ρ) T.sat,
         codeBlock T (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) (T.free ρ) ++
          (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).2) := by
  simp only [enc, h]

theorem bad_unfold {k s : ℕ} {F : DNF n} {ρ : Restr n} (hs : 1 ≤ s)
    (hb : s ≤ cdtAux (k + 1) F ρ) :
    ∃ T, firstLive F ρ = some T ∧ T.free ρ ≠ [] ∧
      s ≤ (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) := by
  cases hf : firstLive F ρ with
  | none => rw [cdtAux_succ_none hf] at hb; omega
  | some T =>
    rw [cdtAux_succ_some hf] at hb
    by_cases hV : T.free ρ = []
    · rw [if_pos hV] at hb; omega
    · rw [if_neg hV] at hb; exact ⟨T, rfl, hV, hb⟩

theorem free_sub {T : Term n} {ρ : Restr n} : ∀ v ∈ T.free ρ, ∃ b, (v, b) ∈ T :=
  fun _ hv => (mem_free.1 hv).1

theorem enc_extends : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n) (v : Fin n) (b : Bool),
    ρ v = some b → (enc k s F ρ).1 v = some b
  | 0, _, _, _, _, _, h => h
  | k + 1, s, F, ρ, v, b, h => by
    cases hf : firstLive F ρ with
    | none => rw [enc_succ_none hf]; exact h
    | some T =>
      rw [enc_succ_some hf]
      have hv : v ∉ T.free ρ := fun hv => by rw [free_star hv] at h; cases h
      split_ifs with hle
      · show ext ρ ((T.free ρ).take s) T.sat v = some b
        rw [ext_of_not_mem (fun hv' => hv (List.mem_of_mem_take hv'))]; exact h
      · show ext _ (T.free ρ) T.sat v = some b
        rw [ext_of_not_mem hv]
        exact enc_extends k _ F _ v b (by rw [ext_of_not_mem hv]; exact h)

theorem enc_s_zero (k : ℕ) (F : DNF n) (ρ : Restr n) : enc k 0 F ρ = (ρ, []) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases hf : firstLive F ρ with
    | none => exact enc_succ_none hf
    | some T => rw [enc_succ_some hf]; simp [ext_nil, codeBlock]

theorem enc_stars : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n), s ≤ cdtAux k F ρ →
    stars (enc k s F ρ).1 + s = stars ρ := by
  intro k
  induction k with
  | zero =>
    intro s F ρ hb
    rw [cdtAux_zero] at hb
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro s F ρ hb
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [enc_s_zero]; rfl
    · obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
      rw [enc_succ_some hf]
      split_ifs with hle
      · have := stars_ext (ρ := ρ) T.sat ((free_nodup T ρ).sublist (List.take_sublist s _))
          (fun v hv => free_star (List.mem_of_mem_take hv))
        rw [List.length_take, Nat.min_eq_left hle] at this
        exact this
      · have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
          (V := T.free ρ) (by omega)
        have h1 := ih _ F _ hp
        have h2 := stars_ext (ρ := ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ))
          (free_nodup T ρ) (fun v hv => free_star hv)
        have h3 := stars_ext_fixed (ρ := (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1)
          (V := T.free ρ) T.sat (fun v hv => by
            rw [enc_extends k _ F _ v _ (ext_of_mem hv)]; simp)
        show stars (ext _ (T.free ρ) T.sat) + s = stars ρ
        rw [h3]; omega

theorem enc_code_length : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n), s ≤ cdtAux k F ρ →
    (enc k s F ρ).2.length = s := by
  intro k
  induction k with
  | zero =>
    intro s F ρ hb
    rw [cdtAux_zero] at hb
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro s F ρ hb
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [enc_s_zero]; rfl
    · obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
      rw [enc_succ_some hf]
      split_ifs with hle
      · show (codeBlock T _ ((T.free ρ).take s)).length = s
        rw [codeBlock_length, List.length_take, Nat.min_eq_left hle]
      · have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
          (V := T.free ρ) (by omega)
        have h1 := ih _ F _ hp
        show (codeBlock T _ (T.free ρ) ++ _).length = s
        rw [List.length_append, codeBlock_length, h1]; omega

theorem enc_code_lt {w : ℕ} : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n),
    (∀ T ∈ F, T.length ≤ w) → ∀ e ∈ (enc k s F ρ).2, e.1 < w
  | 0, _, _, _, _, e, he => by simp [enc_zero] at he
  | k + 1, s, F, ρ, hw, e, he => by
    cases hf : firstLive F ρ with
    | none => rw [enc_succ_none hf] at he; simp at he
    | some T =>
      rw [enc_succ_some hf] at he
      have hT := hw T (firstLive_mem hf)
      split_ifs at he with hle
      · exact lt_of_lt_of_le (codeBlock_fst_lt T _ _
          (fun v hv => free_sub v (List.mem_of_mem_take hv)) e he) hT
      · rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (codeBlock_fst_lt T _ _ free_sub e he) hT
        · exact enc_code_lt k _ F _ hw e he

theorem enc_firstLive {k s : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (hf : firstLive F ρ = some T) : firstLive F (enc (k + 1) s F ρ).1 = some T := by
  have hnd := firstLive_not_dead hf
  refine firstLive_of_mono hf (fun T' => dead_mono (enc_extends (k + 1) s F ρ)) ?_
  rintro ⟨p, hp, h1 | h2⟩
  · cases hρ : ρ p.1 with
    | some c =>
      rw [enc_extends (k + 1) s F ρ p.1 c hρ] at h1
      exact hnd ⟨p, hp, Or.inl (by rw [hρ]; exact h1)⟩
    | none =>
      have hmem : p.1 ∈ T.free ρ := mem_free.2 ⟨⟨p.2, hp⟩, hρ⟩
      have hsat : T.sat p.1 = p.2 := sat_of_mem hnd (v := p.1) (b := p.2) hp
      rw [enc_succ_some hf] at h1
      split_ifs at h1 with hle
      · change ext ρ ((T.free ρ).take s) T.sat p.1 = some (!p.2) at h1
        by_cases hv : p.1 ∈ (T.free ρ).take s
        · rw [ext_of_mem hv, hsat] at h1
          cases hb : p.2 <;> simp [hb] at h1
        · rw [ext_of_not_mem hv, hρ] at h1; cases h1
      · change ext _ (T.free ρ) T.sat p.1 = some (!p.2) at h1
        rw [ext_of_mem hmem, hsat] at h1
        cases hb : p.2 <;> simp [hb] at h1
  · exact hnd ⟨p, hp, Or.inr h2⟩

theorem enc_inj : ∀ (k s : ℕ) (F : DNF n) (ρ ρ₂ : Restr n), 1 ≤ s → s ≤ cdtAux k F ρ →
    s ≤ cdtAux k F ρ₂ → enc k s F ρ = enc k s F ρ₂ → ρ = ρ₂ := by
  intro k
  induction k with
  | zero =>
    intro s F ρ ρ₂ hs hb _ _
    rw [cdtAux_zero] at hb; omega
  | succ k ih =>
    intro s F ρ ρ₂ hs hb hb₂ he
    obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
    obtain ⟨T₂, hf₂, hV₂, hb₂'⟩ := bad_unfold hs hb₂
    have hTT : T = T₂ := by
      have a := enc_firstLive (k := k) (s := s) hf
      have b := enc_firstLive (k := k) (s := s) hf₂
      rw [he] at a
      rw [a] at b
      exact Option.some.inj b
    subst hTT
    rw [enc_succ_some hf, enc_succ_some hf₂] at he
    by_cases hle : s ≤ (T.free ρ).length <;> by_cases hle₂ : s ≤ (T.free ρ₂).length
    · rw [if_pos hle, if_pos hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne : (T.free ρ).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle] at this
        simp at this; omega
      have hne₂ : (T.free ρ₂).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle₂] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ [] [] hne hne₂ (by simpa using hec)
      have h2 := eq_of_map_pos (fun v hv => free_sub v (List.mem_of_mem_take hv))
        (fun v hv => free_sub v (List.mem_of_mem_take hv)) h1.1
      funext v
      by_cases hv : v ∈ (T.free ρ).take s
      · have hv₂ : v ∈ (T.free ρ₂).take s := h2.1 ▸ hv
        rw [free_star (List.mem_of_mem_take hv), free_star (List.mem_of_mem_take hv₂)]
      · have hv₂ : v ∉ (T.free ρ₂).take s := fun h => hv (h2.1 ▸ h)
        have := congrFun heθ v
        rwa [ext_of_not_mem hv, ext_of_not_mem hv₂] at this
    · rw [if_pos hle, if_neg hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne : (T.free ρ).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ [] _ hne hV₂ (by simpa using hec)
      have := congrArg List.length h1.1
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle] at this
      omega
    · rw [if_neg hle, if_pos hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne₂ : (T.free ρ₂).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle₂] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ _ [] hV hne₂ (by simpa using hec)
      have := congrArg List.length h1.1
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle₂] at this
      omega
    · rw [if_neg hle, if_neg hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have h1 := codeBlock_inj T _ _ _ _ _ _ hV hV₂ hec
      have h2 := eq_of_map_pos free_sub free_sub h1.1
      have hVV : T.free ρ₂ = T.free ρ := h2.1.symm
      rw [hVV] at heθ h1 hle₂ hb₂'
      have hπ : ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ₂ (T.free ρ))
          = ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) := by
        apply ext_congr
        intro v hv
        have := h2.2 v hv
        rw [hVV] at this
        exact this.symm
      have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
        (V := T.free ρ) (by omega)
      have hp₂ := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ₂)
        (V := T.free ρ) (by omega)
      rw [hπ] at hp₂ heθ
      rw [hπ] at h1
      have hr : enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))
          = enc k (s - (T.free ρ).length) F
            (ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ))) := by
        refine Prod.ext ?_ h1.2
        funext v
        by_cases hv : v ∈ T.free ρ
        · rw [enc_extends k _ F _ v _ (ext_of_mem hv), enc_extends k _ F _ v _ (ext_of_mem hv)]
        · have := congrFun heθ v
          rwa [ext_of_not_mem hv, ext_of_not_mem hv] at this
      have hee := ih _ F _ _ (by omega) hp hp₂ hr
      funext v
      by_cases hv : v ∈ T.free ρ
      · have hv₂ : v ∈ T.free ρ₂ := by rw [hVV]; exact hv
        rw [free_star hv, free_star hv₂]
      · have := congrFun hee v
        rwa [ext_of_not_mem hv, ext_of_not_mem hv] at this

end Core

namespace Core

variable {n : ℕ}

theorem card_R (n l : ℕ) : (R n l).card = n.choose l * 2 ^ (n - l) := by
  classical
  let g : Finset (Fin n) → Fin n → Finset (Option Bool) :=
    fun S v => if v ∈ S then {none} else {some true, some false}
  have hmem : ∀ (S : Finset (Fin n)) (ρ : Restr n),
      ρ ∈ Fintype.piFinset (g S) ↔ ∀ v, ρ v = none ↔ v ∈ S := by
    intro S ρ
    rw [Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ S
    · simp [g, hv]
    · cases h : ρ v with
      | none => simp [g, hv]
      | some b => cases b <;> simp [g, hv]
  have hR : R n l = (Finset.powersetCard l (Finset.univ : Finset (Fin n))).biUnion
      fun S => Fintype.piFinset (g S) := by
    ext ρ
    rw [Finset.mem_biUnion]
    constructor
    · intro h
      have hl : stars ρ = l := by simpa [R] using h
      refine ⟨Finset.univ.filter fun v => ρ v = none, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hl⟩
      · rw [hmem]; intro v; rw [Finset.mem_filter]; simp
    · rintro ⟨S, hS, hρ⟩
      rw [Finset.mem_powersetCard] at hS
      rw [hmem] at hρ
      have : (Finset.univ.filter fun v => ρ v = none) = S := by
        ext v; rw [Finset.mem_filter]; simp [hρ v]
      have hl : stars ρ = l := by unfold stars; rw [this]; exact hS.2
      simpa [R] using hl
  have hdisj : ((Finset.powersetCard l (Finset.univ : Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      fun S => Fintype.piFinset (g S) := by
    intro S _ S' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ h1 h2
    rw [hmem] at h1 h2
    exact hne (by ext v; rw [← h1 v, ← h2 v])
  have hcard : ∀ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin n)),
      (Fintype.piFinset (g S)).card = 2 ^ (n - l) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Fintype.card_piFinset]
    have h1 : ∀ v : Fin n, (g S v).card = if v ∈ S then 1 else 2 := by
      intro v; by_cases hv : v ∈ S <;> simp [g, hv]
    simp only [h1]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have : (Finset.univ.filter fun v => v ∉ S) = Sᶜ := by
      ext v; simp
    rw [this, Finset.card_compl, hS.2, Fintype.card_fin]
  rw [hR, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem mem_R {ρ : Restr n} {l : ℕ} : ρ ∈ R n l ↔ stars ρ = l := by
  simp [R]

def codes (w t : ℕ) : Finset (List (ℕ × Bool × Bool)) :=
  (Finset.univ : Finset (List.Vector (Fin w × Bool × Bool) t)).image
    fun v => v.toList.map fun e => (e.1.val, e.2)

theorem card_codes (w t : ℕ) : (codes w t).card ≤ (4 * w) ^ t := by
  unfold codes
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_univ, card_vector]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  apply le_of_eq; ring

theorem pmap_back {w : ℕ} : ∀ (c : List (ℕ × Bool × Bool)) (h : ∀ e ∈ c, e.1 < w),
    (c.pmap (fun e he => ((⟨e.1, he⟩ : Fin w), e.2)) h).map (fun e => (e.1.val, e.2)) = c
  | [], _ => rfl
  | a :: c, h => by
    simp only [List.pmap, List.map_cons, List.cons.injEq, true_and]
    exact pmap_back c (fun e he => h e (List.mem_cons_of_mem _ he))

theorem mem_codes {w t : ℕ} {c : List (ℕ × Bool × Bool)} (hl : c.length = t)
    (h : ∀ e ∈ c, e.1 < w) : c ∈ codes w t := by
  unfold codes
  rw [Finset.mem_image]
  refine ⟨⟨c.pmap (fun e he => ((⟨e.1, he⟩ : Fin w), e.2)) h, by simp [hl]⟩,
    Finset.mem_univ _, ?_⟩
  exact pmap_back c h

theorem card_bad_aux (F : DNF n) (w : ℕ) (hw : ∀ T ∈ F, T.length ≤ w) (k l t : ℕ)
    (ht : 1 ≤ t) :
    ((R n l).filter fun ρ => t ≤ cdtAux k F ρ).card ≤ (R n (l - t)).card * (4 * w) ^ t := by
  have h1 : ((R n l).filter fun ρ => t ≤ cdtAux k F ρ).card ≤
      ((R n (l - t)) ×ˢ (codes w t)).card := by
    refine Finset.card_le_card_of_injOn (fun ρ => enc k t F ρ) ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_coe, Finset.mem_filter] at hρ
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨?_, mem_codes (enc_code_length k t F ρ hρ.2) (enc_code_lt k t F ρ hw)⟩
      rw [mem_R]
      have := enc_stars k t F ρ hρ.2
      rw [mem_R.1 hρ.1] at this
      show stars (enc k t F ρ).1 = l - t
      omega
    · intro ρ hρ ρ₂ hρ₂ he
      rw [Finset.mem_coe, Finset.mem_filter] at hρ hρ₂
      exact enc_inj k t F ρ ρ₂ ht hρ.2 hρ₂.2 he
  rw [Finset.card_product] at h1
  exact le_trans h1 (Nat.mul_le_mul_left _ (card_codes w t))

theorem card_bad (F : DNF n) (w : ℕ) (hw : ∀ T ∈ F, T.length ≤ w) (l t : ℕ) (ht : 1 ≤ t) :
    (bad F l t).card ≤ (R n (l - t)).card * (4 * w) ^ t :=
  card_bad_aux F w hw n l t ht

theorem le_of_mem_bad {F : DNF n} {l t : ℕ} {ρ : Restr n} (h : ρ ∈ bad F l t) : t ≤ l := by
  unfold bad at h
  rw [Finset.mem_filter] at h
  have := enc_stars n t F ρ h.2
  rw [mem_R.1 h.1] at this
  omega

theorem choose_step (n l : ℕ) : ∀ t, t ≤ l → n.choose (l - t) * (n - l) ^ t ≤ n.choose l * l ^ t
  | 0, _ => by simp
  | t + 1, h => by
    have ih := choose_step n l t (by omega)
    have e := Nat.choose_succ_right_eq n (l - (t + 1))
    have e1 : l - (t + 1) + 1 = l - t := by omega
    rw [e1] at e
    calc n.choose (l - (t + 1)) * (n - l) ^ (t + 1)
        = n.choose (l - (t + 1)) * (n - l) * (n - l) ^ t := by ring
      _ ≤ n.choose (l - (t + 1)) * (n - (l - (t + 1))) * (n - l) ^ t := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          omega
      _ = n.choose (l - t) * (l - t) * (n - l) ^ t := by rw [e]
      _ = (n.choose (l - t) * (n - l) ^ t) * (l - t) := by ring
      _ ≤ (n.choose l * l ^ t) * l := Nat.mul_le_mul ih (by omega)
      _ = n.choose l * l ^ (t + 1) := by ring

theorem card_bad_ratio (F : DNF n) (w : ℕ) (hw : ∀ T ∈ F, T.length ≤ w) (l t : ℕ) :
    (bad F l t).card * (n - l) ^ t ≤ (R n l).card * (8 * w * l) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero, mul_one]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  by_cases hne : (bad F l t).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp
  obtain ⟨ρ, hρ⟩ := hne
  have htl : t ≤ l := le_of_mem_bad hρ
  have hln : l ≤ n := by
    have h1 : ρ ∈ R n l := (Finset.mem_filter.1 hρ).1
    rw [mem_R] at h1
    rw [← h1]; exact stars_le ρ
  have h1 := card_bad F w hw l t ht
  rw [card_R] at h1
  rw [card_R]
  have h2 := choose_step n l t htl
  have e2 : n - (l - t) = n - l + t := by omega
  rw [e2, pow_add] at h1
  calc (bad F l t).card * (n - l) ^ t
      ≤ (n.choose (l - t) * (2 ^ (n - l) * 2 ^ t) * (4 * w) ^ t) * (n - l) ^ t :=
        Nat.mul_le_mul_right _ h1
    _ = (n.choose (l - t) * (n - l) ^ t) * (2 ^ (n - l) * 2 ^ t * (4 * w) ^ t) := by ring
    _ ≤ (n.choose l * l ^ t) * (2 ^ (n - l) * 2 ^ t * (4 * w) ^ t) :=
        Nat.mul_le_mul_right _ h2
    _ = n.choose l * 2 ^ (n - l) * (8 * w * l) ^ t := by
        have : (8 * w * l) ^ t = 2 ^ t * (4 * w) ^ t * l ^ t := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
        rw [this]; ring

theorem eval_false_of_dead {T : Term n} {ρ : Restr n} {x : Fin n → Bool} (hx : Compat ρ x)
    (hd : T.Dead ρ) : T.eval x = false := by
  unfold Term.eval
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  obtain ⟨p, hp, h1 | h2⟩ := hd
  · have := hall p hp
    rw [hx _ _ h1] at this
    cases hb : p.2 <;> simp [hb] at this
  · have a := hall p hp
    have b := hall _ h2
    simp only [beq_iff_eq] at a b
    rw [a] at b
    cases hb : p.2 <;> simp [hb] at b

theorem eval_false_of_firstLive_none {F : DNF n} {ρ : Restr n} {x : Fin n → Bool}
    (hx : Compat ρ x) (h : firstLive F ρ = none) : F.eval x = false := by
  unfold DNF.eval
  rw [Bool.eq_false_iff]
  intro hany
  rw [List.any_eq_true] at hany
  obtain ⟨T, hT, hTx⟩ := hany
  have := List.find?_eq_none.1 h T hT
  simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    not_not] at this
  rw [eval_false_of_dead hx this] at hTx
  cases hTx

theorem eval_true_of_live_closed {T : Term n} {ρ : Restr n} {x : Fin n → Bool}
    (hx : Compat ρ x) (hd : ¬ T.Dead ρ) (hfree : T.free ρ = []) : T.eval x = true := by
  unfold Term.eval
  rw [List.all_eq_true]
  intro p hp
  simp only [beq_iff_eq]
  cases hρ : ρ p.1 with
  | none =>
    have : p.1 ∈ T.free ρ := mem_free.2 ⟨⟨p.2, hp⟩, hρ⟩
    rw [hfree] at this; cases this
  | some c =>
    rw [hx _ _ hρ]
    by_contra hne
    apply hd
    refine ⟨p, hp, Or.inl ?_⟩
    rw [hρ]
    cases hb : p.2 <;> cases c <;> simp_all

theorem cert_of_cdtAux : ∀ (k : ℕ) (F : DNF n) (ρ : Restr n) (t : ℕ), stars ρ ≤ k →
    cdtAux k F ρ ≤ t → ∀ x, Compat ρ x → ∃ S : Finset (Fin n), S.card ≤ t ∧
      (∀ v ∈ S, ρ v = none) ∧
      ∀ y, Compat ρ y → (∀ v ∈ S, y v = x v) → F.eval y = F.eval x := by
  intro k
  induction k with
  | zero =>
    intro F ρ t hk _ x hx
    refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
    have hall : ∀ v, ρ v ≠ none := by
      intro v hv
      have : 0 < stars ρ := by
        unfold stars
        exact Finset.card_pos.2 ⟨v, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hv⟩⟩
      omega
    have : y = x := by
      funext v
      cases hρ : ρ v with
      | none => exact absurd hρ (hall v)
      | some b => rw [hy _ _ hρ, hx _ _ hρ]
    rw [this]
  | succ k ih =>
    intro F ρ t hk ht x hx
    cases hf : firstLive F ρ with
    | none =>
      refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
      rw [eval_false_of_firstLive_none hy hf, eval_false_of_firstLive_none hx hf]
    | some T =>
      have hTF := firstLive_mem hf
      have hnd := firstLive_not_dead hf
      by_cases hV : T.free ρ = []
      · refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
        have e1 : F.eval y = true := by
          unfold DNF.eval; rw [List.any_eq_true]
          exact ⟨T, hTF, eval_true_of_live_closed hy hnd hV⟩
        have e2 : F.eval x = true := by
          unfold DNF.eval; rw [List.any_eq_true]
          exact ⟨T, hTF, eval_true_of_live_closed hx hnd hV⟩
        rw [e1, e2]
      · rw [cdtAux_succ_some hf, if_neg hV] at ht
        have hsup : cdtAux k F (ext ρ (T.free ρ) x) ≤
            Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) :=
          Finset.le_sup (f := fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π))
            (Finset.mem_univ x)
        have hst := stars_ext (ρ := ρ) x (free_nodup T ρ) (fun v hv => free_star hv)
        have hpos : 0 < (T.free ρ).length := List.length_pos_iff.2 hV
        have hcx : Compat (ext ρ (T.free ρ) x) x := by
          intro v b hvb
          by_cases hv : v ∈ T.free ρ
          · rw [ext_of_mem hv] at hvb; exact Option.some.inj hvb
          · rw [ext_of_not_mem hv] at hvb; exact hx v b hvb
        obtain ⟨S, hS, hstar, hcert⟩ := ih F (ext ρ (T.free ρ) x) (t - (T.free ρ).length)
          (by omega) (by omega) x hcx
        classical
        refine ⟨(T.free ρ).toFinset ∪ S, ?_, ?_, ?_⟩
        · calc ((T.free ρ).toFinset ∪ S).card ≤ (T.free ρ).toFinset.card + S.card :=
              Finset.card_union_le _ _
            _ ≤ (T.free ρ).length + (t - (T.free ρ).length) :=
              Nat.add_le_add (List.toFinset_card_le _) hS
            _ ≤ t := by omega
        · intro v hv
          rcases Finset.mem_union.1 hv with hv | hv
          · exact free_star (List.mem_toFinset.1 hv)
          · have := hstar v hv
            by_cases hv' : v ∈ T.free ρ
            · rw [ext_of_mem hv'] at this; cases this
            · rwa [ext_of_not_mem hv'] at this
        · intro y hy hyx
          apply hcert y
          · intro v b hvb
            by_cases hv : v ∈ T.free ρ
            · rw [ext_of_mem hv] at hvb
              rw [hyx v (Finset.mem_union_left _ (List.mem_toFinset.2 hv))]
              exact Option.some.inj hvb
            · rw [ext_of_not_mem hv] at hvb; exact hy v b hvb
          · intro v hv; exact hyx v (Finset.mem_union_right _ hv)

theorem cert_of_cdt (F : DNF n) (ρ : Restr n) (t : ℕ) (h : cdt F ρ ≤ t) :
    ∀ x, Compat ρ x → ∃ S : Finset (Fin n), S.card ≤ t ∧ (∀ v ∈ S, ρ v = none) ∧
      ∀ y, Compat ρ y → (∀ v ∈ S, y v = x v) → F.eval y = F.eval x :=
  cert_of_cdtAux n F ρ t (stars_le ρ) h

end Core

namespace Core

open Plan

section
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def termOf (x : V → Bool) (S : Finset V) : Term (Fintype.card V) :=
  S.toList.map fun v => (Fintype.equivFin V v, x v)

theorem termOf_length (x : V → Bool) (S : Finset V) : (termOf x S).length = S.card := by
  simp [termOf]

theorem termOf_eval (x : V → Bool) (S : Finset V) (z : Fin (Fintype.card V) → Bool) :
    (termOf x S).eval z = true ↔ ∀ v ∈ S, z (Fintype.equivFin V v) = x v := by
  unfold termOf Term.eval
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have := h (Fintype.equivFin V v, x v) (List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩)
    simpa using this
  · intro h p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    simpa using h v (Finset.mem_toList.1 hv)

theorem exists_dnf {w : ℕ} {f : BF V} (hf : Cert1 w f) :
    ∃ F : DNF (Fintype.card V), (∀ T ∈ F, T.length ≤ w) ∧
      ∀ z : Fin (Fintype.card V) → Bool, F.eval z = f (fun v => z (Fintype.equivFin V v)) := by
  classical
  choose! S hS using hf
  refine ⟨(Finset.univ.filter fun x : V → Bool => f x = true).toList.map fun x => termOf x (S x),
    ?_, ?_⟩
  · intro T hT
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hT
    rw [Finset.mem_toList, Finset.mem_filter] at hx
    rw [termOf_length]; exact (hS x hx.2).1
  · intro z
    rw [Bool.eq_iff_iff]
    unfold DNF.eval
    rw [List.any_eq_true]
    constructor
    · rintro ⟨T, hT, hTz⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hT
      rw [Finset.mem_toList, Finset.mem_filter] at hx
      rw [termOf_eval] at hTz
      exact (hS x hx.2).2 _ hTz
    · intro h
      refine ⟨termOf (fun v => z (Fintype.equivFin V v)) (S fun v => z (Fintype.equivFin V v)),
        List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
      · rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩
      · rw [termOf_eval]; intro v _; rfl

noncomputable def tr (ρ : Plan.Restr V) : Restr (Fintype.card V) :=
  fun i => ρ ((Fintype.equivFin V).symm i)

theorem tr_injective : Function.Injective (tr (V := V)) := by
  intro ρ ρ₂ h
  funext v
  have := congrFun h (Fintype.equivFin V v)
  simpa [tr] using this

theorem stars_tr (ρ : Plan.Restr V) [inst : Fintype (Stars ρ)] :
    @Fintype.card (Stars ρ) inst = stars (tr ρ) := by
  unfold stars
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ((Fintype.equivFin V).subtypeEquiv ?_)
  intro v
  simp [tr]

theorem low_of_cdt {f : BF V} {F : DNF (Fintype.card V)}
    (hF : ∀ z : Fin (Fintype.card V) → Bool, F.eval z = f (fun v => z (Fintype.equivFin V v)))
    (ρ : Plan.Restr V) (t : ℕ) (h : cdt F (tr ρ) ≤ t) : Low t (restr ρ f) := by
  classical
  have key : ∀ y : Stars ρ → Bool, ∃ S : Finset (Stars ρ), S.card ≤ t ∧
      ∀ y' : Stars ρ → Bool, (∀ s ∈ S, y' s = y s) → restr ρ f y' = restr ρ f y := by
    intro y
    have hc : ∀ y' : Stars ρ → Bool,
        Compat (tr ρ) (fun i => fill ρ y' ((Fintype.equivFin V).symm i)) := by
      intro y' i b hib
      have hne : ¬ ρ ((Fintype.equivFin V).symm i) = none := by
        intro h0; rw [tr] at hib; rw [h0] at hib; cases hib
      simp only [fill, dif_neg hne]
      rw [tr] at hib; rw [hib]; rfl
    have hval : ∀ y' : Stars ρ → Bool,
        restr ρ f y' = F.eval (fun i => fill ρ y' ((Fintype.equivFin V).symm i)) := by
      intro y'
      rw [hF]; unfold restr; congr 1; funext v; simp
    obtain ⟨S, hS, hstar, hcert⟩ := cert_of_cdt F (tr ρ) t h _ (hc y)
    refine ⟨Finset.univ.filter fun s : Stars ρ => Fintype.equivFin V s.1 ∈ S, ?_, ?_⟩
    · refine le_trans (Finset.card_le_card_of_injOn (fun s : Stars ρ => Fintype.equivFin V s.1)
        ?_ ?_) hS
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        exact hs.2
      · intro s _ s₂ _ hss
        exact Subtype.ext ((Fintype.equivFin V).injective hss)
    · intro y' hy'
      rw [hval, hval]
      apply hcert _ (hc y')
      intro i hi
      have hi0 : ρ ((Fintype.equivFin V).symm i) = none := hstar i hi
      simp only [fill, dif_pos hi0]
      apply hy'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hi⟩
  constructor
  · intro y hy
    obtain ⟨S, hS, hc⟩ := key y
    exact ⟨S, hS, fun y' hy' => by rw [hc y' hy', hy]⟩
  · intro y hy
    obtain ⟨S, hS, hc⟩ := key y
    exact ⟨S, hS, fun y' hy' => by rw [hc y' hy', hy]⟩

end

theorem switchingSem : Plan.SwitchingSem := by
  intro V _ _ w t l f hf
  classical
  obtain ⟨F, hw, hF⟩ := exists_dnf hf
  have hA : (Finset.univ.filter fun ρ : Plan.Restr V =>
      Fintype.card (Stars ρ) = l ∧ ¬ Low t (restr ρ f)).card ≤ (bad F l t).card := by
    refine Finset.card_le_card_of_injOn tr ?_ (tr_injective.injOn)
    intro ρ hρ
    rw [Finset.mem_coe, Finset.mem_filter] at hρ
    rw [Finset.mem_coe]
    unfold bad
    rw [Finset.mem_filter, mem_R]
    refine ⟨by rw [← hρ.2.1]; exact (stars_tr ρ).symm, ?_⟩
    by_contra hlt
    exact hρ.2.2 (low_of_cdt hF ρ t (by omega))
  have hB : (R (Fintype.card V) l).card ≤
      (Finset.univ.filter fun ρ : Plan.Restr V => Fintype.card (Stars ρ) = l).card := by
    refine Finset.card_le_card_of_injOn
      (fun θ : Restr (Fintype.card V) => fun v => θ (Fintype.equivFin V v)) ?_ ?_
    · intro θ hθ
      rw [Finset.mem_coe, mem_R] at hθ
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [stars_tr, ← hθ]
      congr 1
      funext i
      simp [tr]
    · intro θ _ θ₂ _ h
      funext i
      have := congrFun h ((Fintype.equivFin V).symm i)
      simpa using this
  calc _ ≤ (bad F l t).card * (Fintype.card V - l) ^ t := Nat.mul_le_mul_right _ hA
    _ ≤ (R (Fintype.card V) l).card * (8 * w * l) ^ t := card_bad_ratio F w hw l t
    _ ≤ _ := Nat.mul_le_mul_right _ hB

end Core

namespace Projection

open Finset Plan
open scoped Classical

def digit {k : ℕ} (x : Fin k → Bool) (i : ℕ) : ZMod 2 :=
  if h : i < k then if x ⟨i, h⟩ then 1 else 0 else 0

def acc {k : ℕ} (x : Fin k → Bool) (t : ℕ) : ZMod 2 := ∑ i : Fin t, digit x i

theorem acc_zero {k : ℕ} (x : Fin k → Bool) : acc x 0 = 0 := by simp [acc]

theorem acc_step {k : ℕ} (x : Fin k → Bool) (t : ℕ) :
    acc x (t + 1) = acc x t + digit x t := by
  unfold acc
  rw [Fin.sum_univ_castSucc]
  rfl

theorem acc_all {k : ℕ} (x : Fin k → Bool) : acc x k = cnt x := by
  simp [acc, cnt, digit]

def Adj {k : ℕ} (x : Fin k → Bool) (i j : ℕ) : Prop :=
  i / 2 ≠ j / 2 ∧ (i / 2 = 0 → j / 2 = k → (i : ZMod 2) = (j : ZMod 2)) ∧
    (j / 2 = i / 2 + 1 → (j : ZMod 2) = (i : ZMod 2) + digit x (i / 2))

theorem detects {n k : ℕ} (hk : 2 ≤ k) (hlo : 2 * k + 1 ≤ n) (hhi : n ≤ 2 * k + 2)
    (x : Fin k → Bool) :
    (∃ S : Finset (Fin n), S.card = k + 1 ∧
      ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → Adj x i.val j.val) ↔ cnt x = 0 := by
  let col (v : Fin n) : Fin (k + 1) := ⟨v.val / 2, by have := v.isLt; omega⟩
  constructor
  · rintro ⟨S, sizeS, edges⟩
    have inj : Set.InjOn col (S : Set (Fin n)) := by
      intro i hi j hj eq
      have same : i.val / 2 = j.val / 2 := congrArg Fin.val eq
      rcases lt_trichotomy i.val j.val with lt | e | gt
      · exact ((edges i hi j hj lt).1 same).elim
      · exact Fin.ext e
      · exact ((edges j hj i hi gt).1 same.symm).elim
    have full : S.image col = univ := eq_univ_of_card _ (by
      rw [card_image_of_injOn inj, sizeS, Fintype.card_fin])
    have rep (i : Fin (k + 1)) : ∃ v ∈ S, col v = i :=
      mem_image.mp (show i ∈ S.image col by rw [full]; exact mem_univ _)
    choose v hv hcol using rep
    have key (i) : (v i).val / 2 = i.val := congrArg Fin.val (hcol i)
    have increasing (i j) (h : i.val < j.val) : (v i).val < (v j).val := by
      have := key i; have := key j; omega
    have follow (i : Fin k) : ((v i.succ).val : ZMod 2) =
        ((v i.castSucc).val : ZMod 2) + digit x i.val := by
      have a := (edges _ (hv i.castSucc) _ (hv i.succ)
        (increasing _ _ (Nat.lt_succ_self i.val))).2.2
      rw [key, key] at a
      exact a rfl
    have walk (t : ℕ) (ht : t ≤ k) :
        ((v ⟨t, by omega⟩).val : ZMod 2) = ((v 0).val : ZMod 2) + acc x t := by
      induction t with
      | zero => rw [acc_zero, add_zero]; rfl
      | succ t ih =>
        let i : Fin k := ⟨t, by omega⟩
        calc ((v ⟨t+1, by omega⟩).val : ZMod 2) =
              ((v ⟨t, by omega⟩).val : ZMod 2) + digit x t := follow i
          _ = _ := by rw [ih (by omega), acc_step, add_assoc]
    have close := (edges _ (hv 0) _ (hv (Fin.last k))
      (increasing _ _ (show 0 < k by omega))).2.1 (key 0) (key (Fin.last k))
    have e := walk k le_rfl
    change ((v (Fin.last k)).val : ZMod 2) = _ at e
    rw [← close, acc_all] at e
    exact add_left_cancel (a := ((v 0).val : ZMod 2)) (e.symm.trans (add_zero _).symm)
  · intro even
    let v (i : Fin (k + 1)) : Fin n := ⟨2 * i.val + (acc x i.val).val, by
      have bound := ZMod.val_lt (acc x i.val)
      have := i.isLt
      by_cases h : i.val = k
      · rw [h, acc_all, even, ZMod.val_zero]; omega
      · omega⟩
    have key (i) : (v i).val / 2 = i.val := by
      change (2 * i.val + (acc x i.val).val) / 2 = i.val
      have := ZMod.val_lt (acc x i.val)
      omega
    have state (i) : ((v i).val : ZMod 2) = acc x i.val := by
      change ((2 * i.val + (acc x i.val).val : ℕ) : ZMod 2) = _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
        show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
    have inj : Function.Injective v := by
      intro i j e
      apply Fin.ext
      rw [← key i, ← key j, e]
    refine ⟨univ.image v, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin], ?_⟩
    intro p hp q hq lt
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    have ne : i.val ≠ j.val := fun e => lt.ne (congrArg Fin.val (congrArg v (Fin.ext e)))
    unfold Adj
    rw [key, key, state, state]
    exact ⟨ne, fun a b => by rw [a, b, acc_zero, acc_all, even],
      fun h => by rw [h, acc_step]⟩

theorem lowOn {V : Type} {f : BF V} (S : Finset V) (hs : S.card ≤ 1)
    (dep : ∀ x y, (∀ i ∈ S, y i = x i) → f y = f x) : Low 1 f :=
  ⟨fun x hx => ⟨S, hs, fun y hy => (dep x y hy).trans hx⟩,
   fun x hx => ⟨S, hs, fun y hy => (dep x y hy).trans hx⟩⟩

theorem lowConst {V : Type} (b : Bool) : Low 1 (fun _ : V → Bool => b) :=
  lowOn ∅ (by simp) (fun _ _ _ => rfl)

noncomputable def edge {k : ℕ} (i j : ℕ) : BF (Fin k) := fun x => decide (Adj x i j)

theorem lowEdge {k : ℕ} (i j : ℕ) : Low 1 (edge (k := k) i j) := by
  by_cases h : i / 2 < k
  · let p : Fin k := ⟨i / 2, h⟩
    refine lowOn {p} (by simp) fun x y agree => ?_
    have eq : y ⟨i / 2, h⟩ = x ⟨i / 2, h⟩ := agree p (by simp)
    simp [edge, Adj, digit, h, eq]
  · exact lowOn ∅ (by simp) fun x y _ => by simp [edge, Adj, digit, h]

def ix (i j : ℕ) : ℕ := j.choose 2 + i

theorem ix_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) : ix i j < m.choose 2 := by
  have row : (j + 1).choose 2 = j + j.choose 2 := by
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right]
  exact lt_of_lt_of_le (show ix i j < (j+1).choose 2 by rw [row]; unfold ix; omega)
    (Nat.choose_le_choose 2 hjm)

theorem ix_inj {i j a b : ℕ} (hij : i < j) (hab : a < b) (e : ix i j = ix a b) :
    i = a ∧ j = b := by
  rcases lt_trichotomy j b with lt | rfl | gt
  · have a := ix_lt hij lt; unfold ix at e a; omega
  · unfold ix at e; exact ⟨Nat.add_left_cancel e, rfl⟩
  · have a := ix_lt hab gt; unfold ix at e a; omega

noncomputable def slot (n k t : ℕ) : BF (Fin k) :=
  if h : ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ ix p.1.val p.2.val = t
  then edge h.choose.1.val h.choose.2.val else fun _ => false

theorem slot_eq {n k : ℕ} (i j : Fin n) (hij : i.val < j.val) :
    slot n k (ix i.val j.val) = edge i.val j.val := by
  have h : ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ ix p.1.val p.2.val = ix i.val j.val :=
    ⟨(i, j), hij, rfl⟩
  rw [slot, dif_pos h]
  obtain ⟨a, b⟩ := ix_inj h.choose_spec.1 hij h.choose_spec.2
  rw [a, b]

noncomputable def slots (n k : ℕ) : List (BF (Fin k)) :=
  List.ofFn fun t : Fin (n.choose 2) => slot n k t.val

theorem slots_length (n k : ℕ) : (slots n k).length = n.choose 2 := List.length_ofFn

theorem slots_low (n k : ℕ) : ∀ f ∈ slots n k, Low 1 f := by
  intro f h
  obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp h
  change Low 1 (slot n k t.val)
  unfold slot
  split <;> first | exact lowEdge .. | exact lowConst _

theorem read_edge {n k : ℕ} (x : Fin k → Bool) (i j : Fin n) (hij : i.val < j.val) :
    ((slots n k).map (fun f => f x)).getD (j.val * (j.val - 1) / 2 + i.val) false = true ↔
      Adj x i.val j.val := by
  rw [← Nat.choose_two_right]
  change (_ : List Bool).getD (ix i.val j.val) false = true ↔ _
  have lt := ix_lt hij j.isLt
  have lut : (slots n k)[ix i.val j.val]'(by simpa [slots_length] using lt) =
      edge (k := k) i.val j.val :=
    (List.getElem_ofFn (f := fun t : Fin (n.choose 2) => slot n k t.val)
      (i := ix i.val j.val) (by simpa using lt)).trans (slot_eq i j hij)
  rw [List.getD_eq_getElem _ _ (by simpa [slots_length] using lt), List.getElem_map]
  rw [lut]
  exact decide_eq_true_iff

end Projection

namespace Grading

open Plan PEqualNP.CircuitLowerBounds

abbrev Entry (V : Type) := ℕ × BF V

def empty {V : Type} : Entry V := (0, fun _ => false)

def next {V : Type} (W : List (Entry V)) (g : Gate) : Entry V :=
  ((g.inputs.map fun i => (W.map Prod.fst).getD i 0).foldr max 0 + 1,
   fun x => g.op.eval (g.inputs.map fun i => (W.map fun q => q.2 x).getD i false))

def run {V : Type} (gs : List Gate) (W : List (Entry V)) : List (Entry V) :=
  gs.foldl (fun w g => w ++ [next w g]) W

theorem track {V A : Type} (π : Entry V → A) (step : List A → Gate → A)
    (agree : ∀ w g, π (next w g) = step (w.map π) g) (gs : List Gate) (W : List (Entry V)) :
    (run gs W).map π = gs.foldl (fun w g => w ++ [step w g]) (W.map π) := by
  induction gs generalizing W with
  | nil => rfl
  | cons g t ih =>
    change (run t (W ++ [next W g])).map π = _
    rw [ih, List.foldl_cons]
    simp only [List.map_append, List.map_cons, List.map_nil, agree]

theorem suffix {V : Type} (gs : List Gate) (W : List (Entry V)) :
    ∃ T, run gs W = W ++ T ∧ T.length = gs.length := by
  induction gs generalizing W with
  | nil => exact ⟨[], by simp [run], rfl⟩
  | cons g t ih =>
    obtain ⟨T, eq, len⟩ := ih (W ++ [next W g])
    exact ⟨next W g :: T, by simpa [run, List.append_assoc] using eq, by simp [len]⟩

def Form {V : Type} (f : BF V) (I : Set (BF V)) : Prop :=
  (∀ x, f x = true ↔ ∃ h ∈ I, h x = true) ∨ (∀ x, f x = true ↔ ∀ h ∈ I, h x = true)

def Made {V : Type} (W : List (Entry V)) (q : Entry V) : Prop :=
  (q.1 = 0 ∧ Low 1 q.2) ∨ (0 < q.1 ∧ ∃ I : Set (BF V),
    (∀ f ∈ I, ∃ j < q.1, (j, f) ∈ empty :: W) ∧ Form q.2 I)

theorem default_mem {V : Type} (W : List (Entry V)) (i : ℕ) : W.getD i empty ∈ empty :: W := by
  by_cases hi : i < W.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_cons_of_mem _ (List.getElem_mem hi)
  · rw [List.getD_eq_default W empty (Nat.le_of_not_gt hi)]
    exact List.mem_cons_self

theorem belowMax (l : List ℕ) {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem make {V : Type} (W : List (Entry V)) (g : Gate) (hop : g.op = .and ∨ g.op = .or) :
    Made W (next W g) := by
  let read (i : ℕ) := W.getD i empty
  have grade (i) : (W.map Prod.fst).getD i 0 = (read i).1 := List.getD_map W empty Prod.fst
  have value (i) (x : V → Bool) :
      (W.map fun q => q.2 x).getD i false = (read i).2 x :=
    List.getD_map W empty (fun q => q.2 x)
  let I : Set (BF V) := {f | ∃ i ∈ g.inputs, (read i).2 = f}
  refine Or.inr ⟨Nat.zero_lt_succ _, I, ?_, ?_⟩
  · rintro f ⟨i, hi, rfl⟩
    exact ⟨(read i).1, Nat.lt_succ_of_le (by
      rw [← grade]
      exact belowMax _ (List.mem_map_of_mem hi)), default_mem W i⟩
  · rcases hop with hop | hop
    · right
      intro x
      simp only [next, hop, GateOp.eval, List.all_eq_true, List.forall_mem_map, value, id_eq]
      exact ⟨fun h _ ⟨i, hi, eq⟩ => eq ▸ h i hi, fun h i hi => h _ ⟨i, hi, rfl⟩⟩
    · left
      intro x
      simp only [next, hop, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply,
        id_eq, value]
      constructor
      · rintro ⟨i, hi, hx⟩
        exact ⟨_, ⟨i, hi, rfl⟩, hx⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
        exact ⟨i, hi, hx⟩

theorem extendMade {V : Type} {W : List (Entry V)} {q : Entry V} (p : Entry V)
    (hq : Made W q) : Made (W ++ [p]) q := by
  rcases hq with h | ⟨pos, I, hs, hF⟩
  · exact Or.inl h
  · refine Or.inr ⟨pos, I, ?_, hF⟩
    intro f hf
    obtain ⟨j, hj, hm⟩ := hs f hf
    exact ⟨j, hj, List.mem_append_left _ hm⟩

theorem runMade {V : Type} (gs : List Gate) (W : List (Entry V))
    (hW : ∀ q ∈ empty :: W, Made W q) (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    ∀ q ∈ empty :: run gs W, Made (run gs W) q := by
  induction gs generalizing W with
  | nil => exact hW
  | cons g t ih =>
    apply ih (W ++ [next W g]) _ (fun g' hg' => ops g' (List.mem_cons_of_mem _ hg'))
    intro q hq
    change q ∈ (empty :: W) ++ [next W g] at hq
    rcases List.mem_append.mp hq with h | h
    · exact extendMade _ (hW q h)
    · obtain rfl := List.mem_singleton.mp h
      exact extendMade _ (make W g (ops g (by simp)))

theorem bridge {V : Type} (E : List (BF V)) (hE : ∀ f ∈ E, Low 1 f)
    (C : Circuit) (d : ℕ) (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (depth : C.depth E.length ≤ d) :
    ∃ (G : Finset (BF V)) (lev : BF V → ℕ) (f : BF V), G.card ≤ C.size ∧
      IsCirc 1 (d+1) G lev ∧ (f ∈ G ∨ Low 1 f) ∧ ∀ x, f x = C.eval (E.map fun e => e x) := by
  classical
  let W := E.map fun e => ((0, e) : Entry V)
  let F := run C.gates W
  let A := empty :: F
  obtain ⟨T, hT, hlen⟩ := suffix C.gates W
  have initial : ∀ q ∈ empty :: W, q.1 = 0 ∧ Low 1 q.2 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨rfl, Projection.lowConst false⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, hE e he⟩
  have ok : ∀ q ∈ A, Made F q := runMade _ _ (fun q hq => Or.inl (initial q hq)) ops
  let G := ((T.filter fun q => 0 < q.1 ∧ q.1 ≤ d).map Prod.snd).toFinset
  let P (f : BF V) (j : ℕ) := 0 < j ∧ j ≤ d ∧ (j, f) ∈ A
  let lev (f : BF V) := 1 + sInf {j : ℕ | P f j}
  have memG (f : BF V) : f ∈ G ↔ ∃ j, P f j := by
    simp only [G, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨q, ⟨hq, pos, le⟩, rfl⟩
      refine ⟨q.1, pos, le, ?_⟩
      change q ∈ empty :: run C.gates W
      rw [hT]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hq)
    · rintro ⟨j, pos, le, hq⟩
      refine ⟨(j, f), ⟨?_, pos, le⟩, rfl⟩
      change (j, f) ∈ empty :: run C.gates W at hq
      rw [hT] at hq
      rcases List.mem_append.mp (show (j, f) ∈ (empty :: W) ++ T from hq) with h | h
      · exact (pos.ne' (initial _ h).1).elim
      · exact h
  have low0 (q : Entry V) (hm : q ∈ A) (hz : q.1 = 0) : Low 1 q.2 := by
    rcases ok q hm with h | h
    · exact h.2
    · exact (h.1.ne' hz).elim
  let out := F.getD C.output empty
  have hout : out ∈ A := default_mem F C.output
  have grade : out.1 ≤ d := by
    have tr := track (V := V) Prod.fst
      (fun D (g : Gate) => (g.inputs.map fun i => D.getD i 0).foldr max 0 + 1)
      (fun _ _ => rfl) C.gates W
    have init : W.map Prod.fst = List.replicate E.length 0 := by
      simp [W, List.map_map, Function.comp_def]
    rw [init] at tr
    have eq : out.1 = C.depth E.length := by
      change (F.getD _ empty).1 = (C.depths E.length).getD _ 0
      rw [← List.getD_map F empty Prod.fst, show F.map Prod.fst = C.depths E.length from tr]
      rfl
    exact eq.le.trans depth
  refine ⟨G, lev, out.2, ?_, ?_, ?_, ?_⟩
  · calc G.card ≤ ((T.filter fun q => 0 < q.1 ∧ q.1 ≤ d).map Prod.snd).length :=
          List.toFinset_card_le _
      _ ≤ T.length := by rw [List.length_map]; exact List.length_filter_le _ _
      _ = C.size := hlen
  · intro g hg
    have en : {j : ℕ | P g j}.Nonempty := (memG g).mp hg
    let m := sInf {j : ℕ | P g j}
    obtain ⟨pos, le, hm⟩ : P g m := Nat.sInf_mem en
    rcases ok (m, g) hm with hz | ⟨_, I, hs, form⟩
    · exact (pos.ne' hz.1).elim
    refine ⟨by change 2 ≤ 1 + m; omega, by change 1 + m ≤ d + 1; omega, I, ?_, form⟩
    intro h hh
    obtain ⟨j, hj, hq⟩ := hs h hh
    change j < m at hj
    by_cases hz : j = 0
    · exact Or.inr (low0 (j, h) hq hz)
    · have p : P h j := ⟨by omega, by omega, hq⟩
      exact Or.inl ⟨(memG h).mpr ⟨j, p⟩, Nat.add_lt_add_left
        (lt_of_le_of_lt (Nat.sInf_le (show j ∈ {a : ℕ | P h a} from p)) hj) 1⟩
  · by_cases hz : out.1 = 0
    · exact Or.inr (low0 _ hout hz)
    · exact Or.inl ((memG _).mpr ⟨out.1, Nat.pos_of_ne_zero hz, grade, hout⟩)
  · intro x
    let π (q : Entry V) := q.2 x
    have tr := track π (fun w (g : Gate) => g.op.eval (g.inputs.map fun i => w.getD i false))
      (fun _ _ => rfl) C.gates W
    have init : W.map π = E.map fun e => e x := by simp [W, π, List.map_map, Function.comp_def]
    rw [init] at tr
    change π (F.getD C.output empty) = (C.wires _).getD C.output false
    rw [← List.getD_map F empty π, show F.map π = C.wires _ from tr]
    rfl

end Grading

open Plan

theorem gateCount {k d : ℕ} (hk : 2 ≤ k) {G : Finset (BF (Fin k))} {lev : BF (Fin k) → ℕ}
    {f : BF (Fin k)} (hG : IsCirc 1 (d+1) G lev) (hf : f ∈ G ∨ Low 1 f) (hp : IsPar f) :
    2 ≤ G.card := by
  by_contra small
  have hcard : G.card ≤ 1 := by omega
  have cert : Cert1 1 f ∨ Cert0 1 f := by
    rcases hf with hf | hf
    · obtain ⟨_, _, I, deps, op⟩ := hG f hf
      have low (g) (hg : g ∈ I) : Low 1 g := by
        rcases deps g hg with ⟨mem, lt⟩ | l
        · have e := Finset.card_le_one.mp hcard g mem f hf
          exact (lt.ne (congrArg lev e)).elim
        · exact l
      rcases op with hor | hand
      · exact Or.inl (cert1_or (fun g hg => (low g hg).1) hor)
      · exact Or.inr (cert0_and (fun g hg => (low g hg).2) hand)
    · exact Or.inl hf.1
  have one := base 1 f hp cert
  rw [Fintype.card_fin] at one
  omega

theorem numeric {n k d s : ℕ} (hk : 2 ≤ k) (hn : n ≤ 3 * k) (hd : 2 ≤ d)
    {G : Finset (BF (Fin k))} {lev : BF (Fin k) → ℕ} {f : BF (Fin k)}
    (hs : G.card ≤ s) (hc : IsCirc 1 (d+1) G lev) (hf : f ∈ G ∨ Low 1 f) (hp : IsPar f) :
    (2 : ℝ) ^ ((1 / 204 : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1))) ≤ (s : ℝ) := by
  have hs2 := (gateCount hk hc hf hp).trans hs
  let L := Nat.log 2 s
  have hL : 0 < L := Nat.log_pos (by decide) hs2
  have hcard : G.card < 2 ^ (L+1) := lt_of_le_of_lt hs (Nat.lt_pow_succ_log_self (by decide) s)
  have it := iterate_of_round (Round.roundOfSwitching Core.switchingSem)
    (Fin k) (d+1) (L+1) G lev f (by omega) (by omega) hc hcard hf hp
  rw [Fintype.card_fin, show d+1-3 = d-2 by omega] at it
  have kbound := pre_arith (L+1) d k (by omega) hd it
  have hne : d-1 ≠ 0 := by omega
  have bound : n ≤ (204 * L) ^ (d-1) := calc
    n ≤ 3 * k := hn
    _ ≤ 3 ^ (d-1) * (68 * L) ^ (d-1) := Nat.mul_le_mul (Nat.le_self_pow hne 3)
      (kbound.trans (Nat.pow_le_pow_left (by omega) _))
    _ = (204 * L) ^ (d-1) := by rw [← mul_pow]; congr 1; omega
  have hr : (n : ℝ) ≤ (204 * (L : ℝ)) ^ (d-1) := by exact_mod_cast bound
  have root := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ)) hr
    (by positivity : 0 ≤ (((d-1 : ℕ) : ℝ))⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) hne, Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one] at root
  calc (2 : ℝ) ^ ((1/204 : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ)-1))) ≤ (2 : ℝ) ^ (L : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [one_div ((d : ℝ)-1)]
          linarith
    _ ≤ (s : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : s ≠ 0)


theorem clbMain : (∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 6 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ d →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.size : ℝ)) := by
  intro d hd
  refine ⟨1 / 204, by norm_num, ?_⟩
  intro n C hn ops depth correct
  let k := (n+1)/2 - 1
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hlo : 2*k+1 ≤ n := by dsimp [k]; omega
  have hhi : n ≤ 2*k+2 := by dsimp [k]; omega
  have target : (n+1)/2 = k+1 := by dsimp [k]; omega
  let E := Projection.slots n k
  let W := E ++ E.map Round.neg
  have eLen : E.length = n.choose 2 := Projection.slots_length n k
  have len : W.length = 2 * n.choose 2 := by simp [W, eLen, two_mul]
  have low : ∀ f ∈ W, Plan.Low 1 f := by
    intro f hm
    rcases List.mem_append.mp hm with h | h
    · exact Projection.slots_low n k _ h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Round.low_neg (Projection.slots_low n k _ he)
  obtain ⟨G, lev, f, hs, hc, hf, ev⟩ := Grading.bridge W low C d ops (by rwa [len])
  have truth (x : Fin k → Bool) : f x = true ↔ Plan.cnt x = 0 := by
    let bits := E.map fun e => e x
    have inp : W.map (fun e => e x) = bits ++ bits.map (fun b => !b) := by
      simp [W, bits, Round.neg, List.map_map, Function.comp_def]
    rw [ev, inp, correct bits (by simpa [bits] using eLen), target]
    apply Iff.trans _ (Projection.detects hk hlo hhi x)
    constructor
    · rintro ⟨S, sizeS, edge⟩
      exact ⟨S, sizeS, fun i hi j hj lt => (Projection.read_edge x i j lt).mp (edge i hi j hj lt)⟩
    · rintro ⟨S, sizeS, edge⟩
      exact ⟨S, sizeS, fun i hi j hj lt => (Projection.read_edge x i j lt).mpr (edge i hi j hj lt)⟩
  have hp : Plan.IsPar f := by
    refine ⟨true, fun x => ?_⟩
    have eq := Bool.eq_iff_iff.mpr ((truth x).trans decide_eq_true_iff.symm)
    have flip : ∀ a : ZMod 2, decide (a = 0) = xor true (decide (a = 1)) := by decide +kernel
    exact eq.trans (flip _)
  exact numeric hk (by omega) hd hs hc hf hp

end PEqualNP.Outside.L_meta_171496.Clb

namespace PEqualNP.Outside.L_meta_171496.Wire

open PEqualNP.CircuitLowerBounds

theorem getD_snoc {α : Type} (W : List α) (a d : α) (i : ℕ) :
    (W ++ [a]).getD i d = if i = W.length then a else W.getD i d := by
  rcases lt_trichotomy i W.length with h | h | h
  · rw [if_neg (by omega), List.getD_append _ _ _ _ h]
  · subst h; simp
  · rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

def relabel (ψ : ℕ → ℕ) (gs : List Gate) : List Gate := gs.map fun g => ⟨g.op, g.inputs.map ψ⟩

theorem transfer {α : Type} (dflt : α) (F : GateOp → List α → α) (ψ : ℕ → ℕ) (M L : ℕ) :
    ∀ (gs : List Gate) (k : ℕ) (W W' : List α), W.length = M + k → W'.length = L + k →
    (∀ j, k ≤ j → j < k + gs.length → ψ (M + j) = L + j ∧ ∀ i, i ≠ M + j → ψ i ≠ L + j) →
    (∀ i, W.getD i dflt = W'.getD (ψ i) dflt) →
    ∀ i, (gs.foldl (fun w g => w ++ [F g.op (g.inputs.map fun i => w.getD i dflt)]) W).getD i dflt
      = ((relabel ψ gs).foldl (fun w g => w ++ [F g.op (g.inputs.map fun i => w.getD i dflt)]) W').getD (ψ i) dflt := by
  intro gs
  induction gs with
  | nil => intro k W W' _ _ _ h i; exact h i
  | cons g gs ih =>
    intro k W W' hW hW' hψ h
    rw [show relabel ψ (g :: gs) = ⟨g.op, g.inputs.map ψ⟩ :: relabel ψ gs from rfl,
      List.foldl_cons, List.foldl_cons]
    have e : F g.op (g.inputs.map fun i => W.getD i dflt) =
        F g.op ((g.inputs.map ψ).map fun i => W'.getD i dflt) := by
      rw [List.map_map]; congr 1; exact List.map_congr_left (fun i _ => h i)
    have hk := hψ k le_rfl (by simp)
    refine ih (k+1) _ _ (by simp [hW]; omega) (by simp [hW']; omega)
      (fun j h1 h2 => hψ j (by omega) (by simp; omega)) ?_
    intro i
    rw [getD_snoc, getD_snoc]
    by_cases hi : i = M + k
    · subst hi; rw [if_pos hW.symm, if_pos (by rw [hk.1, hW'])]; exact e
    · rw [if_neg (by omega), if_neg (by rw [hW']; exact hk.2 i hi)]; exact h i

def relabelC (ψ : ℕ → ℕ) (C : Circuit) : Circuit := ⟨relabel ψ C.gates, ψ C.output⟩

theorem wire_ok (C : Circuit) (ψ : ℕ → ℕ) (M L : ℕ)
    (hψ : ∀ j, j < C.gates.length → ψ (M + j) = L + j ∧ ∀ i, i ≠ M + j → ψ i ≠ L + j)
    (z w : List Bool) (hz : z.length = M) (hw : w.length = L)
    (h : ∀ i, z.getD i false = w.getD (ψ i) false) :
    (relabelC ψ C).eval w = C.eval z ∧ (relabelC ψ C).depth L = C.depth M ∧
      (relabelC ψ C).size = C.size := by
  refine ⟨?_, ?_, ?_⟩
  · have := transfer false (fun op l => op.eval l) ψ M L C.gates 0 z w (by simpa) (by simpa)
      (fun j _ hj => hψ j (by omega)) h C.output
    exact this.symm
  · have := transfer 0 (fun _ l => l.foldr max 0 + 1) ψ M L C.gates 0 (List.replicate M 0)
      (List.replicate L 0) (by simp) (by simp) (fun j _ hj => hψ j (by omega))
      (fun i => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_replicate,
          List.getElem?_replicate]
        split_ifs <;> rfl) C.output
    exact this.symm
  · simp [relabelC, Circuit.size, relabel]

theorem ops_ok (C : Circuit) (ψ : ℕ → ℕ)
    (ops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ g ∈ (relabelC ψ C).gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  simp only [relabelC, relabel, List.mem_map] at hg
  obtain ⟨g0, h0, rfl⟩ := hg
  exact ops g0 h0

def ix (i j : ℕ) : ℕ := j.choose 2 + i

theorem ixe (i j : ℕ) : j * (j - 1) / 2 + i = ix i j := by rw [ix, Nat.choose_two_right]

theorem ix_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) : ix i j < m.choose 2 := by
  have row : (j + 1).choose 2 = j + j.choose 2 := by
    rw [Nat.choose_succ_succ j 1, Nat.choose_one_right]
  exact lt_of_lt_of_le (show ix i j < (j+1).choose 2 by rw [row]; unfold ix; omega)
    (Nat.choose_le_choose 2 hjm)

theorem ix_inj {i j a b : ℕ} (hij : i < j) (hab : a < b) (e : ix i j = ix a b) :
    i = a ∧ j = b := by
  rcases lt_trichotomy j b with lt | rfl | gt
  · have a := ix_lt hij lt; unfold ix at e a; omega
  · unfold ix at e; exact ⟨Nat.add_left_cancel e, rfl⟩
  · have a := ix_lt hab gt; unfold ix at e a; omega

theorem ix_ge {i j n : ℕ} (h : n ≤ j) : n.choose 2 ≤ ix i j := by
  unfold ix; have := Nat.choose_le_choose 2 h; omega

open Classical in
noncomputable def phi (n m D p : ℕ) : ℕ :=
  if p < m then p else if h : ∃ e, e < m ∧ p = ix (n+2*e) (n+2*e+1) then m + h.choose else D

def psi (M L : ℕ) (φ : ℕ → ℕ) (i : ℕ) : ℕ := if i < M then φ i else i - M + L

theorem wD (x : List Bool) (q : ℕ) : (x ++ x.map (fun b => !b)).getD q false =
    if q < x.length then x.getD q false
    else if q < 2 * x.length then !(x.getD (q - x.length) false) else false := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp


theorem wD' (x : List Bool) (m : ℕ) (hx : x.length = m) (q : ℕ) :
    (x ++ x.map (fun b => !b)).getD q false =
    if q < m then x.getD q false
    else if q < 2 * m then !(x.getD (q - m) false) else false := by
  subst hx; exact wD x q

theorem phi_bound (n m D p : ℕ) : phi n m D p < 2 * m ∨ phi n m D p = D := by
  unfold phi
  split_ifs with h1 h2
  · left; omega
  · have := h2.choose_spec.1; left; omega
  · right; rfl

theorem cnt_range (f : ℕ → Bool) : ∀ M : ℕ,
    ((List.range M).map f).count true = ((Finset.range M).filter (fun p => f p = true)).card
  | 0 => by simp
  | M + 1 => by
    have ih := cnt_range f M
    cases hf : f M <;> simp [List.range_succ, Finset.range_add_one, Finset.filter_insert, hf, ih]

theorem count_ok (n m D : ℕ) (x : List Bool) (hx : x.length = m) (hm : m = n.choose 2) (hD : 2 * m ≤ D) :
    ((List.range ((n+2*m).choose 2)).map fun p =>
      (x ++ x.map (fun b => !b)).getD (phi n m D p) false).count true = m := by
  rw [cnt_range]
  have idx_ge : ∀ e, m ≤ ix (n+2*e) (n+2*e+1) := fun e => hm ▸ ix_ge (by omega)
  have idx_lt : ∀ e, e < m → ix (n+2*e) (n+2*e+1) < (n+2*m).choose 2 :=
    fun e he => ix_lt (by omega) (by omega)
  have idx_inj : ∀ a b, ix (n+2*a) (n+2*a+1) = ix (n+2*b) (n+2*b+1) → a = b := fun a b h => by
    have := ix_inj (by omega) (by omega) h; omega
  have key : (Finset.range ((n+2*m).choose 2)).filter
      (fun p => (x ++ x.map (fun b => !b)).getD (phi n m D p) false = true)
      = (Finset.range m).filter (fun p => x.getD p false = true) ∪
        ((Finset.range m).filter (fun e => ¬ x.getD e false = true)).image
          (fun e => ix (n+2*e) (n+2*e+1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    unfold phi
    by_cases hp : p < m
    · have hmM : m ≤ (n+2*m).choose 2 := hm ▸ Nat.choose_le_choose 2 (by omega)
      rw [if_pos hp, wD' x m hx, if_pos hp]
      constructor
      · rintro ⟨_, h⟩; exact Or.inl ⟨hp, h⟩
      · rintro (⟨_, h⟩ | ⟨e, _, he⟩)
        · exact ⟨by omega, h⟩
        · have := idx_ge e; omega
    · rw [if_neg hp]
      split_ifs with hex
      · have hs := hex.choose_spec
        rw [wD' x m hx, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
        constructor
        · rintro ⟨_, h⟩
          right; exact ⟨hex.choose, ⟨hs.1, by simpa using h⟩, hs.2.symm⟩
        · rintro (⟨h, _⟩ | ⟨e, ⟨he, hxe⟩, hpe⟩)
          · exact absurd h hp
          · have := idx_inj _ _ (hpe.trans hs.2)
            subst this
            exact ⟨by rw [hs.2]; exact idx_lt _ hs.1, by simpa using hxe⟩
      · rw [wD' x m hx, if_neg (by omega), if_neg (by have := phi_bound n m D p; omega)]
        constructor
        · rintro ⟨_, h⟩; exact absurd h (by simp)
        · rintro (⟨h, _⟩ | ⟨e, ⟨he, _⟩, hpe⟩)
          · exact absurd h hp
          · exact absurd ⟨e, he, hpe.symm⟩ hex
  rw [key, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => idx_inj a b h),
    Finset.card_filter_add_card_filter_not, Finset.card_range]
  rw [Finset.disjoint_left]
  intro p hpA hpB
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hpA hpB
  obtain ⟨e, _, rfl⟩ := hpB
  have := idx_ge e; omega


theorem zget (n m D : ℕ) (x z : List Bool)
    (hz : z = (List.range ((n+2*m).choose 2)).map fun p =>
      (x ++ x.map (fun b => !b)).getD (phi n m D p) false)
    (p : ℕ) (hp : p < (n+2*m).choose 2) :
    z.getD p false = (x ++ x.map (fun b => !b)).getD (phi n m D p) false := by
  subst hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
  rfl

theorem edgeE (n m D : ℕ) (x z : List Bool) (hx : x.length = m) (hm : m = n.choose 2)
    (hD : 2 * m ≤ D)
    (hz : z = (List.range ((n+2*m).choose 2)).map fun p =>
      (x ++ x.map (fun b => !b)).getD (phi n m D p) false)
    (u v : ℕ) (huv : u < v) (hvN : v < n + 2 * m) (h : z.getD (ix u v) false = true) :
    v < n ∨ ∃ e, u = n + 2 * e ∧ v = n + 2 * e + 1 := by
  rcases Nat.lt_or_ge v n with hv | hv
  · exact Or.inl hv
  right
  have hp := ix_lt huv hvN
  have hge : m ≤ ix u v := hm ▸ ix_ge hv
  rw [zget n m D x z hz _ hp] at h
  unfold phi at h
  rw [if_neg (by omega)] at h
  split_ifs at h with hex
  · have hs := hex.choose_spec
    have := ix_inj huv (by omega) hs.2
    exact ⟨hex.choose, this.1, this.2⟩
  · rw [wD' x m hx, if_neg (by omega), if_neg (by omega)] at h
    exact absurd h (by simp)

theorem edgeX (n m D : ℕ) (x z : List Bool) (hx : x.length = m) (hm : m = n.choose 2)
    (hz : z = (List.range ((n+2*m).choose 2)).map fun p =>
      (x ++ x.map (fun b => !b)).getD (phi n m D p) false)
    (i j : ℕ) (hij : i < j) (hj : j < n) :
    z.getD (ix i j) false = x.getD (ix i j) false := by
  have hp : ix i j < m := hm ▸ ix_lt hij hj
  have hmM : m ≤ (n+2*m).choose 2 := hm ▸ Nat.choose_le_choose 2 (by omega)
  rw [zget n m D x z hz _ (by omega)]
  unfold phi
  rw [if_pos hp, wD' x m hx, if_pos hp]

theorem clique_iff (n m D : ℕ) (x z : List Bool) (hx : x.length = m) (hm : m = n.choose 2)
    (hD : 2 * m ≤ D) (hn : 6 ≤ n)
    (hz : z = (List.range ((n+2*m).choose 2)).map fun p =>
      (x ++ x.map (fun b => !b)).getD (phi n m D p) false) :
    (∃ S : Finset (Fin (n + 2*m)), S.card = (n+1)/2 ∧ ∀ i ∈ S, ∀ j ∈ S, (i:ℕ) < (j:ℕ) →
        z.getD ((j:ℕ)*((j:ℕ)-1)/2 + (i:ℕ)) false = true) ↔
    (∃ S : Finset (Fin n), S.card = (n+1)/2 ∧ ∀ i ∈ S, ∀ j ∈ S, (i:ℕ) < (j:ℕ) →
        x.getD ((j:ℕ)*((j:ℕ)-1)/2 + (i:ℕ)) false = true) := by
  have hle : n ≤ n + 2 * m := by omega
  constructor
  · rintro ⟨S, hS, hE⟩
    have small : ∀ v ∈ S, (v:ℕ) < n := by
      intro v hv
      by_contra hvn
      push_neg at hvn
      have h2 : 1 < (S.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      have nb : ∀ u ∈ S.erase v, ∃ e, ((u:ℕ) = n+2*e ∧ (v:ℕ) = n+2*e+1) ∨
          ((v:ℕ) = n+2*e ∧ (u:ℕ) = n+2*e+1) := by
        intro u hu
        have huS := Finset.mem_of_mem_erase hu
        have huv : (u:ℕ) ≠ v := fun h => Finset.ne_of_mem_erase hu (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne huv with h | h
        · have he := hE u huS v hv h
          rw [ixe] at he
          rcases edgeE n m D x z hx hm hD hz _ _ h v.isLt he with h' | ⟨e, h1, h3⟩
          · omega
          · exact ⟨e, Or.inl ⟨h1, h3⟩⟩
        · have he := hE v hv u huS h
          rw [ixe] at he
          rcases edgeE n m D x z hx hm hD hz _ _ h u.isLt he with h' | ⟨e, h1, h3⟩
          · omega
          · exact ⟨e, Or.inr ⟨h1, h3⟩⟩
      obtain ⟨e1, h1⟩ := nb a ha
      obtain ⟨e2, h2⟩ := nb b hb
      have : (a:ℕ) ≠ b := fun h => hab (Fin.ext h)
      omega
    refine ⟨Finset.univ.filter (fun i : Fin n => Fin.castLEEmb hle i ∈ S), ?_, ?_⟩
    · have hmap : (Finset.univ.filter (fun i : Fin n => Fin.castLEEmb hle i ∈ S)).map
          (Fin.castLEEmb hle) = S := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hv; exact ⟨⟨v, small v hv⟩, hv, rfl⟩
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map] at hc
      rw [hc, hS]
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := hE _ hi _ hj hij
      simp only [Fin.castLEEmb_apply, Fin.coe_castLE] at this
      rw [ixe] at this ⊢
      rw [← edgeX n m D x z hx hm hz _ _ hij j.isLt]
      exact this
  · rintro ⟨S, hS, hE⟩
    refine ⟨S.map (Fin.castLEEmb hle), by rw [Finset.card_map, hS], ?_⟩
    intro i hi j hj hij
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    simp only [Fin.castLEEmb_apply, Fin.coe_castLE] at hij ⊢
    rw [ixe, edgeX n m D x z hx hm hz _ _ hij j'.isLt, ← ixe]
    exact hE i' hi' j' hj' hij

theorem zpsi (n m D : ℕ) (x z : List Bool) (hx : x.length = m)
    (hz : z = (List.range ((n+2*m).choose 2)).map fun p =>
      (x ++ x.map (fun b => !b)).getD (phi n m D p) false) (i : ℕ) :
    z.getD i false = (x ++ x.map (fun b => !b)).getD
      (psi ((n+2*m).choose 2) (2*m) (phi n m D) i) false := by
  unfold psi
  split_ifs with h
  · exact zget n m D x z hz i h
  · have hzl : z.length = (n+2*m).choose 2 := by subst hz; simp
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]


theorem reduce (H : ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 6 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ d →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.size : ℝ)) : (
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 6 ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth ((n + 2 * n.choose 2).choose 2) ≤ d →
    (∀ x : List Bool, x.length = (n + 2 * n.choose 2).choose 2 → x.count true = n.choose 2 →
      (C.eval x = true ↔
        ∃ S : Finset (Fin (n + 2 * n.choose 2)), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.size : ℝ)
  ) := by
  intro d hd
  obtain ⟨c, hc, hC⟩ := H d hd
  refine ⟨c, hc, ?_⟩
  intro n C hn ops depth correct
  have hm : n.choose 2 = n.choose 2 := rfl
  have hD : 2 * n.choose 2 ≤ 2 * n.choose 2 + C.gates.length := by omega
  have hpsi : ∀ j, j < C.gates.length →
      psi ((n + 2 * n.choose 2).choose 2) (2 * n.choose 2)
        (phi n (n.choose 2) (2 * n.choose 2 + C.gates.length)) ((n + 2 * n.choose 2).choose 2 + j)
        = 2 * n.choose 2 + j ∧ ∀ i, i ≠ (n + 2 * n.choose 2).choose 2 + j →
      psi ((n + 2 * n.choose 2).choose 2) (2 * n.choose 2)
        (phi n (n.choose 2) (2 * n.choose 2 + C.gates.length)) i ≠ 2 * n.choose 2 + j := by
    intro j hj
    refine ⟨by unfold psi; rw [if_neg (by omega)]; omega, fun i hi => ?_⟩
    unfold psi
    split_ifs with h
    · rcases phi_bound n (n.choose 2) (2 * n.choose 2 + C.gates.length) i with h' | h' <;> omega
    · omega
  have W := fun (x : List Bool) (hx : x.length = n.choose 2) =>
    wire_ok C _ _ _ hpsi _ (x ++ x.map (fun b => !b)) (by simp) (by simp [hx]; omega)
      (zpsi n (n.choose 2) _ x _ hx rfl)
  have W0 := W (List.replicate (n.choose 2) false) (by simp)
  have := hC n (relabelC (psi ((n + 2 * n.choose 2).choose 2) (2 * n.choose 2)
        (phi n (n.choose 2) (2 * n.choose 2 + C.gates.length))) C) hn (ops_ok C _ ops)
    (by rw [W0.2.1]; exact depth) ?_
  · rwa [W0.2.2] at this
  intro x hx
  rw [(W x hx).1, correct _ (by simp) (count_ok n _ _ x hx rfl hD)]
  exact clique_iff n _ _ x _ hx rfl hD hn rfl

end PEqualNP.Outside.L_meta_171496.Wire

theorem PEqualNP.Outside.L_meta_171496 : (
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 6 ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth ((n + 2 * n.choose 2).choose 2) ≤ d →
    (∀ x : List Bool, x.length = (n + 2 * n.choose 2).choose 2 → x.count true = n.choose 2 →
      (C.eval x = true ↔
        ∃ S : Finset (Fin (n + 2 * n.choose 2)), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    (2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.size : ℝ)
  ) := by
  exact PEqualNP.Outside.L_meta_171496.Wire.reduce PEqualNP.Outside.L_meta_171496.Clb.clbMain
