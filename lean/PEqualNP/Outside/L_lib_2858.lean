import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2858

namespace Ladder

abbrev Word := Nat → Fin 3

def Up (a c : Fin 3) := (a.val + 1) % 3 = c.val

def Valid (b : Nat) (A : Word) := ∀ j < b, A j ≠ A (j+1)

noncomputable def pref (A : Word) (j : Nat) : Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact ((Finset.range j).filter (fun i => Up (A i) (A (i+1)))).card

noncomputable def options (b l : Nat) (A B : Word) : Finset Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact (Finset.range (l+1)).filter (fun t =>
    (((A 0).val : Int) + 2*(t : Int) - (l : Int)) % 3 = ((B 0).val : Int) ∧
    ∀ j ≤ b, 0 ≤ (t : Int) + (pref B j : Int) - (pref A j : Int) ∧
      (t : Int) + (pref B j : Int) - (pref A j : Int) ≤ (l : Int))

def Occurs (b l : Nat) (A B : Word) (t : Nat) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ j ≤ b, f 0 j = A j ∧ f l j = B j) ∧
    (∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1)) ∧
    pref (fun i => f i 0) l = t

lemma pref_zero (A : Word) : pref A 0 = 0 := by
  classical
  simp [pref]

lemma pref_succ (A : Word) (j : Nat) :
    pref A (j+1) = pref A j + (if ((A j).val + 1) % 3 = (A (j+1)).val then 1 else 0) := by
  classical
  by_cases h : Up (A j) (A (j+1))
  · have he : ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]
  · have he : ¬ ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]

def rise (a c : Fin 3) : Nat := if (a.val + 1) % 3 = c.val then 1 else 0

theorem square_rises : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    rise a b + rise b d = rise a c + rise c d := by decide

theorem color_step : ∀ a c : Fin 3, a ≠ c →
    (((a.val : Int) + 2 * (rise a c : Int) - 1) % 3) = (c.val : Int) := by decide

theorem pref_add_rise (A : Nat → Fin 3) (j : Nat) :
    pref A (j+1) = pref A j + rise (A j) (A (j+1)) := pref_succ A j

theorem adjacent_row_rises (F G : Nat → Fin 3) (b : Nat)
    (hF : ∀ j < b, F j ≠ F (j+1)) (hG : ∀ j < b, G j ≠ G (j+1))
    (hFG : ∀ j ≤ b, F j ≠ G j) (j : Nat) (hj : j ≤ b) :
    pref F j + rise (F j) (G j) = rise (F 0) (G 0) + pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have hj' : j < b := by omega
    have ha := ih (by omega)
    have hb := square_rises (F j) (F (j+1)) (G j) (G (j+1))
      (hF j hj') (hFG j (by omega)) (hFG (j+1) hj) (hG j hj')
    rw [pref_add_rise F j, pref_add_rise G j]
    omega

theorem grid_rises (f : Nat → Nat → Fin 3) (b l : Nat)
    (hv : ∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j)
    (hh : ∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1))
    (i j : Nat) (hi : i ≤ l) (hj : j ≤ b) :
    pref (f 0) j + pref (fun k => f k j) i =
      pref (fun k => f k 0) i + pref (f i) j := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    have hi' : i < l := by omega
    have ha := ih (by omega)
    have hb := adjacent_row_rises (f i) (f (i+1)) b (hh i (by omega)) (hh _ hi) (hv i hi') j hj
    rw [pref_add_rise (fun k => f k j) i, pref_add_rise (fun k => f k 0) i]
    omega

theorem color_from_rises (F : Nat → Fin 3) (l : Nat) (hv : ∀ i < l, F i ≠ F (i+1)) :
    (((F 0).val : Int) + 2 * (pref F l : Int) - (l : Int)) % 3 = ((F l).val : Int) := by
  induction l with
  | zero =>
    have h := (F 0).isLt
    simp only [pref, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    omega
  | succ l ih =>
    have ha := ih (fun i hi => hv i (by omega))
    have hb := color_step (F l) (F (l+1)) (hv l (by omega))
    rw [pref_add_rise]
    push_cast
    omega

theorem pref_congr (F G : Nat → Fin 3) (b : Nat) (h : ∀ j ≤ b, F j = G j) (j : Nat)
    (hj : j ≤ b) : pref F j = pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [pref_add_rise, pref_add_rise, ih (by omega), h j (by omega), h _ hj]

lemma pref_bounds (A : Word) {j b : Nat} (h : j ≤ b) :
    pref A j ≤ pref A b ∧ pref A b ≤ pref A j + (b-j) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [pref_succ]
    split <;> omega

theorem pref_le_length (F : Word) (j : Nat) : pref F j ≤ j := by
  simpa only [pref_zero, zero_add, Nat.sub_zero] using (pref_bounds F (Nat.zero_le j)).2

theorem necessary {b l : Nat} {A B : Word} (_ha : Valid b A) (_hb : Valid b B) {t : Nat}
    (ht : Occurs b l A B t) : t ∈ options b l A B := by
  classical
  obtain ⟨f, he, hv, hh, hcount⟩ := ht
  have h0 := he 0 (Nat.zero_le b)
  have hmod := color_from_rises (fun i => f i 0) l (fun i hi => hv i hi 0 (by omega))
  change (((f 0 0).val : Int) + 2 * (pref (fun i => f i 0) l : Int) - (l : Int)) % 3 =
    ((f l 0).val : Int) at hmod
  rw [h0.1, h0.2, hcount] at hmod
  have htbound := pref_le_length (fun i => f i 0) l
  rw [hcount] at htbound
  simp only [options, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hmod, ?_⟩
  intro j hj
  have grid := grid_rises f b l hv hh l j (le_refl l) hj
  rw [pref_congr (f 0) A b (fun k hk => (he k hk).1) j hj,
    pref_congr (f l) B b (fun k hk => (he k hk).2) j hj, hcount] at grid
  have hcol := pref_le_length (fun i => f i j) l
  omega

def color (x : Int) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

theorem color_eq (x : Int) (a : Fin 3) : color x = a ↔ x % 3 = (a.val : Int) := by
  rw [Fin.ext_iff]
  change (x % 3).toNat = a.val ↔ _
  omega

theorem color_ne (x y : Int) (h : y = x + 1 ∨ y = x - 1) : color x ≠ color y := by
  intro hh
  have he := (color_eq x (color y)).mp hh
  have hy := (color_eq y (color y)).mp rfl
  omega

theorem color_up (x y : Int) (h : y = x + 1 ∨ y = x - 1) :
    Up (color x) (color y) ↔ y = x+1 := by
  unfold Up color
  change ((x % 3).toNat + 1) % 3 = (y % 3).toNat ↔ _
  omega

theorem recover_word (b : Nat) (A : Word) (ha : Valid b A) (x : Int)
    (hx : x % 3 = ((A 0).val : Int)) :
    ∀ j ≤ b, color (x + 2 * (pref A j : Int) - (j : Int)) = A j := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [pref, color_eq] using hx
  | succ j ih =>
    intro hj
    have h0 := (color_eq _ _).mp (ih (by omega))
    have hn : (A j).val ≠ (A (j+1)).val := fun e => ha j (by omega) (Fin.ext e)
    have ha0 := (A j).isLt
    have ha1 := (A (j+1)).isLt
    rw [color_eq, pref_succ]
    by_cases h : ((A j).val + 1) % 3 = (A (j+1)).val
    · simp only [h, ite_true, Nat.cast_succ]
      omega
    · simp only [h, ite_false, add_zero, Nat.cast_succ]
      omega

theorem sufficient {b l : Nat} {A B : Word} (ha : Valid b A) (hb : Valid b B)
    {t : Nat} (ht : t ∈ options b l A B) : Occurs b l A B t := by
  classical
  simp only [options, Finset.mem_filter] at ht
  obtain ⟨hrt, hres, hbox⟩ := ht
  have htl : t ≤ l := by simpa using Finset.mem_range.mp hrt
  let k (i j : Nat) : Int := min ((pref A j : Int) + i) ((t : Int) + pref B j)
  let z (i j : Nat) : Int := ((A 0).val : Int) + 2 * k i j - i - j
  let f (i j : Nat) := color (z i j)
  have pstep (w : Word) (j : Nat) :
      (pref w j : Int) ≤ pref w (j+1) ∧
      (pref w (j+1) : Int) ≤ (pref w j : Int) + 1 := by
    rw [pref_succ]
    split <;> push_cast <;> omega
  have vstep (i j : Nat) :
      z (i+1) j = z i j + 1 ∨ z (i+1) j = z i j - 1 := by
    dsimp [z, k]
    omega
  have hstep (i j : Nat) :
      z i (j+1) = z i j + 1 ∨ z i (j+1) = z i j - 1 := by
    have hp := pstep A j
    have hq := pstep B j
    dsimp [z, k]
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := hbox j hj
    have e0 : k 0 j = (pref A j : Int) := by dsimp [k]; omega
    have e1 : k l j = (t : Int) + pref B j := by dsimp [k]; omega
    constructor
    · change color (((A 0).val : Int) + 2 * k 0 j - 0 - j) = A j
      rw [e0, sub_zero]
      apply recover_word b A ha _ _ j hj
      have hh := (A 0).isLt
      omega
    · change color (((A 0).val : Int) + 2 * k l j - l - j) = B j
      rw [e1]
      convert recover_word b B hb _ hres j hj using 2; ring
  · intro i _ j _
    exact color_ne _ _ (vstep i j)
  · intro i _ j _
    exact color_ne _ _ (hstep i j)
  · have e (i : Nat) : Up (f i 0) (f (i+1) 0) ↔ i < t := by
      change Up (color (z i 0)) (color (z (i+1) 0)) ↔ _
      rw [color_up _ _ (vstep i 0)]
      simp only [z, k, pref_zero, Nat.cast_zero, zero_add, add_zero, sub_zero, Nat.cast_add,
        Nat.cast_one]
      omega
    unfold pref
    calc
      _ = (Finset.range t).card := by
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [e]
        omega
      _ = _ := Finset.card_range _

def step (u v : Fin 3) : Int := if (u.val + 1) % 3 = v.val then 1 else -1

theorem steps_eq (A : Word) (h : Nat) :
    (∑ j ∈ Finset.range h, step (A j) (A (j+1))) = 2*(pref A h : Int) - h := by
  induction h with
  | zero => simp [pref_zero]
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, pref_succ]
    by_cases h' : ((A h).val + 1) % 3 = (A (h+1)).val <;> simp [step, h'] <;> omega

theorem local_iff {A B : Word} {H t : Nat} (ha : Valid 1 A) (hb : Valid 1 B) :
    Occurs 1 H A B t ↔ t ≤ H ∧
      (((A 0).val : Int) + 2*(t : Int) - H) % 3 = (B 0).val ∧
      0 ≤ (t : Int) + pref B 1 - pref A 1 ∧ (t : Int) + pref B 1 - pref A 1 ≤ H := by
  classical
  constructor
  · intro h
    have h' := necessary ha hb h
    simp only [options, Finset.mem_filter, Finset.mem_range] at h'
    exact ⟨by omega, h'.2.1, h'.2.2 1 le_rfl⟩
  · rintro ⟨hl, hmod, hb0, hb1⟩
    apply sufficient ha hb
    simp only [options, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hmod, ?_⟩
    intro j hj
    interval_cases j
    · simp only [pref_zero, Nat.cast_zero, add_zero, sub_zero]
      omega
    · exact ⟨hb0,hb1⟩

end Ladder

abbrev Row := Nat → Fin 3
abbrev Marks := Fin 4 → Nat → Fin 3
abbrev Frame := Nat → Row

def bot (H : Nat → Nat) (i : Nat) := 1 + ∑ j ∈ Finset.range i, (H j + 1)
def markX (i : Fin 4) := if i.val < 2 then i.val else i.val+1
def markY (n : Nat) (H : Nat → Nat) (j : Nat) :=
  if j = 0 then 0 else if j = 2*n+1 then bot H n else
    bot H ((j-1)/2) + (if j % 2=0 then H ((j-1)/2) else 0)
def liveAt (n : Nat) (H : Nat → Nat) (x y : Nat) :=
  ∀ i < n, ¬ (x = 2 ∧ bot H i < y ∧ y < bot H i+H i)

def leftRail (r : Row) : Ladder.Word := fun j => r (1-j)
def rightRail (r : Row) : Ladder.Word := fun j => r (3+j)
def crossRow (r : Row) : Int :=
  ∑ j ∈ Finset.range 2, Ladder.step (r (1+j)) (r (2+j))

def frameOK (n : Nat) (C : Marks) (R : Frame) : Prop :=
  (∀ j ≤ 2*n+1, ∀ x < 4, R j x ≠ R j (x+1)) ∧
  (∀ i ≤ n, ∀ x ≤ 4, R (2*i) x ≠ R (2*i+1) x) ∧
  (∀ i : Fin 4, ∀ j ≤ 2*n+1, R j (markX i) = C i j)

def holeWind (H : Nat) (a b : Row) (w : Int) : Prop :=
  ∃ l r : Nat, Ladder.Occurs 1 H (leftRail a) (leftRail b) l ∧
    Ladder.Occurs 1 H (rightRail a) (rightRail b) r ∧
    crossRow a - crossRow b + 2*((r : Int)-l) = 6*w

def modelFits (n : Nat) (M H : Nat → Nat) (C : Marks) (z : Nat → Int) : Prop :=
  ∃ R : Frame, frameOK n C R ∧ ∃ shift : Int, ∀ i < n, ∃ w : Int,
    (w-z i) % (M i : Int) = shift % (M i : Int) ∧
    holeWind (H i) (R (2*i+1)) (R (2*i+2)) w

def physicalFits (n : Nat) (M H : Nat → Nat) (C : Marks) (z : Nat → Int) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ x ≤ 4, ∀ y ≤ bot H n, liveAt n H x y →
      (x < 4 → liveAt n H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot H n → liveAt n H x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i : Fin 4, ∀ j ≤ 2*n+1, f (markX i) (markY n H j) = C i j) ∧
    ∃ shift : Int, ∀ i < n, ∃ w : Int,
      (w-z i) % (M i : Int) = shift % (M i : Int) ∧
      (∑ j ∈ Finset.range 2, (Ladder.step (f (1+j) (bot H i)) (f (2+j) (bot H i)) -
        Ladder.step (f (1+j) (bot H i+H i)) (f (2+j) (bot H i+H i)))) +
      (∑ j ∈ Finset.range (H i), (Ladder.step (f 3 (bot H i+j)) (f 3 (bot H i+j+1)) -
        Ladder.step (f 1 (bot H i+j)) (f 1 (bot H i+j+1)))) = 6*w

theorem railValid {a : Row} (ha : ∀ x < 4, a x ≠ a (x+1)) :
    Ladder.Valid 1 (leftRail a) ∧ Ladder.Valid 1 (rightRail a) := by
  constructor <;> intro j hj <;> have h0 : j = 0 := by omega
  · subst j
    exact (ha 0 (by decide)).symm
  · subst j
    exact ha 3 (by decide)

theorem cross_eq (a : Row) :
    crossRow a = Ladder.step (a 1) (a 2) + Ladder.step (a 2) (a 3) := by
  simp [crossRow, Finset.sum_range_succ]

namespace Geometry

theorem bot_zero (H : Nat → Nat) : bot H 0 = 1 := by simp [bot]

theorem bot_next (H : Nat → Nat) (i : Nat) :
    bot H (i+1) = bot H i + H i + 1 := by
  simp only [bot, Finset.sum_range_succ]
  omega

theorem bot_mono (H : Nat → Nat) : StrictMono (bot H) :=
  strictMono_nat_of_lt_succ fun i => by rw [bot_next]; omega

theorem bot_pos (H : Nat → Nat) (i : Nat) : 0 < bot H i := by
  have h := (bot_mono H).monotone (Nat.zero_le i)
  rw [bot_zero] at h
  omega

theorem between {H : Nat → Nat} {i j : Nat} (h : i < j) :
    bot H i + H i < bot H j := by
  have b := (bot_mono H).monotone (Nat.succ_le_iff.mpr h)
  rw [bot_next] at b
  omega

def owns (H : Nat → Nat) (n y i : Nat) :=
  i < n ∧ bot H i ≤ y ∧ y ≤ bot H i + H i

theorem own_unique {H : Nat → Nat} {n y i j : Nat} (a : owns H n y i)
    (b : owns H n y j) : i = j := by
  rcases a with ⟨_,al,ar⟩
  rcases b with ⟨_,bl,br⟩
  rcases lt_trichotomy i j with h | h | h
  · have := between (H := H) h
    omega
  · exact h
  · have := between (H := H) h
    omega

theorem own_exists {H : Nat → Nat} {n y : Nat} (lo : 0 < y) (hi : y < bot H n) :
    ∃ i, owns H n y i := by
  induction n with
  | zero => rw [bot_zero] at hi; omega
  | succ n ih =>
    by_cases hy : y < bot H n
    · obtain ⟨i,il,a,b⟩ := ih hy
      exact ⟨i,by omega,a,b⟩
    · rw [bot_next] at hi
      exact ⟨n,by omega,by omega,by omega⟩

noncomputable def assemble (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x y : Nat) : Fin 3 := by
  classical
  exact if h : ∃ i, owns H n y i then slab h.choose x (y - bot H h.choose)
    else if y = 0 then lower x else upper x

theorem assemble_on {H : Nat → Nat} {n i k : Nat} (hi : i < n) (hk : k ≤ H i)
    (lower upper : Nat → Fin 3) (slab : Nat → Nat → Nat → Fin 3) (x : Nat) :
    assemble H n lower upper slab x (bot H i+k) = slab i x k := by
  classical
  have ow : owns H n (bot H i+k) i := ⟨hi,by omega,by omega⟩
  have ex : ∃ j, owns H n (bot H i+k) j := ⟨i,ow⟩
  have eq := own_unique ex.choose_spec ow
  simp [assemble,ex,eq]

theorem assemble_zero (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x : Nat) : assemble H n lower upper slab x 0 = lower x := by
  classical
  have no : ¬ ∃ i, owns H n 0 i := by
    rintro ⟨i,_,le,_⟩
    have := bot_pos H i
    omega
  simp [assemble,no]

theorem assemble_end (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x : Nat) :
    assemble H n lower upper slab x (bot H n) = upper x := by
  classical
  have no : ¬ ∃ i, owns H n (bot H n) i := by
    rintro ⟨i,il,_,le⟩
    have := between (H := H) il
    omega
  simp [assemble,no,Nat.ne_of_gt (bot_pos H n)]

theorem mark_lo (n : Nat) (H : Nat → Nat) : markY n H 0 = 0 := by simp [markY]
theorem mark_hi (n : Nat) (H : Nat → Nat) : markY n H (2*n+1) = bot H n := by
  simp [markY]
theorem mark_bottom {n i : Nat} (H : Nat → Nat) (hi : i<n) :
    markY n H (2*i+1) = bot H i := by
  have h₀ : 2*i+1 ≠ 0 := by omega
  have h₁ : 2*i+1 ≠ 2*n+1 := by omega
  have h₂ : (2*i+1-1)/2 = i := by omega
  have h₃ : (2*i+1)%2 ≠ 0 := by omega
  simp only [markY, ite_eq_right h₀, ite_eq_right h₁, h₂, ite_eq_right h₃, Nat.add_zero]
theorem mark_top {n i : Nat} (H : Nat → Nat) (_hi : i<n) :
    markY n H (2*i+2) = bot H i + H i := by
  have d : (2*i+2-1)/2 = i := by omega
  have h₀ : 2*i+2 ≠ 0 := by omega
  have h₁ : 2*i+2 ≠ 2*n+1 := by omega
  have h₂ : (2*i+2)%2 = 0 := by omega
  simp only [markY,ite_eq_right h₀,ite_eq_right h₁,d,h₂,ite_true]
theorem mark_bridge {n i : Nat} (H : Nat → Nat) (hi : i≤n) :
    markY n H (2*i+1) = markY n H (2*i)+1 := by
  cases i with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, mark_lo]
    by_cases e : n=0
    · subst n; simp [markY,bot_zero]
    · exact (mark_bottom H (show 0<n by omega)).trans (bot_zero H)
  | succ i =>
    have e : 2*(i+1) = 2*i+2 := by omega
    rw [e,mark_top H (by omega)]
    by_cases last : i+1=n
    · have hh : 2*i+2+1=2*n+1 := by omega
      rw [hh,mark_hi,← last,bot_next]
    · rw [← e,mark_bottom H (by omega),bot_next]

theorem uncut {n x y : Nat} {H : Nat → Nat} (hx : x≠2) : liveAt n H x y := by
  intro i _ h; exact hx h.1
theorem live_floor (n : Nat) (H : Nat → Nat) (x : Nat) : liveAt n H x 0 := by
  intro j _ h; omega
theorem live_end (n : Nat) (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H n) := by
  intro j jn h
  have := between (H:=H) jn
  omega
theorem live_bottom {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i) := by
  intro j _ h
  by_cases e : j < i
  · have := between (H:=H) e
    omega
  · have b := (bot_mono H).monotone (show i≤j by omega)
    omega
theorem live_top {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i+H i) := by
  intro j _ h
  rcases lt_trichotomy j i with e|e|e
  · have := between (H:=H) e
    omega
  · subst j; omega
  · have := between (H:=H) e
    omega
theorem mark_cases {n j : Nat} (hj : j≤2*n+1) :
    j=0 ∨ j=2*n+1 ∨ ∃ i<n, j=2*i+1 ∨ j=2*i+2 := by
  by_cases z : j=0
  · exact Or.inl z
  by_cases last : j=2*n+1
  · exact Or.inr (Or.inl last)
  exact Or.inr (Or.inr ⟨(j-1)/2,by omega,by omega⟩)
theorem mark_live {n j : Nat} (H : Nat → Nat) (x : Nat) (hj : j≤2*n+1) :
    liveAt n H x (markY n H j) ∧ markY n H j ≤ bot H n := by
  rcases mark_cases hj with rfl|rfl|⟨i,il,rfl|rfl⟩
  · exact ⟨live_floor n H x,by simp [markY]⟩
  · rw [mark_hi]; exact ⟨live_end n H x,le_rfl⟩
  · rw [mark_bottom H il]
    exact ⟨live_bottom H x,(bot_mono H).monotone (by omega)⟩
  · rw [mark_top H il]
    exact ⟨live_top H x,Nat.le_of_lt (between il)⟩

def winding (f : Nat → Nat → Fin 3) (y h : Nat) : Int :=
    (∑ j ∈ Finset.range 2, (Ladder.step (f (1+j) y) (f (2+j) y) -
        Ladder.step (f (1+j) (y+h)) (f (2+j) (y+h)))) +
      (∑ j ∈ Finset.range h, (Ladder.step (f 3 (y+j)) (f 3 (y+j+1)) -
        Ladder.step (f 1 (y+j)) (f 1 (y+j+1))))

theorem winding_eq (f : Nat → Nat → Fin 3) (y h : Nat) :
    winding f y h = crossRow (fun x => f x y) - crossRow (fun x => f x (y+h)) +
    2*((Ladder.pref (fun j => f 3 (y+j)) h : Int) - Ladder.pref (fun j => f 1 (y+j)) h) := by
  simp only [winding, crossRow, Finset.sum_sub_distrib]
  have r := Ladder.steps_eq (fun j => f 3 (y+j)) h
  have l := Ladder.steps_eq (fun j => f 1 (y+j)) h
  simp only [← Nat.add_assoc] at r l
  omega

abbrev ProperGrid (n : Nat) (H : Nat → Nat) (f : Nat → Nat → Fin 3) :=
    ∀ x ≤ 4, ∀ y ≤ bot H n, liveAt n H x y →
      (x < 4 → liveAt n H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot H n → liveAt n H x (y+1) → f x y ≠ f x (y+1))

theorem physical_to_model {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (fit : physicalFits n M H C z) : modelFits n M H C z := by
  rcases fit with ⟨f, grid, marks, sh, winds⟩
  let R : Frame := fun j x => f x (markY n H j)
  refine ⟨R, ⟨?_, ?_, marks⟩, sh, ?_⟩
  · intro j hj x hx
    have a := mark_live H x hj
    exact (grid x (by omega) _ a.2 a.1).1 hx (mark_live H (x+1) hj).1
  · intro i hi x hx
    have p := mark_live H x (show 2*i ≤ 2*n+1 by omega)
    have q := mark_live H x (show 2*i+1 ≤ 2*n+1 by omega)
    have e := mark_bridge H hi
    dsimp [R]
    rw [e] at q ⊢
    exact (grid x hx _ p.2 p.1).2 (by omega) q.1
  · intro i hi
    obtain ⟨w,modulo,wind⟩ := winds i hi
    let y := bot H i
    have bound : y + H i < bot H n := between hi
    let l := fun j => f 1 (y+j)
    let r := fun j => f 3 (y+j)
    refine ⟨w,modulo,Ladder.pref l (H i),Ladder.pref r (H i),?_,?_,?_⟩
    · refine ⟨fun k j => f (1-j) (y+k), ?_, ?_, ?_, rfl⟩
      · intro j _
        simp [R,leftRail,y,mark_top H hi,mark_bottom H hi]
      · intro k hk j hj
        have h : 1-j ≠ 2 := by omega
        exact (grid (1-j) (by omega) (y+k) (by omega) (uncut h)).2 (by omega) (uncut h)
      · intro k hk j hj
        have je : j=0 := by omega
        subst j
        exact ((grid 0 (by decide) (y+k) (by omega) (uncut (by decide))).1 (by decide)
          (uncut (by decide))).symm
    · refine ⟨fun k j => f (3+j) (y+k), ?_, ?_, ?_, rfl⟩
      · intro j _
        simp [R,rightRail,y,mark_top H hi,mark_bottom H hi]
      · intro k hk j hj
        have h : 3+j ≠ 2 := by omega
        exact (grid (3+j) (by omega) (y+k) (by omega) (uncut h)).2 (by omega) (uncut h)
      · intro k hk j hj
        have je : j=0 := by omega
        subst j
        exact (grid 3 (by decide) (y+k) (by omega) (uncut (by decide))).1 (by decide)
          (uncut (by decide))
    · change winding f (bot H i) (H i) = 6*w at wind
      rw [winding_eq] at wind
      simpa only [R,mark_top H hi,mark_bottom H hi,l,r,y] using wind
structure Slab (h : Nat) (a b : Row) (w : Int) where
  F : Nat → Nat → Fin 3
  bot : ∀ x ≤ 4, F x 0 = a x
  top : ∀ x ≤ 4, F x h = b x
  hor : ∀ k ≤ h, ∀ x < 4, (x ≠ 1 ∧ x ≠ 2 ∨ k = 0 ∨ k = h) →
    F x k ≠ F (x+1) k
  ver : ∀ k < h, ∀ x ≤ 4, x ≠ 2 → F x k ≠ F x (k+1)
  wind : crossRow a - crossRow b +
    2*((Ladder.pref (F 3) h : Int)-Ladder.pref (F 1) h) = 6*w

theorem slab_of_wind {h : Nat} {a b : Row} {w : Int} (hp : 0 < h)
    (aval : ∀ x < 4, a x ≠ a (x+1)) (bval : ∀ x < 4, b x ≠ b (x+1))
    (hw : holeWind h a b w) : Nonempty (Slab h a b w) := by
  rcases hw with ⟨l,r,⟨L,le,lv,lh,lc⟩,⟨Q,qe,qv,qh,qc⟩,wind⟩
  let F : Nat → Nat → Fin 3 := fun x k =>
    match x with
    | 0 => L k 1
    | 1 => L k 0
    | 2 => if k=0 then a 2 else b 2
    | 3 => Q k 0
    | _ => Q k 1
  have bot' (x : Nat) (hx : x ≤ 4) : F x 0 = a x := by
    interval_cases x
    · exact (le 1 le_rfl).1
    · exact (le 0 (by decide)).1
    · simp [F]
    · exact (qe 0 (by decide)).1
    · exact (qe 1 le_rfl).1
  have top' (x : Nat) (hx : x ≤ 4) : F x h = b x := by
    interval_cases x
    · exact (le 1 le_rfl).2
    · exact (le 0 (by decide)).2
    · simp [F, Nat.ne_of_gt hp]
    · exact (qe 0 (by decide)).2
    · exact (qe 1 le_rfl).2
  refine ⟨⟨F,bot',top',?_,?_,?_⟩⟩
  · intro k hk x hx loc
    rcases loc with outer | rfl | rfl
    · have p : x = 0 ∨ x = 3 := by omega
      rcases p with rfl | rfl
      · exact (lh k hk 0 (by decide)).symm
      · exact qh k hk 0 (by decide)
    · rw [bot' x (by omega), bot' (x+1) (by omega)]
      exact aval x hx
    · rw [top' x (by omega), top' (x+1) (by omega)]
      exact bval x hx
  · intro k hk x hx outer
    have p : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
    rcases p with rfl | rfl | rfl | rfl
    · exact lv k hk 1 le_rfl
    · exact lv k hk 0 (by decide)
    · exact qv k hk 0 (by decide)
    · exact qv k hk 1 le_rfl
  · change crossRow a - crossRow b +
      2*((Ladder.pref (fun k => Q k 0) h : Int)-Ladder.pref (fun k => L k 0) h) = 6*w
    rw [qc,lc]
    exact wind
theorem cross_agree {a b : Row} (eq : ∀ x ≤ 4, a x = b x) : crossRow a = crossRow b := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [eq (1+j) (by omega), eq (2+j) (by omega)]

theorem paste {n : Nat} {H : Nat → Nat} {R : Frame} {C : Marks} {w : Fin n → Int}
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) (fr : frameOK n C R)
    (S : ∀ i : Fin n, Slab (H i) (R (2*i.val+1)) (R (2*i.val+2)) (w i)) :
    ∃ f : Nat → Nat → Fin 3, ProperGrid n H f ∧
      (∀ j ≤ 2*n+1, ∀ x ≤ 4, f x (markY n H j) = R j x) ∧
      ∀ i : Fin n, winding f (bot H i) (H i) = 6*w i := by
  classical
  let all := fun (i x k : Nat) => if h : i < n then (S ⟨i,h⟩).F x k else 0
  let f := assemble H n (R 0) (R (2*n+1)) all
  have on (i : Nat) (hi : i < n) (k : Nat) (hk : k ≤ H i) (x : Nat) :
      f x (bot H i+k) = (S ⟨i,hi⟩).F x k := by
    simpa only [f,all,dite_eq_left hi] using assemble_on hi hk (R 0) (R (2*n+1)) all x
  have bound (j : Nat) (hj : j ≤ 2*n+1) (x : Nat) (hx : x ≤ 4) :
      f x (markY n H j) = R j x := by
    rcases mark_cases hj with rfl|rfl|⟨i,hi,rfl|rfl⟩
    · rw [mark_lo]; apply assemble_zero
    · rw [mark_hi]; apply assemble_end
    · rw [mark_bottom H hi]
      simpa only [Nat.add_zero] using (on i hi 0 (by omega) x).trans ((S ⟨i,hi⟩).bot x hx)
    · rw [mark_top H hi]
      exact (on i hi _ le_rfl x).trans ((S ⟨i,hi⟩).top x hx)
  have frameH (j : Nat) (hj : j ≤ 2*n+1) (x : Nat) (hx : x < 4) :
      f x (markY n H j) ≠ f (x+1) (markY n H j) := by
    rw [bound j hj x (by omega),bound j hj (x+1) (by omega)]
    exact fr.1 j hj x hx
  have frameV (i : Nat) (hi : i ≤ n) (x : Nat) (hx : x ≤ 4) :
      f x (markY n H (2*i)) ≠ f x (markY n H (2*i)+1) := by
    rw [← mark_bridge H hi,bound (2*i) (by omega) x hx,bound (2*i+1) (by omega) x hx]
    exact fr.2.1 i hi x hx
  refine ⟨f, ?_, bound, ?_⟩
  · intro x hx y hy live
    by_cases floor : y = 0
    · subst y
      constructor
      · intro lt _; exact frameH 0 (by omega) x lt
      · intro _ _; simpa only [Nat.mul_zero,mark_lo] using frameV 0 (by omega) x hx
    by_cases ceiling : y = bot H n
    · subst y
      constructor
      · intro lt _; simpa only [mark_hi] using frameH (2*n+1) le_rfl x lt
      · intro lt _; omega
    obtain ⟨i, hi, start, finish⟩ := own_exists (H:=H) (n:=n) (by omega : 0<y) (by omega)
    let k := y - bot H i
    have yp : y = bot H i+k := by dsimp [k]; omega
    have kh : k ≤ H i := by dsimp [k]; omega
    constructor
    · intro lt next
      have permitted : (x≠1 ∧ x≠2 ∨ k=0 ∨ k=H i) := by
        by_cases b : k = 0
        · tauto
        by_cases t : k = H i
        · tauto
        left
        constructor
        · intro e
          exact next i hi ⟨by omega,by omega,by omega⟩
        · intro e
          exact live i hi ⟨e,by omega,by omega⟩
      rw [yp,on i hi k kh x,on i hi k kh (x+1)]
      exact (S ⟨i,hi⟩).hor k kh x lt permitted
    · intro ylt next
      by_cases top : k = H i
      · have eq : y = markY n H (2*(i+1)) := by
          rw [show 2*(i+1) = 2*i+2 by omega,mark_top H hi,yp,top]
        rw [eq]
        exact frameV (i+1) (by omega) x hx
      · have notMid : x ≠ 2 := by
          intro e
          have sz := large i hi
          by_cases kz : k=0
          · exact next i hi ⟨e,by omega,by omega⟩
          · exact live i hi ⟨e,by omega,by omega⟩
        rw [yp, Nat.add_assoc, on i hi k kh x, on i hi (k+1) (by omega) x]
        exact (S ⟨i,hi⟩).ver k (show k < H i by omega) x hx notMid
  · intro i
    rw [winding_eq]
    have botEq : crossRow (fun x => f x (bot H i)) = crossRow (R (2*i.val+1)) :=
      cross_agree (fun x hx => by simpa only [mark_bottom H i.isLt] using bound (2*i.val+1) (by omega) x hx)
    have topEq : crossRow (fun x => f x (bot H i+H i)) = crossRow (R (2*i.val+2)) :=
      cross_agree (fun x hx => by simpa only [mark_top H i.isLt] using bound (2*i.val+2) (by omega) x hx)
    have pr (x : Nat) : Ladder.pref (fun j => f x (bot H i+j)) (H i) = Ladder.pref ((S i).F x) (H i) :=
      Ladder.pref_congr _ _ (H i) (fun j hj => on i.val i.isLt j hj x) (H i) le_rfl
    rw [botEq,topEq,pr 3,pr 1]
    exact (S i).wind
theorem model_to_physical {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) (fit : modelFits n M H C z) :
    physicalFits n M H C z := by
  classical
  rcases fit with ⟨R, fr, sh, spec⟩
  choose w congr wind using (fun i : Fin n => spec i.val i.isLt)
  let S (i : Fin n) := Classical.choice (slab_of_wind (by have := large i.val i.isLt; omega)
    (fr.1 (2*i.val+1) (by omega)) (fr.1 (2*i.val+2) (by omega)) (wind i))
  obtain ⟨f,grid,marks,windingAll⟩ := paste hn large fr S
  refine ⟨f,grid,?_,sh,?_⟩
  · intro i j hj
    exact (marks j hj _ (by fin_cases i <;> decide)).trans (fr.2.2 i j hj)
  · intro i hi
    exact ⟨w ⟨i,hi⟩,congr ⟨i,hi⟩,windingAll ⟨i,hi⟩⟩
end Geometry

theorem physical_iff_model {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) :
    physicalFits n M H C z ↔ modelFits n M H C z :=
  ⟨Geometry.physical_to_model,Geometry.model_to_physical hn large⟩
def fixedFrame (j x : Nat) : Fin 3 :=
  if j % 2 = 0 then (if x % 2 = 0 then 0 else 1)
  else (if x % 2 = 0 then 1 else 0)

def fixedMarks (u : Fin 4) (j : Nat) := fixedFrame j (markX u)

theorem fixedFrameOK (holes : Nat) : frameOK holes fixedMarks fixedFrame := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro j _ x _; by_cases a : j % 2 = 0 <;> by_cases b : x % 2 = 0 <;>
      simp [fixedFrame, a, b, show (x+1)%2 = (if x % 2=0 then 1 else 0) by split <;> omega]
  · intro i _ x _; by_cases a : x % 2 = 0 <;> simp [fixedFrame,a]

theorem railsFixed {A B : Ladder.Word} (a : Ladder.Valid 1 A) (b : Ladder.Valid 1 B)
    (a0 : A 0 = 0) (a1 : A 1 = 1) (b0 : B 0 = 1) (b1 : B 1 = 0) (n t : Nat) :
    Ladder.Occurs 1 (3*n) A B t ↔ ∃ k<n, t=2+3*k := by
  have hr (X : Ladder.Word) : Ladder.pref X 1 =
      if ((X 0).val+1)%3 = (X 1).val then 1 else 0 := by
    rw [show 1=0+1 by decide, Ladder.pref_succ, Ladder.pref_zero]
    split <;> rfl
  rw [Ladder.local_iff a b,hr,hr,a0,b0,a1,b1]
  norm_num
  constructor
  · rintro ⟨h1,h2,_⟩; exact ⟨t/3,by omega,by omega⟩
  · rintro ⟨k,hk,rfl⟩; push_cast; omega

theorem holeFixed {holes : Nat} {R : Frame} (ok : frameOK holes fixedMarks R)
    {i : Nat} (hi : i<holes) (n : Nat) (hn : 0<n) (w : Int) :
    holeWind (3*n) (R (2*i+1)) (R (2*i+2)) w ↔ -((n:Int)-1) ≤ w ∧ w ≤ (n:Int)-1 := by
  have pin (x : Fin 4) (j : Nat) (hj : j≤2*holes+1) := ok.2.2 x j hj
  have botv : R (2*i+1) 0 = 1 ∧ R (2*i+1) 1 = 0 ∧ R (2*i+1) 3 = 0 ∧ R (2*i+1) 4 = 1 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | simpa [fixedMarks,fixedFrame,markX] using pin 0 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 1 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 2 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 3 (2*i+1) (by omega)
  have topv : R (2*i+2) 0 = 0 ∧ R (2*i+2) 1 = 1 ∧ R (2*i+2) 3 = 1 ∧ R (2*i+2) 4 = 0 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | simpa [fixedMarks,fixedFrame,markX] using pin 0 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 1 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 2 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 3 (2*i+2) (by omega)
  rcases botv with ⟨a0,a1,a3,a4⟩
  rcases topv with ⟨b0,b1,b3,b4⟩
  have z (j : Nat) (hj : j≤2*holes+1) (eq : R j 3 = R j 1) : crossRow (R j)=0 := by
    rw [cross_eq,eq]
    have he := ok.1 j hj 1 (by decide)
    exact (show ∀ a b : Fin 3, a≠b → Ladder.step a b + Ladder.step b a = 0 by decide) _ _ he
  have cross₁ := z _ (by omega) (a3.trans a1.symm)
  have cross₂ := z _ (by omega) (b3.trans b1.symm)
  have a := railValid (ok.1 (2*i+1) (by omega))
  have b := railValid (ok.1 (2*i+2) (by omega))
  have left := railsFixed a.1 b.1 a1 a0 b1 b0 n
  have right := railsFixed a.2 b.2 a3 a4 b3 b4 n
  constructor
  · rintro ⟨l,r,hl,hr,eq⟩
    obtain ⟨u,hu,rfl⟩ := (left _).mp hl
    obtain ⟨v,hv,rfl⟩ := (right _).mp hr
    rw [cross₁,cross₂] at eq
    push_cast at eq
    omega
  · rintro ⟨lo,hi'⟩
    let u := (-w).toNat
    let v := w.toNat
    have hu : u<n := by dsimp [u]; omega
    have hv : v<n := by dsimp [v]; omega
    refine ⟨2+3*u,2+3*v,(left _).mpr ⟨u,hu,rfl⟩,(right _).mpr ⟨v,hv,rfl⟩,?_⟩
    rw [cross₁,cross₂]
    dsimp [u,v]
    omega

theorem modelAvoid (n holes : Nat) (hn : 0<n) (names : Nat → Nat)
    (bounds : ∀ i<holes, names i < 2*n) :
    modelFits holes (fun _ => 2*n) (fun _ => 3*n) fixedMarks (fun i => (n:Int)-names i) ↔
      ∃ t : Fin (2*n), ∀ i<holes, t.val ≠ names i := by
  have norm (v : Int) : (0 : Int) ≤ v % (2*(n:Int)) ∧ v % (2*(n:Int)) < 2*(n:Int) :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  constructor
  · rintro ⟨R,ok,s,ws⟩
    let u := s % (2*(n:Int))
    have hb := norm s
    let t : Fin (2*n) := ⟨u.toNat,by dsimp [u]; omega⟩
    have et : (t.val : Int) = u := by dsimp [t,u]; omega
    refine ⟨t,?_⟩
    intro i hi he
    obtain ⟨w,eq,fit⟩ := ws i hi
    obtain ⟨lo,up⟩ := (holeFixed ok hi n hn w).mp fit
    push_cast at eq
    have m : w - (n - (names i:Int)) ≡ (names i : Int) [ZMOD 2*(n:Int)] := by
      change _ % _ = _ % _
      rw [eq,←he,et]
      simp [u]
    have m' := m.sub (Int.ModEq.refl (names i : Int))
    have zero : (w-(n:Int)) % (2*(n:Int)) = 0 := by
      simpa only [sub_sub_cancel, sub_self, Int.ModEq, Int.zero_emod,
        show w - (n - (names i:Int)) - names i = w-n by omega] using m'
    have pos : 0 ≤ w+(n:Int) := by omega
    have lt : w+(n:Int) < 2*(n:Int) := by omega
    have hcon : (w+(n:Int)) % (2*(n:Int)) = 0 := by
      rw [show w+(n:Int)=w-n+2*n by omega,Int.add_emod_right,zero]
    rw [Int.emod_eq_of_lt pos lt] at hcon
    omega
  · rintro ⟨t,avoid⟩
    refine ⟨fixedFrame,fixedFrameOK holes,t.val,?_⟩
    intro i hi
    let d : Int := (t.val:Int)-names i
    have dl : -(2*(n:Int)) < d ∧ d < 2*(n:Int) := by
      have := t.isLt; have := bounds i hi; dsimp [d]; omega
    have d0 : d ≠ 0 := by dsimp [d]; have := avoid i hi; omega
    let w := if d < 0 then (n:Int)+d else d-n
    refine ⟨w,?_,(holeFixed (fixedFrameOK holes) hi n hn w).mpr ?_⟩
    · push_cast
      dsimp [w,d]
      split
      · congr 1; omega
      · rw [show (t.val:Int)-names i-n-(n-names i) = t.val-2*n by omega, Int.sub_emod_right]
    · dsimp [w]; split <;> omega

noncomputable def actualFits (k holes : Nat) (names : Nat → Nat) : Prop := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  exact
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val

def flat (h i : Nat) := 1+i*(h+1)

theorem flat_eq (h i : Nat) : bot (fun _ => h) i = flat h i := by
  simp [bot,flat]

def boundary (holes h : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  ∀ x ≤ 4, x ≠ 2 →
    let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
    let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
    f x 0 = u ∧ f x (bot (fun _=>h) holes) = b ∧
    ∀ i < holes, f x (bot (fun _=>h) i) = b ∧ f x (bot (fun _=>h) i+h) = u

def PhysicalData (n holes : Nat) (names : Nat → Nat) (f : Nat → Nat → Fin 3)
    (t : Fin (2*n)) : Prop :=
  let h := fun _ : Nat => 3*n
  (∀ x≤4, ∀ y≤bot h holes,
    (¬ liveAt holes h x y → f x y=0) ∧
    (liveAt holes h x y →
      (x<4 → liveAt holes h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y<bot h holes → liveAt holes h x (y+1) → f x y ≠ f x (y+1)))) ∧
  boundary holes (3*n) f ∧
  ∀ i<holes, Geometry.winding f (bot h i) (h i) % (6*((2*n:Nat):Int)) =
    (6*((n:Int)-names i+t.val)) % (6*((2*n:Nat):Int))

def dataAtY (n holes : Nat) (names : Nat → Nat) (Y : Nat) : Prop :=
  ∃ f : Fin 5 → Fin (Y+1) → Fin 3, ∃ t : Fin (2*n),
    PhysicalData n holes names (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)) t

def finiteData (n holes : Nat) (names : Nat → Nat) : Prop :=
  dataAtY n holes names (bot (fun _=>3*n) holes)

theorem actual_eq (k holes : Nat) (names : Nat → Nat) :
    actualFits k holes names ↔ finiteData (k+1) holes names := by
  unfold finiteData
  rw [flat_eq]
  unfold dataAtY actualFits PhysicalData boundary Geometry.winding liveAt
  simp only [flat_eq,flat,Ladder.step]
  congr!

theorem boundaryMarks {holes h : Nat} {f : Nat → Nat → Fin 3} :
    boundary holes h f ↔ ∀ u : Fin 4, ∀ j≤2*holes+1,
      f (markX u) (markY holes (fun _=>h) j) = fixedMarks u j := by
  let H := fun _ : Nat => h
  constructor
  · intro m u j hj
    have hx : markX u ≤ 4 := by fin_cases u <;> decide
    have hn : markX u ≠ 2 := by fin_cases u <;> decide
    obtain ⟨a,b,c⟩ := m _ hx hn
    rcases Geometry.mark_cases hj with rfl|rfl|⟨i,hi,rfl|rfl⟩
    · rw [Geometry.mark_lo]; fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using a
    · rw [Geometry.mark_hi]; fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using b
    · rw [Geometry.mark_bottom _ hi]
      have v := (c i hi).1
      fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using v
    · rw [Geometry.mark_top _ hi]
      have v := (c i hi).2
      fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using v
  · intro m x hx hne
    obtain ⟨u,hu⟩ : ∃ u : Fin 4, markX u=x := by
      interval_cases x
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · contradiction
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    subst x
    have a := m u 0 (by omega)
    have b := m u (2*holes+1) le_rfl
    rw [Geometry.mark_lo] at a
    rw [Geometry.mark_hi] at b
    refine ⟨?_,?_,?_⟩
    · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using a
    · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using b
    · intro i hi
      have c := m u (2*i+1) (by omega)
      have d := m u (2*i+2) (by omega)
      rw [Geometry.mark_bottom _ hi] at c
      rw [Geometry.mark_top _ hi] at d
      constructor
      · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using c
      · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using d

theorem winding_congr_live {holes h : Nat} {f g : Nat → Nat → Fin 3}
    (eq : ∀ x≤4, ∀ y≤bot (fun _=>h) holes, liveAt holes (fun _=>h) x y → f x y=g x y)
    {i : Nat} (hi : i<holes) :
    Geometry.winding f (bot (fun _=>h) i) h = Geometry.winding g (bot (fun _=>h) i) h := by
  let H := fun _ : Nat => h
  have bound := Geometry.between (H:=H) hi
  change bot H i + h < bot H holes at bound
  let y := bot H i
  have atB (x : Nat) (hx : x≤4) : f x y = g x y := eq x hx y (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_bottom H x)
  have atT (x : Nat) (hx : x≤4) : f x (y+h) = g x (y+h) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_top H x)
  have atR (x : Nat) (hx : x≤4) (hn : x≠2) (j : Nat) (hj : j≤h) :
      f x (y+j) = g x (y+j) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.uncut hn)
  unfold Geometry.winding
  congr 1
  · apply Finset.sum_congr rfl; intro x hx
    have xx := Finset.mem_range.mp hx
    change Ladder.step (f (1+x) y) (f (2+x) y) - Ladder.step (f (1+x) (y+h)) (f (2+x) (y+h)) = _
    rw [atB _ (by omega),atB _ (by omega),atT _ (by omega),atT _ (by omega)]
  · apply Finset.sum_congr rfl; intro j hj
    have jj := Finset.mem_range.mp hj
    change Ladder.step (f 3 (y+j)) (f 3 (y+j+1)) - Ladder.step (f 1 (y+j)) (f 1 (y+j+1)) = _
    rw [show y+j+1=y+(j+1) by omega]
    rw [atR 3 (by decide) (by decide) j (by omega),atR 3 (by decide) (by decide) (j+1) (by omega),
      atR 1 (by decide) (by decide) j (by omega),atR 1 (by decide) (by decide) (j+1) (by omega)]

theorem sixCongr (v z t m : Int) :
    v % (6*m) = (6*(z+t)) % (6*m) ↔ ∃ w : Int, (w-z) % m = t % m ∧ v=6*w := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (show v ≡ 6*(z+t) [ZMOD 6*m] from h)
    refine ⟨z+t-m*q,?_,by linarith [show 6*m*q=6*(m*q) by ring]⟩
    apply Int.modEq_iff_dvd.mpr
    exact ⟨q,by ring⟩
  · rintro ⟨w,hm,rfl⟩
    have ha := (show w-z ≡ t [ZMOD m] from hm).add (Int.ModEq.refl z)
    have hb : w ≡ z+t [ZMOD m] := by simpa [add_comm t z] using ha
    exact hb.mul_left'

theorem finitePhysical (n holes : Nat) (hn : 0<n) (names : Nat → Nat) :
    finiteData n holes names ↔
    physicalFits holes (fun _=>2*n) (fun _=>3*n) fixedMarks (fun i=>(n:Int)-names i) := by
  classical
  let H := fun _ : Nat => 3*n
  let Y := bot H holes
  constructor
  · rintro ⟨f,t,grid,mark,winds⟩
    refine ⟨fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y),?_,boundaryMarks.mp mark,(t.val:Int),?_⟩
    · intro x hx y hy; exact (grid x hx y hy).2
    · intro i hi
      exact (sixCongr _ _ _ _).mp (winds i hi)
  · rintro ⟨f,grid,marks,s,winds⟩
    let c (x : Fin 5) (y : Fin (Y+1)) := if liveAt holes H x.val y.val then f x.val y.val else 0
    let d (x y : Nat) := c (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    have eval (x : Nat) (hx : x≤4) (y : Nat) (hy : y≤Y) :
        d x y = if liveAt holes H x y then f x y else 0 := by
      dsimp [d,c,Fin.ofNat]
      simp only [Nat.mod_eq_of_lt (show x<5 by omega),Nat.mod_eq_of_lt (show y<Y+1 by omega)]
    have el (x : Nat) (hx : x≤4) (y : Nat) (hy : y≤Y) (hl : liveAt holes H x y) :
        d x y = f x y := by rw [eval x hx y hy,ite_eq_left hl]
    let m : Int := ((2*n : Nat) : Int)
    have hm : 0 < m := by dsimp [m]; omega
    have lo := Int.emod_nonneg s (by omega : m ≠ 0)
    have hi := Int.emod_lt_of_pos s hm
    let t : Fin (2*n) := ⟨(s % m).toNat,by dsimp [m] at *; omega⟩
    have et : (t.val:Int) = s % m := by dsimp [t]; omega
    refine ⟨c,t,?_,boundaryMarks.mpr ?_,?_⟩
    · intro x hx y hy
      change (¬liveAt holes H x y → d x y = 0) ∧ _
      refine ⟨fun h => by rw [eval x hx y hy,ite_eq_right h],?_⟩
      intro l
      have tgrid := grid x hx y hy l
      change (x<4 → liveAt holes H (x+1) y → d x y ≠ d (x+1) y) ∧
        (y<Y → liveAt holes H x (y+1) → d x y ≠ d x (y+1))
      constructor
      · intro b c'
        rw [el _ hx _ hy l, el _ (by omega) _ hy c']; exact tgrid.1 b c'
      · intro b c'
        rw [el _ hx _ hy l,el _ hx _ (by omega) c']; exact tgrid.2 b c'
    · intro u j hj
      have hv := Geometry.mark_live H (markX u) hj
      change d (markX u) (markY holes H j) = fixedMarks u j
      rw [el _ (by fin_cases u <;> decide) _ hv.2 hv.1]
      exact marks u j hj
    · intro i ih
      change Geometry.winding d (bot H i) (H i) % (6*m) = (6*((n:Int)-names i+t.val)) % (6*m)
      rw [winding_congr_live (h:=3*n) el ih]
      obtain ⟨w,mod,wind⟩ := winds i ih
      apply (sixCongr _ _ _ _).mpr
      refine ⟨w,?_,wind⟩
      rw [et,Int.emod_emod]
      exact mod

theorem actualFits_iff (k holes : Nat) (hn : 0<holes) (names : Nat → Nat)
    (bounds : ∀ i<holes, names i < 2*(k+1)) :
    actualFits k holes names ↔ ∃ t : Fin (2*(k+1)), ∀ i<holes, t.val ≠ names i := by
  rw [actual_eq,finitePhysical _ _ (by omega),physical_iff_model hn (by intros; omega)]
  exact modelAvoid _ _ (by omega) names bounds

end PEqualNP.Outside.L_lib_2858

namespace PEqualNP.Outside.L_lib_2858
abbrev sz (k : Nat) := 2*(k+1)
def phys (k : Nat) (x : Fin (sz k) → Fin (sz k)) := actualFits k (sz k) (fun i => (x (Fin.ofNat (sz k) i)).val)
theorem physIff (k) (x : Fin (sz k) → Fin (sz k)) :
    phys k x ↔ ¬Function.Surjective x := by
  classical
  rw [phys,actualFits_iff _ _ (by unfold sz;omega) _ (by intro i _; exact (x _).isLt)]
  constructor
  · rintro ⟨t,ht⟩ sur
    obtain ⟨a,ha⟩ := sur t
    have h := ht a.val a.isLt
    simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt] at h
    exact h (by simpa [ha])
  · intro no
    unfold Function.Surjective at no
    push_neg at no
    obtain ⟨t,ht⟩ := no
    exact ⟨t, fun i _ eq => ht (Fin.ofNat (sz k) i) (Fin.ext eq.symm)⟩
def hist {p : Nat} (x : Fin p → Fin p) (a : Fin p) := (Finset.univ.filter (fun i => x i=a)).card
theorem histSum {p} (x : Fin p → Fin p) : ∑ a, hist x a=p := by
  simpa [hist] using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=x) (by simp)).symm
theorem histReal {p} (N : Fin p → Nat) (sum : ∑ i,N i=p) : ∃ x : Fin p → Fin p,∀ i,hist x i=N i := by
  classical
  let e : (Σ i, Fin (N i)) ≃ Fin p := Fintype.equivOfCardEq (by simpa using sum)
  refine ⟨fun v => (e.symm v).1,?_⟩
  intro i
  have eta (w : Σ j, Fin (N j)) (hh : w.1=i) : (⟨i,Fin.cast (congrArg N hh) w.2⟩ : Σ j, Fin (N j))=w := by
    obtain ⟨j,x⟩ := w
    dsimp at hh; subst j; rfl
  let d : {v : Fin p // (e.symm v).1=i} ≃ Fin (N i) :=
    { toFun := fun v => Fin.cast (congrArg N v.2) (e.symm v.val).2
      invFun := fun j => ⟨e ⟨i,j⟩,by simp⟩
      left_inv := by
        rintro ⟨v,hv⟩
        apply Subtype.ext
        apply e.symm.injective
        simp
        exact eta _ hv
      right_inv := by
        intro j
        apply Fin.ext
        exact congrArg (fun w : Σ t, Fin (N t) => w.2.val) (e.symm_apply_apply ⟨i,j⟩) }
  simpa [hist,Fintype.card_subtype] using Fintype.card_congr d
end PEqualNP.Outside.L_lib_2858

namespace PEqualNP.Outside.L_lib_2858
namespace Tern
open Finset

abbrev Vec (p : Nat) := Fin p → ZMod 3

def dot {p : Nat} (u e : Vec p) : ZMod 3 := u ⬝ᵥ e

def ones (p : Nat) : Vec p := fun _ => 1

theorem add3 : ∀ c t : ZMod 3, c + t + t + t = c := by decide
theorem cover3 : ∀ t c : ZMod 3, t ≠ 0 → c = 0 ∨ c = 0 + t ∨ c = 0 + t + t := by decide

theorem levels {α : Type*} [DecidableEq α] [AddGroup α] (S : Finset α) (f : α → ZMod 3) (e0 : α)
    (t : ZMod 3) (cl : ∀ e ∈ S, e + e0 ∈ S) (hf : ∀ e, f (e + e0) = f e + t) (nz : t ≠ 0) :
    3 * (S.filter (fun e => f e = 0)).card = S.card ∧
    3 * (S.filter (fun e => f e ≠ 0)).card = 2 * S.card := by
  have step : ∀ c, (S.filter (fun e => f e = c)).card ≤ (S.filter (fun e => f e = c + t)).card := by
    intro c
    apply Finset.card_le_card_of_injOn (fun e => e + e0)
    · intro e he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he ⊢
      exact ⟨cl e he.1, by rw [hf, he.2]⟩
    · intro a _ b _ hab
      exact add_right_cancel hab
  have tt : ∀ c : ZMod 3, c + t + t + t = c := fun c => add3 c t
  have eq : ∀ c, (S.filter (fun e => f e = c)).card = (S.filter (fun e => f e = c + t)).card := by
    intro c
    have a1 := step c
    have a2 := step (c + t)
    have a3 := step (c + t + t)
    rw [tt c] at a3
    omega
  have all : ∀ c, (S.filter (fun e => f e = c)).card = (S.filter (fun e => f e = 0)).card := by
    intro c
    have : c = 0 ∨ c = 0 + t ∨ c = 0 + t + t := cover3 t c nz
    rcases this with h | h | h
    · rw [h]
    · rw [h, ← eq 0]
    · rw [h, ← eq (0 + t), ← eq 0]
  have tot : S.card = ∑ c : ZMod 3, (S.filter (fun e => f e = c)).card :=
    Finset.card_eq_sum_card_fiberwise (by intro e _; simp)
  rw [Finset.sum_congr rfl (fun c _ => all c), Finset.sum_const, Finset.card_univ, ZMod.card] at tot
  have split : (S.filter (fun e => f e = 0)).card + (S.filter (fun e => f e ≠ 0)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  simp only [smul_eq_mul] at tot
  constructor
  · omega
  · omega

theorem dot_add_right {p} (u e f : Vec p) : dot u (e + f) = dot u e + dot u f := dotProduct_add _ _ _
theorem dot_add_left {p} (u v e : Vec p) : dot (u + v) e = dot u e + dot v e := add_dotProduct _ _ _
theorem dot_sub_right {p} (u e f : Vec p) : dot u (e - f) = dot u e - dot u f := dotProduct_sub _ _ _
theorem dot_smul_right {p} (c : ZMod 3) (u e : Vec p) : dot u (c • e) = c * dot u e := by
  simp [dot, dotProduct_smul]
theorem dot_smul_left {p} (c : ZMod 3) (u e : Vec p) : dot (c • u) e = c * dot u e := by
  simp [dot, smul_dotProduct]
theorem dot_single {p} (u : Vec p) (i : Fin p) : dot u (Pi.single i 1) = u i := by
  simp [dot, dotProduct_single]
theorem single_dot {p} (e : Vec p) (i : Fin p) : dot (Pi.single i 1) e = e i := by
  simp [dot, single_dotProduct]
theorem dot_zero {p} (u : Vec p) : dot u 0 = 0 := by simp [dot]
theorem dot_comm {p} (u e : Vec p) : dot u e = dot e u := dotProduct_comm _ _
theorem dot_ones_single {p} (i : Fin p) : dot (ones p) (Pi.single i 1) = 1 := by
  rw [dot_single]; rfl

def W (p : Nat) : Finset (Vec p) := univ.filter (fun e => dot (ones p) e = 0)

theorem mem_W {p} (e : Vec p) : e ∈ W p ↔ dot (ones p) e = 0 := by simp [W]

theorem cardW {p} (i0 : Fin p) : 3 * (W p).card = 3^p := by
  have := (levels (univ : Finset (Vec p)) (fun e => dot (ones p) e) (Pi.single i0 1) 1
    (by simp) (by intro e; rw [dot_add_right, dot_ones_single]) (by decide)).1
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact this

def NC {p} (u : Vec p) : Prop := ∃ i j, u i ≠ u j

theorem const_eq {p} (u : Vec p) (h : ¬ NC u) (i0 : Fin p) : u = u i0 • ones p := by
  funext a
  simp only [NC, not_exists, not_not] at h
  simp [ones, h a i0]

theorem const_dot {p} {u e : Vec p} (h : ¬ NC u) (he : e ∈ W p) : dot u e = 0 := by
  by_cases hp : Nonempty (Fin p)
  · obtain ⟨i0⟩ := hp
    rw [const_eq u h i0, dot_smul_left, (mem_W e).1 he, mul_zero]
  · simp only [dot, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    exact (hp ⟨i⟩).elim

def pair {p} (a b : Fin p) : Vec p := Pi.single a 1 - Pi.single b 1

theorem pair_W {p} (a b : Fin p) : pair a b ∈ W p := by
  rw [mem_W, pair, dot_sub_right, dot_ones_single, dot_ones_single, sub_self]

theorem dot_pair {p} (v : Vec p) (a b : Fin p) : dot v (pair a b) = v a - v b := by
  rw [pair, dot_sub_right, dot_single, dot_single]

theorem W_add {p} {e f : Vec p} (he : e ∈ W p) (hf : f ∈ W p) : e + f ∈ W p := by
  rw [mem_W] at *; rw [dot_add_right, he, hf, add_zero]

theorem detW {p} {v : Vec p} (hv : NC v) :
    3 * ((W p).filter (fun e => dot v e ≠ 0)).card = 2 * (W p).card := by
  obtain ⟨a, b, hab⟩ := hv
  exact (levels (W p) (fun e => dot v e) (pair a b) _ (fun e he => W_add he (pair_W a b))
    (fun e => by rw [dot_add_right, dot_pair]) (sub_ne_zero.2 hab)).2

def Wp {p} (u0 : Vec p) : Finset (Vec p) := (W p).filter (fun e => dot u0 e = 0)

theorem mem_Wp {p} (u0 e : Vec p) : e ∈ Wp u0 ↔ e ∈ W p ∧ dot u0 e = 0 := by simp [Wp]

theorem Wp_sub {p} (u0 : Vec p) : Wp u0 ⊆ W p := Finset.filter_subset _ _

theorem cardWp {p} {u0 : Vec p} (hu : NC u0) : 3 * (Wp u0).card = (W p).card := by
  obtain ⟨a, b, hab⟩ := hu
  exact (levels (W p) (fun e => dot u0 e) (pair a b) _ (fun e he => W_add he (pair_W a b))
    (fun e => by rw [dot_add_right, dot_pair]) (sub_ne_zero.2 hab)).1

def rel {p} (u v : Vec p) : Prop := ∃ c b : ZMod 3, c ≠ 0 ∧ ∀ i, c * u i + b = v i

theorem rel_eq {p} {u v : Vec p} (h : rel u v) : ∃ c b : ZMod 3, c ≠ 0 ∧ v = c • u + b • ones p := by
  obtain ⟨c, b, hc, h⟩ := h
  exact ⟨c, b, hc, funext fun i => by simp [ones, ← h i]⟩

theorem rel_dot {p} {u v e : Vec p} (h : rel u v) (he : e ∈ W p) : ∃ c : ZMod 3, c ≠ 0 ∧ dot v e = c * dot u e := by
  obtain ⟨c, b, hc, rfl⟩ := rel_eq h
  refine ⟨c, hc, ?_⟩
  rw [dot_comm, dot_add_right, dot_smul_right, dot_smul_right, dot_comm e u, dot_comm e (ones p),
    (mem_W e).1 he, mul_zero, add_zero]

theorem inv3 : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := by decide

theorem rel_symm {p} {u v : Vec p} (h : rel u v) : rel v u := by
  obtain ⟨c, b, hc, h⟩ := h
  refine ⟨c, -(c*b), hc, fun i => ?_⟩
  rw [← h i]
  linear_combination (u i) * inv3 c hc

theorem rel_NC {p} {u v : Vec p} (h : rel u v) (hu : NC u) : NC v := by
  obtain ⟨c, b, hc, h⟩ := h
  obtain ⟨i, j, hij⟩ := hu
  refine ⟨i, j, fun e => hij ?_⟩
  rw [← h i, ← h j] at e
  have := congrArg (fun z => c * (z - b)) e
  simp only [add_sub_cancel_right, ← mul_assoc, inv3 c hc, one_mul] at this
  exact this

theorem rel_refl {p} (u : Vec p) : rel u u := ⟨1, 0, by decide, fun i => by simp⟩

theorem rel_trans {p} {u v w : Vec p} (h1 : rel u v) (h2 : rel v w) : rel u w := by
  obtain ⟨c, b, hc, h1⟩ := h1
  obtain ⟨d, a, hd, h2⟩ := h2
  refine ⟨d*c, d*b + a, mul_ne_zero hd hc, fun i => ?_⟩
  rw [← h2 i, ← h1 i]; ring

theorem rel_vanish {p} {u0 v e : Vec p} (h : rel u0 v) (he : e ∈ Wp u0) : dot v e = 0 := by
  rw [mem_Wp] at he
  obtain ⟨c, _, hc⟩ := rel_dot h he.1
  rw [hc, he.2, mul_zero]

theorem vanish_rel {p} {u0 v : Vec p} (hu : NC u0) (hv : NC v)
    (h : ∀ e ∈ Wp u0, dot v e = 0) : rel u0 v := by
  obtain ⟨a, b, hab⟩ := hu
  set α := u0 b - u0 a with hα
  have hα0 : α ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have key : ∀ i, v i = v a + (u0 i - u0 a) * α * (v b - v a) := by
    intro i
    set γ := (u0 i - u0 a) * α
    have mem : pair i a - γ • pair b a ∈ Wp u0 := by
      rw [mem_Wp, mem_W, dot_sub_right, dot_smul_right, dot_pair, dot_pair, dot_sub_right,
        dot_smul_right, dot_pair, dot_pair]
      refine ⟨by simp [ones], ?_⟩
      simp only [γ, ← hα]
      linear_combination (-(u0 i - u0 a)) * inv3 α hα0
    have := h _ mem
    rw [dot_sub_right, dot_smul_right, dot_pair, dot_pair] at this
    linear_combination this
  have c0 : α * (v b - v a) ≠ 0 := by
    intro z
    apply hv.elim
    intro i hi
    obtain ⟨j, hj⟩ := hi
    apply hj
    rw [key i, key j]
    linear_combination (u0 i - u0 j) * z
  refine ⟨α * (v b - v a), v a - α * (v b - v a) * u0 a, c0, fun i => ?_⟩
  rw [key i]; ring

theorem detWp {p} {u0 v : Vec p} (hu : NC u0) (hv : NC v) (hr : ¬ rel u0 v) :
    3 * ((Wp u0).filter (fun e => dot v e ≠ 0)).card = 2 * (Wp u0).card := by
  have : ∃ e0 ∈ Wp u0, dot v e0 ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hr (vanish_rel hu hv hne)
  obtain ⟨e0, he0, hne⟩ := this
  refine (levels (Wp u0) (fun e => dot v e) e0 _ ?_ (fun e => dot_add_right _ _ _) hne).2
  intro e he
  rw [mem_Wp] at he he0 ⊢
  exact ⟨W_add he.1 he0.1, by rw [dot_add_right, he.2, he0.2, add_zero]⟩

theorem detWp_rel {p} {u0 v : Vec p} (hr : rel u0 v) :
    ((Wp u0).filter (fun e => dot v e ≠ 0)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact not_not.2 (rel_vanish hr he)

theorem det_const {p} {v : Vec p} (hv : ¬ NC v) (S : Finset (Vec p)) (hS : S ⊆ W p) :
    (S.filter (fun e => dot v e ≠ 0)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact not_not.2 (const_dot hv (hS he))

end Tern
end PEqualNP.Outside.L_lib_2858

namespace PEqualNP.Outside.L_lib_2858
namespace Tern
open Finset
open Classical

def hE {p R : Nat} (T : Fin R → Vec p) (e : Vec p) : Nat := (univ.filter (fun j => dot (T j) e ≠ 0)).card

theorem sum_hE {p R : Nat} (T : Fin R → Vec p) (S : Finset (Vec p)) :
    ∑ e ∈ S, hE T e = ∑ j, (S.filter (fun e => dot (T j) e ≠ 0)).card := by
  simp only [hE, Finset.card_filter]
  exact Finset.sum_comm

theorem hE_zero {p R : Nat} (T : Fin R → Vec p) : hE T 0 = 0 := by simp [hE, dot_zero]

theorem sum_erase_hE {p R : Nat} (T : Fin R → Vec p) (S : Finset (Vec p)) :
    ∑ e ∈ S.erase 0, hE T e = ∑ e ∈ S, hE T e := Finset.sum_erase _ (hE_zero T)

theorem zero_W (p : Nat) : (0 : Vec p) ∈ W p := by rw [mem_W, dot_zero]
theorem zero_Wp {p} (u0 : Vec p) : (0 : Vec p) ∈ Wp u0 := by
  rw [mem_Wp]; exact ⟨zero_W p, dot_zero _⟩

theorem cntW_le {p} (v : Vec p) (H : Nat) (hW : (W p).card = 3*H) :
    ((W p).filter (fun e => dot v e ≠ 0)).card = if NC v then 2*H else 0 := by
  split_ifs with h
  · have := detW h; omega
  · exact det_const h _ (subset_refl _)

theorem cntWp_le {p} (u0 v : Vec p) (hu : NC u0) (H : Nat) (hWp : (Wp u0).card = H) :
    3 * ((Wp u0).filter (fun e => dot v e ≠ 0)).card ≤ 2*H := by
  by_cases hv : NC v
  · by_cases hr : rel u0 v
    · rw [detWp_rel hr]; omega
    · rw [detWp hu hv hr, hWp]
  · rw [det_const hv _ (Wp_sub u0)]; omega

theorem sumW {p R} (T : Fin R → Vec p) (H : Nat) (hW : (W p).card = 3*H) :
    ∑ e ∈ (W p).erase 0, hE T e = 2*H * (univ.filter (fun j => NC (T j))).card := by
  rw [sum_erase_hE, sum_hE]
  simp only [cntW_le _ H hW]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem cardWerase {p} (H : Nat) (hW : (W p).card = 3*H) : ((W p).erase 0).card = 3*H - 1 := by
  rw [Finset.card_erase_of_mem (zero_W p), hW]

theorem cardWperase {p} (u0 : Vec p) (H : Nat) (hW : (Wp u0).card = H) : ((Wp u0).erase 0).card = H - 1 := by
  rw [Finset.card_erase_of_mem (zero_Wp u0), hW]

theorem Wp_erase_sub {p} (u0 : Vec p) : (Wp u0).erase 0 ⊆ (W p).erase 0 :=
  Finset.erase_subset_erase _ (Wp_sub u0)

theorem part1core {p R} (T : Fin R → Vec p) (H w : Nat) (hW : (W p).card = 3*H)
    (lower : ∀ e ∈ (W p).erase 0, w ≤ hE T e) : (3*H - 1) * w ≤ 2*H*R := by
  have h1 := Finset.card_nsmul_le_sum _ _ _ lower
  rw [sumW T H hW, cardWerase H hW, smul_eq_mul] at h1
  have h2 : (univ.filter (fun j => NC (T j))).card ≤ R := by
    simpa using Finset.card_filter_le (univ : Finset (Fin R)) (fun j => NC (T j))
  calc (3*H - 1) * w ≤ 2*H * (univ.filter (fun j => NC (T j))).card := h1
    _ ≤ 2*H*R := Nat.mul_le_mul_left _ h2

theorem part4core {p R} (T : Fin R → Vec p) (H w : Nat) (hW : (W p).card = 3*H)
    (i0 i1 : Fin p) (h01 : i0 ≠ i1) (hR : 0 < R) (h23 : 2*R ≤ 3*w)
    (lower : ∀ e ∈ (W p).erase 0, w ≤ hE T e) : H ≤ R := by
  have pmem : pair i0 i1 ∈ (W p).erase 0 := by
    refine Finset.mem_erase.2 ⟨fun z => ?_, pair_W i0 i1⟩
    have := congrFun z i0
    simp [pair, h01] at this
  obtain ⟨j0, hj0⟩ : ∃ j0, NC (T j0) := by
    by_contra hno
    push_neg at hno
    have := lower _ pmem
    have hz : hE T (pair i0 i1) = 0 := by
      rw [hE, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      exact not_not.2 (const_dot (hno j) (pair_W i0 i1))
    omega
  set u0 := T j0
  have hWp : (Wp u0).card = H := by have := cardWp hj0; omega
  have low := Finset.card_nsmul_le_sum _ _ _ (fun e he => lower e (Wp_erase_sub u0 he))
  rw [cardWperase u0 H hWp, smul_eq_mul, sum_erase_hE, sum_hE] at low
  have up : 3 * ∑ j, ((Wp u0).filter (fun e => dot (T j) e ≠ 0)).card ≤ 2*H*(R-1) := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    rw [detWp_rel (rel_refl u0), mul_zero, zero_add]
    have := Finset.sum_le_card_nsmul ((univ : Finset (Fin R)).erase j0)
      (fun j => 3 * ((Wp u0).filter (fun e => dot (T j) e ≠ 0)).card) (2*H)
      (fun j _ => cntWp_le u0 (T j) hj0 H hWp)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    linarith
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · subst h
      have := Finset.card_pos.2 ⟨_, Finset.mem_erase.1 pmem |>.2⟩
      have := Finset.card_lt_card (Finset.erase_ssubset (zero_W p))
      omega
    · exact h

  have e1 : 3 * ((H-1) * w) ≤ 2*H*(R-1) := by linarith
  have hH1 : H - 1 + 1 = H := by omega
  have hR1 : R - 1 + 1 = R := by omega
  nlinarith

theorem part2fcore {p R} (T : Fin R → Vec p) (H D : Nat) (hW : (W p).card = 3*H)
    (hD : 2*D + 1 = 3*H) (hH : 1 ≤ H)
    (peak : ∀ e ∈ (W p).erase 0, H*R ≤ D * hE T e) (u0 : Vec p) (hu : NC u0) :
    D * (univ.filter (fun j => rel u0 (T j))).card = R := by
  have hWp : (Wp u0).card = H := by have := cardWp hu; omega
  set R' := (univ.filter (fun j => NC (T j))).card with hR'
  have hsum := sumW T H hW
  have low := Finset.card_nsmul_le_sum _ _ _ peak
  rw [cardWerase H hW, smul_eq_mul, ← Finset.mul_sum, hsum] at low
  rw [← hR'] at low hsum
  have hR'le : R' ≤ R := by
    simpa using Finset.card_filter_le (univ : Finset (Fin R)) (fun j => NC (T j))
  have hDpos : 0 < D := by omega
  have hRR : R' = R := by
    have : (3*H-1) * (H*R) ≤ (3*H-1) * (H*R') := by
      have e : 3*H - 1 = 2*D := by omega
      rw [e] at low ⊢; linarith
    have := Nat.le_of_mul_le_mul_left this (by omega)
    have := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  have allNC : ∀ j, NC (T j) := by
    intro j
    by_contra hj
    have : R' < R := by
      rw [hR']
      calc (univ.filter (fun j => NC (T j))).card < (univ : Finset (Fin R)).card :=
            Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, Finset.mem_univ _, hj⟩)
        _ = R := by simp
    omega
  have exact : ∀ e ∈ (W p).erase 0, D * hE T e = H*R := by
    by_contra hne
    push_neg at hne
    obtain ⟨e0, he0, hne0⟩ := hne
    have lt := Finset.sum_lt_sum (f := fun _ => H*R) (g := fun e => D * hE T e) peak
      ⟨e0, he0, lt_of_le_of_ne (peak e0 he0) (Ne.symm hne0)⟩
    rw [Finset.sum_const, cardWerase H hW, smul_eq_mul, ← Finset.mul_sum, hsum, hRR] at lt
    have e : 3*H - 1 = 2*D := by omega
    rw [e] at lt
    linarith

  have s1 : ∑ e ∈ (Wp u0).erase 0, D * hE T e = (H-1) * (H*R) := by
    rw [Finset.sum_congr rfl (fun e he => exact e (Wp_erase_sub u0 he)), Finset.sum_const,
      cardWperase u0 H hWp, smul_eq_mul]
  rw [← Finset.mul_sum, sum_erase_hE, sum_hE] at s1
  set s := (univ.filter (fun j => rel u0 (T j))).card with hs
  have s2 : 3 * ∑ j, ((Wp u0).filter (fun e => dot (T j) e ≠ 0)).card = 2*H*(R - s) := by
    rw [Finset.mul_sum]
    have : ∀ j, 3 * ((Wp u0).filter (fun e => dot (T j) e ≠ 0)).card =
        if rel u0 (T j) then 0 else 2*H := by
      intro j
      split_ifs with h
      · rw [detWp_rel h]
      · rw [detWp hu (allNC j) h, hWp]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have split := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
      (p := fun j => rel u0 (T j))
    simp only [Finset.card_univ, Fintype.card_fin] at split
    rw [← hs] at split
    rw [show (univ.filter (fun j => ¬ rel u0 (T j))).card = R - s by omega]
    ring
  have hsR : s ≤ R := by
    simpa using Finset.card_filter_le (univ : Finset (Fin R)) (fun j => rel u0 (T j))

  have key : 3 * ((H-1) * (H*R)) = D * (2*H*(R-s)) := by rw [← s1, ← s2]; ring
  have key2 : 3 * ((H-1) * R) = D * (2*(R-s)) := by
    have : H * (3 * ((H-1) * R)) = H * (D * (2*(R-s))) := by
      calc H * (3 * ((H-1) * R)) = 3 * ((H-1) * (H*R)) := by ring
        _ = D * (2*H*(R-s)) := key
        _ = H * (D * (2*(R-s))) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have two : 2 * (D * s) = 2 * R := by
    zify [hsR, hH] at key2 hD ⊢
    linear_combination key2 + (R : ℤ) * hD
  omega
theorem rel_iff_form {p} {u v : Vec p} : rel u v ↔ ∃ c b : ZMod 3, c ≠ 0 ∧ u = c • v + b • ones p := by
  constructor
  · intro h; exact rel_eq (rel_symm h)
  · rintro ⟨c, b, hc, rfl⟩
    exact rel_symm ⟨c, b, hc, fun i => by simp [ones]⟩

def nz3 : Finset (ZMod 3) := univ.filter (fun c => c ≠ 0)
theorem nz3_card : nz3.card = 2 := by decide

theorem class6 {p} {v : Vec p} (hv : NC v) : (univ.filter (fun u => rel u v)).card = 6 := by
  have hset : univ.filter (fun u => rel u v) =
      (nz3 ×ˢ (univ : Finset (ZMod 3))).image (fun cb => cb.1 • v + cb.2 • ones p) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, nz3, rel_iff_form]
    constructor
    · rintro ⟨c, b, hc, rfl⟩
      exact ⟨(c, b), ⟨hc, trivial⟩, rfl⟩
    · rintro ⟨⟨c, b⟩, ⟨hc, _⟩, rfl⟩
      exact ⟨c, b, hc, rfl⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_product, nz3_card]
  · rfl
  intro x _ y _ hxy
  obtain ⟨i, j, hij⟩ := hv
  have hi := congrFun hxy i
  have hj := congrFun hxy j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one] at hi hj
  have h1 : (x.1 - y.1) * (v i - v j) = 0 := by linear_combination hi - hj
  have c1 : x.1 = y.1 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hij
  have c2 : x.2 = y.2 := by
    have := hi; rw [c1] at this; linear_combination this
  exact Prod.ext c1 c2

theorem part2bcore {p R} (T : Fin R → Vec p) (H D : Nat) (h3p : 3^p = 9*H)
    (hyp : ∀ u, NC u → D * (univ.filter (fun j => rel u (T j))).card = R)
    (e : Vec p) (he : e ∈ W p) (hne : e ≠ 0) : D * hE T e = H * R := by
  obtain ⟨a, ha⟩ : ∃ a, e a ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  set U := (univ : Finset (Vec p)).filter (fun u => dot u e ≠ 0) with hUdef
  have hU : 3 * U.card = 2 * 3^p := by
    have := (levels (univ : Finset (Vec p)) (fun u => dot u e) (Pi.single a 1) (e a) (by simp)
      (fun u => by rw [dot_add_left, single_dot]) ha).2
    rwa [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  have UNC : ∀ u ∈ U, NC u := fun u hu => by
    by_contra h; exact (mem_filter.1 hu).2 (const_dot h he)
  have s1 : ∑ u ∈ U, (univ.filter (fun j => rel u (T j))).card = 6 * hE T e := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, hE, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.card_filter]
    split_ifs with hj
    · have hTj : NC (T j) := by by_contra h; exact hj (const_dot h he)
      rw [mul_one, ← class6 hTj]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, U]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        obtain ⟨c, hc, hd⟩ := rel_dot (rel_symm h) he
        rw [hd]; exact mul_ne_zero hc hj
    · rw [mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hr
      obtain ⟨c, hc, hd⟩ := rel_dot hr he
      exact hj (by rw [hd]; exact mul_ne_zero hc (mem_filter.1 hu).2)
  have s2 : D * ∑ u ∈ U, (univ.filter (fun j => rel u (T j))).card = U.card * R := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun u hu => hyp u (UNC u hu)), Finset.sum_const,
      smul_eq_mul]
  rw [s1] at s2
  have hU6 : U.card = 6*H := by omega
  rw [hU6] at s2
  linarith

def lead {p} (i0 : Fin p) (v : Vec p) : Prop :=
  v i0 = 0 ∧ ∀ i, v i ≠ 0 → (∀ j, j < i → v j = 0) → v i = 1

noncomputable def Cset {p} (i0 : Fin p) : Finset (Vec p) := univ.filter (fun v => NC v ∧ lead i0 v)

theorem first_nz {p} (w : Vec p) (hw : w ≠ 0) : ∃ i, w i ≠ 0 ∧ ∀ j, j < i → w j = 0 := by
  have hne : (univ.filter (fun i => w i ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hw (funext fun i => by simpa using h (mem_univ i))
  refine ⟨_, (mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra h
  exact absurd (Finset.min'_le _ j (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 hj)

theorem NC_ne_zero {p} {v : Vec p} (hv : NC v) : v ≠ 0 := by
  rintro rfl; obtain ⟨i, j, h⟩ := hv; exact h rfl

theorem C_exists {p} (i0 : Fin p) (u : Vec p) (hu : NC u) : ∃ v ∈ Cset i0, rel u v := by
  set w := u - u i0 • ones p with hw
  have hw0 : w ≠ 0 := by
    intro h
    obtain ⟨i, j, hij⟩ := hu
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one, Pi.zero_apply] at hi hj
    exact hij (by linear_combination hi - hj)
  obtain ⟨i, hi, hlt⟩ := first_nz w hw0
  have hrel : rel u (w i • w) :=
    ⟨w i, -(w i * u i0), hi, fun l => by simp [hw, ones]; ring⟩
  refine ⟨w i • w, ?_, hrel⟩
  refine mem_filter.2 ⟨mem_univ _, rel_NC hrel hu, ?_, ?_⟩
  · simp [hw, ones]
  · intro l hl hbefore
    simp only [Pi.smul_apply, smul_eq_mul] at hl hbefore ⊢
    rcases lt_trichotomy l i with h | h | h
    · exact absurd (by rw [hlt l h, mul_zero]) hl
    · subst h; exact inv3 _ hi
    · have := hbefore i h
      rw [inv3 _ hi] at this
      exact absurd this one_ne_zero

theorem C_unique {p} (i0 : Fin p) {v v' : Vec p} (hv : v ∈ Cset i0) (hv' : v' ∈ Cset i0)
    (hr : rel v v') : v = v' := by
  obtain ⟨_, hvNC, hv0, hvl⟩ := mem_filter.1 hv
  obtain ⟨_, _, hv'0, hv'l⟩ := mem_filter.1 hv'
  obtain ⟨c, b, hc, h⟩ := hr
  have hb : b = 0 := by have := h i0; rw [hv0, hv'0, mul_zero, zero_add] at this; exact this
  subst hb
  obtain ⟨i, hi, hlt⟩ := first_nz v (NC_ne_zero hvNC)
  have v1 := hvl i hi hlt
  have hc1 : c = 1 := by
    have := hv'l i (by rw [← h i, v1]; simpa using hc)
      (fun j hj => by rw [← h j, hlt j hj]; simp)
    rw [← h i, v1] at this
    simpa using this
  subst hc1
  funext l
  rw [← h l]; simp

theorem C_count {p} (i0 : Fin p) (u : Vec p) (hu : NC u) :
    ((Cset i0).filter (fun v => rel u v)).card = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨v, hv, hr⟩ := C_exists i0 u hu
  refine ⟨v, ?_⟩
  ext v'
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hv', hr'⟩
    exact (C_unique i0 hv hv' (rel_trans (rel_symm hr) hr')).symm
  · rintro rfl; exact ⟨hv, hr⟩

theorem C_count0 {p} (i0 : Fin p) (u : Vec p) (hu : ¬ NC u) :
    ((Cset i0).filter (fun v => rel u v)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hr
  exact hu (rel_NC (rel_symm hr) (mem_filter.1 hv).2.1)

theorem C_card {p} (i0 : Fin p) : 6 * (Cset i0).card + 3 = 3^p := by
  have h1 : (univ.filter (fun u : Vec p => NC u)).card = 6 * (Cset i0).card := by
    calc (univ.filter (fun u : Vec p => NC u)).card
        = ∑ u, ((Cset i0).filter (fun v => rel u v)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          split_ifs with h
          · rw [C_count i0 u h]
          · rw [C_count0 i0 u h]
      _ = ∑ v ∈ Cset i0, (univ.filter (fun u => rel u v)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ v ∈ Cset i0, 6 := Finset.sum_congr rfl (fun v hv => class6 (mem_filter.1 hv).2.1)
      _ = 6 * (Cset i0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (univ.filter (fun u : Vec p => ¬ NC u)).card = 3 := by
    have : univ.filter (fun u : Vec p => ¬ NC u) = (univ : Finset (ZMod 3)).image (fun c => c • ones p) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨u i0, (const_eq u h i0).symm⟩
      · rintro ⟨c, rfl⟩ ⟨i, j, hij⟩
        exact hij (by simp [ones])
    rw [this, Finset.card_image_of_injective]
    · rfl
    · intro c d hcd
      have := congrFun hcd i0
      simpa [ones] using this
  have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Vec p))) (p := fun u => NC u)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h3
  omega

theorem part3exists {p} (i0 : Fin p) (D m : Nat) (hC : (Cset i0).card = D) :
    ∃ T : Fin (D*m) → Vec p, ∀ u, NC u → (univ.filter (fun j => rel u (T j))).card = m := by
  let eC : Fin D ≃ {v // v ∈ Cset i0} := ((Cset i0).equivFin.trans (finCongr hC)).symm
  let T : Fin (D*m) → Vec p := fun j => (eC (finProdFinEquiv.symm j).1).1
  refine ⟨T, fun u hu => ?_⟩
  have e1 : (univ.filter (fun j => rel u (T j))).card =
      (univ.filter (fun q : Fin D × Fin m => rel u (eC q.1).1)).card := by
    apply Finset.card_equiv finProdFinEquiv.symm
    intro j
    simp [T]
  have e2 : (univ.filter (fun q : Fin D × Fin m => rel u (eC q.1).1)) =
      (univ.filter (fun r => rel u (eC r).1)) ×ˢ (univ : Finset (Fin m)) := by
    ext q; simp
  have e3 : (univ.filter (fun r : Fin D => rel u (eC r).1)).card =
      ((Cset i0).filter (fun v => rel u v)).card := by
    apply Finset.card_bij (fun r _ => (eC r).1)
    · intro r hr
      exact mem_filter.2 ⟨(eC r).2, (mem_filter.1 hr).2⟩
    · intro a _ b _ h
      exact eC.injective (Subtype.ext h)
    · intro v hv
      obtain ⟨hvC, hr⟩ := mem_filter.1 hv
      exact ⟨eC.symm ⟨v, hvC⟩, mem_filter.2 ⟨mem_univ _, by simpa using hr⟩, by simp⟩
  rw [e1, e2, card_product, e3, C_count i0 u hu]
  simp

def lift {q} (a : Vec q) : Vec (q+2) := fun i => if h : 2 ≤ i.val then a ⟨i.val - 2, by omega⟩ else 0

def rm {q} (a : Vec q) : Vec (q+2) := Pi.single (⟨1, by omega⟩ : Fin (q+2)) 1 + lift a

theorem lift_add {q} (a b : Vec q) : lift (a + b) = lift a + lift b := by
  funext i; simp only [lift, Pi.add_apply]; split_ifs <;> simp

theorem lift_single {q} (r : Fin q) : lift (Pi.single r 1) = Pi.single (⟨r.val+2, by omega⟩ : Fin (q+2)) 1 := by
  funext i
  by_cases hi : 2 ≤ i.val
  · rw [lift, dif_pos hi]
    by_cases h : i.val = r.val + 2
    · have e1 : (⟨i.val - 2, by omega⟩ : Fin q) = r := Fin.ext (by simp; omega)
      have e2 : i = ⟨r.val+2, by omega⟩ := Fin.ext h
      rw [e1, e2]; simp
    · rw [Pi.single_eq_of_ne (fun e => h (by have := congrArg Fin.val e; simp at this; omega)),
        Pi.single_eq_of_ne (fun e => h (congrArg Fin.val e))]
  · rw [lift, dif_neg hi, Pi.single_eq_of_ne]
    intro e; apply hi; rw [e]; simp

theorem rmcount {q} (e : Vec (q+2)) (he : e ∈ W (q+2)) (hne : e ≠ 0) :
    2 * 3^q ≤ 3 * (univ.filter (fun a : Vec q => dot (rm a) e ≠ 0)).card := by
  by_cases h : ∃ r : Fin q, e ⟨r.val+2, by omega⟩ ≠ 0
  · obtain ⟨r, hr⟩ := h
    have := (levels (univ : Finset (Vec q)) (fun a => dot (rm a) e) (Pi.single r 1)
      (e ⟨r.val+2, by omega⟩) (by simp)
      (fun a => by rw [rm, rm, lift_add, ← add_assoc, dot_add_left, lift_single, single_dot]) hr).2
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    omega
  · push_neg at h
    have lz : ∀ a, dot (lift a) e = 0 := by
      intro a
      simp only [dot, dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      simp only [lift]
      split_ifs with hi
      · have := h ⟨i.val - 2, by omega⟩
        rw [show (⟨i.val - 2 + 2, by omega⟩ : Fin (q+2)) = i from Fin.ext (by simp; omega)] at this
        rw [this, mul_zero]
      · rw [zero_mul]
    have e1 : e ⟨1, by omega⟩ ≠ 0 := by
      intro z
      apply hne
      have hs := (mem_W e).1 he
      simp only [dot, dotProduct, ones, one_mul] at hs
      rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin (q+2)) ⟨1, by omega⟩ (by simp)] at hs
      · rw [z, add_zero] at hs
        funext i
        rcases Nat.lt_or_ge i.val 2 with hi | hi
        · rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; exact hs
          · rw [show i = ⟨1, by omega⟩ from Fin.ext h0]; exact z
        · have := h ⟨i.val - 2, by omega⟩
          rw [show (⟨i.val - 2 + 2, by omega⟩ : Fin (q+2)) = i from Fin.ext (by simp; omega)] at this
          exact this
      · intro i ⟨h0, h1⟩
        have := h ⟨i.val - 2, by
          have : i.val ≠ 0 := fun x => h0 (Fin.ext x)
          have : i.val ≠ 1 := fun x => h1 (Fin.ext x)
          omega⟩
        rw [show (⟨i.val - 2 + 2, by
          have : i.val ≠ 0 := fun x => h0 (Fin.ext x)
          have : i.val ≠ 1 := fun x => h1 (Fin.ext x)
          omega⟩ : Fin (q+2)) = i from Fin.ext (by
          have : i.val ≠ 0 := fun x => h0 (Fin.ext x)
          have : i.val ≠ 1 := fun x => h1 (Fin.ext x)
          simp; omega)] at this
        exact this
    have all : univ.filter (fun a : Vec q => dot (rm a) e ≠ 0) = univ := by
      apply Finset.filter_true_of_mem
      intro a _
      rw [rm, dot_add_left, lz, add_zero, single_dot]
      exact e1
    rw [all, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega

end Tern
end PEqualNP.Outside.L_lib_2858

namespace PEqualNP.Outside.L_lib_2858
namespace Glue
open Finset Tern
open Classical

def toZ {p} (u : Fin p → Fin 3) : Vec p := fun a => ((u a).val : ZMod 3)
def fromZ {p} (v : Vec p) : Fin p → Fin 3 := fun a => ⟨(v a).val, ZMod.val_lt _⟩
theorem toZ_fromZ {p} (v : Vec p) : toZ (fromZ v) = v := by
  funext a; simp [toZ, fromZ, ZMod.natCast_zmod_val]

noncomputable def ev {p} (x : Fin p → Fin p) : Vec p := fun a => ((hist x a : ℕ) : ZMod 3) - 1

theorem ev_W {p} (x : Fin p → Fin p) : ev x ∈ W p := by
  rw [mem_W]
  simp only [dot, dotProduct, ones, one_mul, ev, Finset.sum_sub_distrib, ← Nat.cast_sum, histSum]
  simp

theorem uniform' {p} {x : Fin p → Fin p} (sur : Function.Surjective x) (i : Fin p) : hist x i = 1 := by
  obtain ⟨v, rfl⟩ := sur i
  have inj := (Finite.injective_iff_surjective.mpr sur)
  have one : Finset.univ.filter (fun j => x j = x v) = {v} := by ext j; simp [inj.eq_iff]
  simp [hist, one]

theorem ev_surj {p} {x : Fin p → Fin p} (h : Function.Surjective x) : ev x = 0 := by
  funext a; simp [ev, uniform' h a]

theorem ev_ne {p} {x : Fin p → Fin p} (h : ¬ Function.Surjective x) : ev x ≠ 0 := by
  intro z
  apply h
  intro t
  by_contra ht
  push_neg at ht
  have h0 : hist x t = 0 := by
    rw [hist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; exact ht i
  have := congrFun z t
  simp [ev, h0] at this

theorem hE_smul {p R} (T : Fin R → Vec p) (e : Vec p) (s : ZMod 3) (hs : s ≠ 0) :
    hE T (s • e) = hE T e := by
  simp only [hE, dot_smul_right]
  congr 1; ext j; simp [hs]

theorem hitsCard {p R} (tag : Fin R → Fin p → Fin 3) (x : Fin p → Fin p) (P : Finset (Fin R))
    (hP : ∀ j, j ∈ P ↔ (∑ i, (tag j (x i)).val) % 3 ≠ (∑ a, (tag j a).val) % 3) :
    P.card = hE (fun j => toZ (tag j)) (ev x) := by
  rw [hE]
  congr 1
  ext j
  rw [hP, mem_filter]
  simp only [mem_univ, true_and]
  rw [Ne, ← ZMod.natCast_eq_natCast_iff', Nat.cast_sum, Nat.cast_sum]
  have h1 : ∑ i, ((tag j (x i)).val : ZMod 3) = ∑ a, (hist x a : ZMod 3) * toZ (tag j) a := by
    rw [← Finset.sum_fiberwise univ x (fun i => ((tag j (x i)).val : ZMod 3))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2])]
    simp [hist, toZ]
  have h2 : dot (toZ (tag j)) (ev x) =
      ∑ a, (hist x a : ZMod 3) * toZ (tag j) a - ∑ a, toZ (tag j) a := by
    simp only [dot, dotProduct, ev, mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h1, h2, Ne, sub_eq_zero]
  rfl

theorem ptw : ∀ c b x y : Fin 3, (c.val*x.val + b.val) % 3 = y.val ↔
    ((c.val : ZMod 3) * (x.val : ZMod 3) + (b.val : ZMod 3) = (y.val : ZMod 3)) := by decide
theorem cnz : ∀ c : Fin 3, c.val ≠ 0 ↔ (c.val : ZMod 3) ≠ 0 := by decide
theorem cinj : ∀ a b : Fin 3, (a.val : ZMod 3) = (b.val : ZMod 3) ↔ a = b := by decide

theorem sameIff {p} (u v : Fin p → Fin 3) :
    (∃ c b : Fin 3, c.val ≠ 0 ∧ ∀ i, (c.val*(u i).val + b.val) % 3 = (v i).val) ↔
      rel (toZ u) (toZ v) := by
  constructor
  · rintro ⟨c, b, hc, h⟩
    exact ⟨c.val, b.val, (cnz c).1 hc, fun i => (ptw _ _ _ _).1 (h i)⟩
  · rintro ⟨c, b, hc, h⟩
    refine ⟨⟨c.val, ZMod.val_lt c⟩, ⟨b.val, ZMod.val_lt b⟩, (cnz _).2 ?_, fun i => (ptw _ _ _ _).2 ?_⟩
    · simpa [ZMod.natCast_zmod_val] using hc
    · simpa [ZMod.natCast_zmod_val, toZ] using h i

theorem NCIff {p} (u : Fin p → Fin 3) : (∃ i j, u i ≠ u j) ↔ NC (toZ u) := by
  simp only [NC, toZ, Ne, cinj]

theorem realize {p} (i0 : Fin p) (e : Vec p) (he : e ∈ W p) (hne : e ≠ 0) :
    ∃ x : Fin p → Fin p, ¬ Function.Surjective x ∧ ∃ s : ZMod 3, s ≠ 0 ∧ ev x = s • e := by
  have per : ∀ z : ZMod 3, (1+z).val + (1+2*z).val = 2 := by decide
  have tot : ∑ a, (1 + e a).val + ∑ a, (1 + 2 * e a).val = 2 * p := by
    rw [← Finset.sum_add_distrib]; simp [per]; ring
  obtain ⟨s, hs, hle⟩ : ∃ s : ZMod 3, s ≠ 0 ∧ ∑ a, (1 + s * e a).val ≤ p := by
    by_cases h : ∑ a, (1 + e a).val ≤ p
    · exact ⟨1, by decide, by simpa using h⟩
    · exact ⟨2, by decide, by omega⟩
  let N0 := fun a => (1 + s * e a).val
  let N := fun a => N0 a + if a = i0 then p - ∑ b, N0 b else 0
  have hN : ∑ a, N a = p := by
    simp only [N, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
    have : ∑ b, N0 b ≤ p := hle
    omega
  obtain ⟨x, hx⟩ := histReal N hN
  have hsum0 : ∑ a, e a = 0 := by
    have := (mem_W e).1 he; simpa [dot, dotProduct, ones] using this
  have hcast : ((p - ∑ b, N0 b : ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_sum]
    simp only [N0, ZMod.natCast_zmod_val]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum0]
    simp
  have hev : ev x = s • e := by
    funext a
    simp only [ev, hx, N, Nat.cast_add]
    split_ifs with h
    · rw [hcast]; simp [N0, ZMod.natCast_zmod_val]
    · simp [N0, ZMod.natCast_zmod_val]
  refine ⟨x, fun hsur => ?_, s, hs, hev⟩
  have := ev_surj hsur
  rw [hev] at this
  exact hne ((smul_eq_zero.1 this).resolve_left hs)

end Glue
end PEqualNP.Outside.L_lib_2858

theorem PEqualNP.Outside.L_lib_2858 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let hits := fun (q R : Nat) (tag : Fin R → Fin p → Fin q) (x : V → Fin p) =>
    (Finset.univ : Finset (Fin R)).filter (fun j =>
      (∑ i : V, (tag j (x i)).val) % q ≠ (∑ nameIndex : Fin p, (tag j nameIndex).val) % q)
  let D := (3^(p-1)-1)/2
  let H := 3^(p-2)
  let same := fun (u v : Fin p → Fin 3) => ∃ c b : Fin 3, c.val ≠ 0 ∧
    ∀ i : Fin p, (c.val*(u i).val + b.val) % 3 = (v i).val
  let good := fun (R : Nat) (tag : Fin R → Fin p → Fin 3) (w : Nat) =>
    ∀ x, (¬ F x → (hits 3 R tag x).card=0) ∧ (F x → w ≤ (hits 3 R tag x).card)
  let peak := fun (R : Nat) (tag : Fin R → Fin p → Fin 3) => ∀ x,
    (¬ F x → (hits 3 R tag x).card=0) ∧ (F x → H*R ≤ D*(hits 3 R tag x).card)
  (∀ R w : Nat, 0 < R → ∀ tag, good R tag w → D*w ≤ H*R) ∧
  (∀ R : Nat, 0 < R → ∀ tag, peak R tag ↔
    ∀ u : Fin p → Fin 3, (∃ i j, u i ≠ u j) →
      D*((Finset.univ : Finset (Fin R)).filter (fun v => same u (tag v))).card = R) ∧
  (∀ R : Nat, 0 < R → ((∃ tag, peak R tag) ↔ D ∣ R)) ∧
  (∀ K : Nat, (∃ R w : Nat, 0 < R ∧ R ≤ K ∧ 2*R ≤ 3*w ∧ ∃ tag, good R tag w) ↔ H ≤ K)) := by
  classical
  intro k n p m V h bottom fits F hits D H same good peak
  have hF : ∀ x : V → Fin p, F x ↔ ¬ Function.Surjective x :=
    fun x => PEqualNP.Outside.L_lib_2858.physIff k x
  have hp2 : p - 2 = 2*k := by omega
  have hHdef : H = 3^(2*k) := by show 3^(p-2) = 3^(2*k); rw [hp2]
  have h3p : 3^p = 9*H := by
    rw [hHdef, show p = 2*k + 2 by omega, pow_add]; ring
  have hHpos : 1 ≤ H := by rw [hHdef]; exact Nat.one_le_pow _ _ (by norm_num)
  have hHodd : H % 2 = 1 := by
    rw [hHdef, Nat.pow_mod]; norm_num
  have hD : 2*D + 1 = 3*H := by
    have : 3^(p-1) = 3*H := by
      rw [hHdef, show p - 1 = 2*k + 1 by omega, pow_succ]; ring
    show 2*((3^(p-1)-1)/2) + 1 = 3*H
    rw [this]; omega
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hWc : (PEqualNP.Outside.L_lib_2858.Tern.W p).card = 3*H := by
    have := PEqualNP.Outside.L_lib_2858.Tern.cardW i0
    omega
  have hhits : ∀ R (tag : Fin R → Fin p → Fin 3) (x : V → Fin p), (hits 3 R tag x).card =
      PEqualNP.Outside.L_lib_2858.Tern.hE (fun j => PEqualNP.Outside.L_lib_2858.Glue.toZ (tag j))
        (PEqualNP.Outside.L_lib_2858.Glue.ev x) := by
    intro R tag x
    apply PEqualNP.Outside.L_lib_2858.Glue.hitsCard
    intro j
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have zeroOut : ∀ R (tag : Fin R → Fin p → Fin 3) (x : V → Fin p), ¬ F x → (hits 3 R tag x).card = 0 := by
    intro R tag x hx
    rw [hF, not_not] at hx
    rw [hhits, PEqualNP.Outside.L_lib_2858.Glue.ev_surj hx, PEqualNP.Outside.L_lib_2858.Tern.hE_zero]
  have inW : ∀ x : V → Fin p, F x → PEqualNP.Outside.L_lib_2858.Glue.ev x ∈ (PEqualNP.Outside.L_lib_2858.Tern.W p).erase 0 := by
    intro x hx
    rw [hF] at hx
    exact Finset.mem_erase.2 ⟨PEqualNP.Outside.L_lib_2858.Glue.ev_ne hx, PEqualNP.Outside.L_lib_2858.Glue.ev_W x⟩
  have trans : ∀ R (tag : Fin R → Fin p → Fin 3) (Q : ℕ → Prop), (∀ x, F x → Q (hits 3 R tag x).card) →
      ∀ e ∈ (PEqualNP.Outside.L_lib_2858.Tern.W p).erase 0,
        Q (PEqualNP.Outside.L_lib_2858.Tern.hE (fun j => PEqualNP.Outside.L_lib_2858.Glue.toZ (tag j)) e) := by
    intro R tag Q hQ e he
    obtain ⟨hne, heW⟩ := Finset.mem_erase.1 he
    obtain ⟨x, hx, s, hs, hev⟩ := PEqualNP.Outside.L_lib_2858.Glue.realize i0 e heW hne
    have := hQ x ((hF x).2 hx)
    rwa [hhits, hev, PEqualNP.Outside.L_lib_2858.Glue.hE_smul _ _ _ hs] at this
  have cntEq : ∀ R (tag : Fin R → Fin p → Fin 3) (u : Fin p → Fin 3),
      ((Finset.univ : Finset (Fin R)).filter (fun v => same u (tag v))).card =
      ((Finset.univ : Finset (Fin R)).filter (fun j => PEqualNP.Outside.L_lib_2858.Tern.rel
        (PEqualNP.Outside.L_lib_2858.Glue.toZ u) (PEqualNP.Outside.L_lib_2858.Glue.toZ (tag j)))).card := by
    intro R tag u
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_2858.Glue.sameIff u (tag j)
  have part2 : ∀ R : Nat, 0 < R → ∀ tag, peak R tag ↔
      ∀ u : Fin p → Fin 3, (∃ i j, u i ≠ u j) →
        D*((Finset.univ : Finset (Fin R)).filter (fun v => same u (tag v))).card = R := by
    intro R _ tag
    constructor
    · intro hpk u hu
      have low := trans R tag (fun c => H*R ≤ D*c) (fun x hx => (hpk x).2 hx)
      rw [cntEq]
      exact PEqualNP.Outside.L_lib_2858.Tern.part2fcore _ H D hWc hD hHpos low _
        ((PEqualNP.Outside.L_lib_2858.Glue.NCIff u).1 hu)
    · intro hyp x
      refine ⟨zeroOut R tag x, fun hx => ?_⟩
      have hyp' : ∀ u, PEqualNP.Outside.L_lib_2858.Tern.NC u →
          D * ((Finset.univ : Finset (Fin R)).filter (fun j => PEqualNP.Outside.L_lib_2858.Tern.rel u
            (PEqualNP.Outside.L_lib_2858.Glue.toZ (tag j)))).card = R := by
        intro u hu
        have := hyp (PEqualNP.Outside.L_lib_2858.Glue.fromZ u)
          ((PEqualNP.Outside.L_lib_2858.Glue.NCIff _).2 (by rwa [PEqualNP.Outside.L_lib_2858.Glue.toZ_fromZ]))
        rwa [cntEq, PEqualNP.Outside.L_lib_2858.Glue.toZ_fromZ] at this
      obtain ⟨hne, heW⟩ := Finset.mem_erase.1 (inW x hx)
      rw [hhits, PEqualNP.Outside.L_lib_2858.Tern.part2bcore _ H D h3p hyp' _ heW hne]
  refine ⟨?_, fun R hR tag => by convert part2 R hR tag, ?_, ?_⟩
  · intro R w _ tag hgood
    have low := trans R tag (fun c => w ≤ c) (fun x hx => (hgood x).2 hx)
    have := PEqualNP.Outside.L_lib_2858.Tern.part1core _ H w hWc low
    rw [show 3*H - 1 = 2*D by omega] at this
    nlinarith
  · intro R hR
    constructor
    · rintro ⟨tag, hpk⟩
      let u : Fin p → Fin 3 := fun a => if a = i0 then 1 else 0
      have hu : ∃ i j, u i ≠ u j := ⟨i0, i1, by simp [u, Ne.symm h01]⟩
      exact Dvd.intro _ ((part2 R hR tag).1 hpk u hu)
    · rintro ⟨mm, rfl⟩
      have hC : (PEqualNP.Outside.L_lib_2858.Tern.Cset i0).card = D := by
        have := PEqualNP.Outside.L_lib_2858.Tern.C_card i0
        omega
      obtain ⟨T, hT⟩ := PEqualNP.Outside.L_lib_2858.Tern.part3exists i0 D mm hC
      refine ⟨fun j => PEqualNP.Outside.L_lib_2858.Glue.fromZ (T j), (part2 _ hR _).2 ?_⟩
      intro u hu
      rw [cntEq]
      simp only [PEqualNP.Outside.L_lib_2858.Glue.toZ_fromZ]
      rw [hT _ ((PEqualNP.Outside.L_lib_2858.Glue.NCIff u).1 hu)]
  · intro K
    constructor
    · rintro ⟨R, w, hR, hRK, h23, tag, hgood⟩
      have low := trans R tag (fun c => w ≤ c) (fun x hx => (hgood x).2 hx)
      have := PEqualNP.Outside.L_lib_2858.Tern.part4core _ H w hWc i0 i1 h01 hR h23 low
      omega
    · intro hK
      have hcardA : Fintype.card (PEqualNP.Outside.L_lib_2858.Tern.Vec (2*k)) = H := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hHdef]
      let eA := Fintype.equivFinOfCardEq hcardA
      refine ⟨H, (2*H+2)/3, hHpos, hK, ?_, fun j => PEqualNP.Outside.L_lib_2858.Glue.fromZ
        (PEqualNP.Outside.L_lib_2858.Tern.rm (eA.symm j)), ?_⟩
      · have : H = 1 ∨ 3 ∣ H := by
          rcases Nat.eq_zero_or_pos k with hk | hk
          · left; rw [hHdef, hk]; rfl
          · right; rw [hHdef]; exact dvd_pow_self 3 (by omega)
        omega
      · intro x
        refine ⟨zeroOut H _ x, fun hx => ?_⟩
        obtain ⟨hne, heW⟩ := Finset.mem_erase.1 (inW x hx)
        rw [hhits]
        simp only [PEqualNP.Outside.L_lib_2858.Glue.toZ_fromZ]
        have hc := PEqualNP.Outside.L_lib_2858.Tern.rmcount (q := 2*k) _ heW hne
        have eqc : PEqualNP.Outside.L_lib_2858.Tern.hE
            (fun j => PEqualNP.Outside.L_lib_2858.Tern.rm (eA.symm j)) (PEqualNP.Outside.L_lib_2858.Glue.ev x) =
            (Finset.univ.filter (fun a : PEqualNP.Outside.L_lib_2858.Tern.Vec (2*k) =>
              PEqualNP.Outside.L_lib_2858.Tern.dot (PEqualNP.Outside.L_lib_2858.Tern.rm a)
                (PEqualNP.Outside.L_lib_2858.Glue.ev x) ≠ 0)).card := by
          rw [PEqualNP.Outside.L_lib_2858.Tern.hE]
          apply Finset.card_equiv eA.symm
          intro j
          simp
        rw [eqc]
        rw [← hHdef] at hc
        omega
