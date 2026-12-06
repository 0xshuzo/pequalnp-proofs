import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2150_aux

open Fin.NatCast

abbrev Color := ℕ → ℕ → Fin 3

abbrev band (b x : ℕ) : Prop := x % (b+3) ≤ b
def border (s b x : ℕ) : Prop := x ≤ b ∨ s*(b+3) ≤ x
def bound (s b : ℕ) : ℕ := s*(b+3)+b
def base (x y : ℕ) : Fin 3 := ((x+y : ℕ) : Fin 3)
def site (s b x y : ℕ) : Prop := x ≤ bound s b ∧ y ≤ bound s b ∧ (band b x ∨ band b y)
def pinned (s b x y : ℕ) : Prop := border s b x ∨ border s b y ∨ (band b x ∧ band b y)
def Valid (s b : ℕ) (f : Color) : Prop :=
  ∀ x y, site s b x y →
    (site s b (x+1) y → f x y ≠ f (x+1) y) ∧
    (site s b x (y+1) → f x y ≠ f x (y+1)) ∧
    (pinned s b x y → f x y = base x y)

def shade (a t : Fin 3) (k : Bool) : Fin 3 := a + (if k then 2*t else t)

theorem local_profile : ∀ a x y : Fin 3, a ≠ x → x ≠ y → y ≠ a →
    ∃ k : Bool, x = shade a 1 k ∧ y = shade a 2 k := by decide

theorem same_profile : ∀ (a : Fin 3) (k l : Bool),
    shade a 1 k ≠ shade (a+1) 1 l → shade a 2 k ≠ shade (a+1) 2 l → k = l := by decide

theorem unique_profile : ∀ (a : Fin 3) (k l : Bool), shade a 1 k = shade a 1 l → k = l := by decide

theorem unit_pattern : ∀ (a : Fin 3) (k : Bool),
    a ≠ shade a 1 k ∧ shade a 1 k ≠ shade a 2 k ∧ shade a 2 k ≠ a := by decide

theorem parallel_pattern : ∀ (a i : Fin 3) (k : Bool), shade a i k ≠ shade (a+1) i k := by decide

theorem base_right (x y : ℕ) : base x (y+1) = base x y + 1 := by
  unfold base
  push_cast
  ac_rfl

theorem base_down (x y : ℕ) : base (x+1) y = base x y + 1 := by
  unfold base
  push_cast
  ac_rfl

theorem base_span (x y : ℕ) : base x (y+3) = base x y := by
  unfold base
  push_cast
  simp

theorem base_swap (x y : ℕ) : base x y = base y x := by simp [base, Nat.add_comm]

theorem valid_transpose {s b : ℕ} {f : Color} (h : Valid s b f) :
    Valid s b (fun x y => f y x) := by
  intro x y hxy
  have flip (x y : ℕ) : site s b x y → site s b y x := by
    rintro ⟨hx,hy,h⟩
    exact ⟨hy,hx,h.elim Or.inr Or.inl⟩
  obtain ⟨h₁,h₂,h₃⟩ := h y x (flip _ _ hxy)
  refine ⟨fun hh => h₂ (flip _ _ hh), fun hh => h₁ (flip _ _ hh),?_⟩
  intro hp
  rw [base_swap]
  apply h₃
  unfold pinned at *
  tauto

theorem digits (b q r : ℕ) (hr : r < b+3) :
    (q*(b+3)+r) / (b+3) = q ∧ (q*(b+3)+r) % (b+3) = r := by
  have h : 0 < b+3 := by omega
  rw [Nat.mul_comm q (b+3),Nat.mul_add_div h,Nat.mul_add_mod,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem coord_le {s b q r : ℕ} (hq : q ≤ s) (hr : r ≤ b) : q*(b+3)+r ≤ bound s b := by
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hq) hr

theorem cap_range {s b q : ℕ} (hq : q < s) {t : ℕ} (ht : t ≤ 3) :
    q*(b+3)+b+t ≤ bound s b := by
  have h := Nat.mul_le_mul_right (b+3) (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at h
  unfold bound
  omega

theorem cap_band0 (b q : ℕ) : band b (q*(b+3)+b) := by
  unfold band
  rw [(digits b q b (by omega)).2]

theorem cap_band3 (b q : ℕ) : band b (q*(b+3)+b+3) := by
  have h : q*(b+3)+b+3 = (q+1)*(b+3) + 0 := by ring
  unfold band
  rw [h,(digits b (q+1) 0 (by omega)).2]
  omega

theorem profile_at {s b : ℕ} {f : Color} (hf : Valid s b f)
    {x q : ℕ} (hx : x ≤ bound s b) (hxb : band b x) (hq : q < s) :
    ∃ k : Bool, let y := q*(b+3)+b
      f x (y+1) = shade (base x y) 1 k ∧ f x (y+2) = shade (base x y) 2 k := by
  let y := q*(b+3)+b
  have hs (t : ℕ) (ht : t ≤ 3) : site s b x (y+t) :=
    ⟨hx,cap_range hq ht,Or.inl hxb⟩
  have hstart : f x y = base x y :=
    (hf x y (by simpa using hs 0 (by decide))).2.2 (Or.inr (Or.inr ⟨hxb,cap_band0 b q⟩))
  have hend : f x (y+3) = base x y := by
    rw [← base_span x y]
    exact (hf x (y+3) (hs 3 (by decide))).2.2 (Or.inr (Or.inr ⟨hxb,cap_band3 b q⟩))
  have h0 := (hf x y (by simpa using hs 0 (by decide))).2.1 (hs 1 (by decide))
  have h1 := (hf x (y+1) (hs 1 (by decide))).2.1 (hs 2 (by decide))
  have h2 := (hf x (y+2) (hs 2 (by decide))).2.1 (hs 3 (by decide))
  rw [hstart] at h0
  rw [show y+2+1=y+3 by omega,hend] at h2
  exact local_profile _ _ _ h0 h1 h2

theorem profile_strip {s b : ℕ} {f : Color} (hf : Valid s b f)
    {a q : ℕ} (ha : a ≤ s) (hq : q < s) :
    ∃ k : Bool, ∀ r ≤ b, let x := a*(b+3)+r
      let y := q*(b+3)+b
      f x (y+1) = shade (base x y) 1 k ∧ f x (y+2) = shade (base x y) 2 k := by
  let y := q*(b+3)+b
  let x (r : ℕ) := a*(b+3)+r
  have hbound (r : ℕ) (hr : r ≤ b) : x r ≤ bound s b := coord_le ha hr
  have hband (r : ℕ) (hr : r ≤ b) : band b (x r) := by
    unfold band x
    rwa [(digits b a r (by omega)).2]
  obtain ⟨k,hk⟩ := profile_at hf (hbound 0 (by omega)) (hband 0 (by omega)) hq
  refine ⟨k,?_⟩
  intro r hr
  induction r with
  | zero => exact hk
  | succ r ih =>
    have prev := ih (by omega)
    obtain ⟨l,hl⟩ := profile_at hf (hbound (r+1) hr) (hband (r+1) hr) hq
    have hs (u t : ℕ) (hu : u ≤ b) (ht : t ≤ 3) : site s b (x u) (y+t) :=
      ⟨hbound u hu,cap_range hq ht,Or.inl (hband u hu)⟩
    change f (x r) (y+1) = _ ∧ f (x r) (y+2) = _ at prev
    change f (x (r+1)) (y+1) = _ ∧ f (x (r+1)) (y+2) = _ at hl
    have hh := (hf (x r) (y+1) (hs r 1 (by omega) (by decide))).1 (hs (r+1) 1 hr (by decide))
    have hv := (hf (x r) (y+2) (hs r 2 (by omega) (by decide))).1 (hs (r+1) 2 hr (by decide))
    have ex : x (r+1) = x r + 1 := by simp [x,Nat.add_assoc]
    rw [← ex,prev.1,hl.1,ex,base_down] at hh
    rw [← ex,prev.2,hl.2,ex,base_down] at hv
    have he := same_profile (base (x r) y) k l hh hv
    exact he.symm ▸ hl

def road (b x : ℕ) (k : ℕ → Bool) (y : ℕ) : Fin 3 :=
  if band b y then base x y
  else shade (base x (y/(b+3)*(b+3)+b)) ((y%(b+3)-b : ℕ) : Fin 3) (k (y/(b+3)))

theorem coord_expand (b y : ℕ) : y/(b+3)*(b+3)+y%(b+3) = y := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem road_at (b x : ℕ) (k : ℕ → Bool) (q r : ℕ) (hr : r < b+3) :
    road b x k (q*(b+3)+r) =
      if r ≤ b then base x (q*(b+3)+r)
      else shade (base x (q*(b+3)+b)) ((r-b : ℕ) : Fin 3) (k q) := by
  simp only [road, band, (digits b q r hr).1, (digits b q r hr).2]

theorem road_off (b x : ℕ) (k : ℕ → Bool) (y : ℕ) (hk : k (y/(b+3)) = false) :
    road b x k y = base x y := by
  by_cases hy : band b y
  · simp [road,hy]
  · have hb : b ≤ y % (b+3) := by unfold band at hy; omega
    simp only [road,hy,ite_false,hk,shade,Bool.false_eq_true]
    unfold base
    rw [← Nat.cast_add]
    congr 1
    have he := coord_expand b y
    omega

theorem road_proper (b x : ℕ) (k : ℕ → Bool) (y : ℕ) : road b x k y ≠ road b x k (y+1) := by
  let q := y/(b+3)
  let r := y%(b+3)
  have hr : r < b+3 := Nat.mod_lt _ (by omega)
  have eq : q*(b+3)+r = y := coord_expand b y
  by_cases h : r < b
  · rw [← eq,road_at _ _ _ q r hr,show q*(b+3)+r+1=q*(b+3)+(r+1) by omega,
      road_at _ _ _ q (r+1) (by omega)]
    rw [ite_eq_left h.le,ite_eq_left (Nat.succ_le_of_lt h)]
    rw [show q*(b+3)+(r+1)=q*(b+3)+r+1 by omega,base_right]
    exact (by decide : ∀ a : Fin 3, a ≠ a+1) _
  · have hs : r = b ∨ r = b+1 ∨ r = b+2 := by omega
    rcases hs with hs|hs|hs
    · rw [← eq,hs,road_at _ _ _ q b (by omega),
        show q*(b+3)+b+1=q*(b+3)+(b+1) by omega,road_at _ _ _ q (b+1) (by omega)]
      simpa using (unit_pattern (base x (q*(b+3)+b)) (k q)).1
    · rw [← eq,hs,road_at _ _ _ q (b+1) (by omega),
        show q*(b+3)+(b+1)+1=q*(b+3)+(b+2) by omega,road_at _ _ _ q (b+2) (by omega)]
      simpa using (unit_pattern (base x (q*(b+3)+b)) (k q)).2.1
    · rw [← eq,hs,road_at _ _ _ q (b+2) (by omega),
        show q*(b+3)+(b+2)+1=(q+1)*(b+3)+0 by ring,road_at _ _ _ (q+1) 0 (by omega)]
      have he : base x ((q+1)*(b+3)+0) = base x (q*(b+3)+b) := by
        rw [show (q+1)*(b+3)+0=q*(b+3)+b+3 by ring,base_span]
      rw [ite_eq_right (by omega : ¬ b+2 ≤ b),ite_eq_left (Nat.zero_le b),he,show b+2-b=2 by omega]
      exact (unit_pattern (base x (q*(b+3)+b)) (k q)).2.2

theorem road_parallel (b x : ℕ) (k : ℕ → Bool) (y : ℕ) :
    road b x k y ≠ road b (x+1) k y := by
  by_cases hy : band b y
  · simp only [road,hy,ite_true,base_down]
    exact (by decide : ∀ a : Fin 3, a ≠ a+1) _
  · simp only [road,hy,ite_false,base_down]
    exact parallel_pattern _ _ _

def useFlag (s : ℕ) (A : ℕ → ℕ → Bool) (a q : ℕ) : Bool :=
  if 0 < a ∧ a < s then A (a-1) q else false

def paint (s b : ℕ) (A B : ℕ → ℕ → Bool) (x y : ℕ) : Fin 3 :=
  if band b x then road b x (useFlag s A (x/(b+3))) y
  else if band b y then road b y (useFlag s B (y/(b+3))) x
  else base x y

theorem paint_swap (s b : ℕ) (A B : ℕ → ℕ → Bool) (x y : ℕ) :
    paint s b A B x y = paint s b B A y x := by
  by_cases hx : band b x <;> by_cases hy : band b y <;> simp [paint,road,hx,hy,base_swap x y]

theorem band_step {b y : ℕ} (h : band b y) : (y+1)/(b+3) = y/(b+3) := by
  have eq := coord_expand b y
  conv_lhs => rw [← eq]
  rw [show y/(b+3)*(b+3)+y%(b+3)+1=y/(b+3)*(b+3)+(y%(b+3)+1) by omega]
  exact (digits b (y/(b+3)) _ (by unfold band at h; omega)).1

theorem paint_step {s b : ℕ} (A B : ℕ → ℕ → Bool) {x y : ℕ}
    (h : site s b x y) (h' : site s b x (y+1)) : paint s b A B x y ≠ paint s b A B x (y+1) := by
  by_cases hx : band b x
  · simp only [paint,hx,ite_true]
    exact road_proper _ _ _ _
  · have hy := h.2.2.resolve_left hx
    have hy' := h'.2.2.resolve_left hx
    simp only [paint,hx,hy,hy',ite_false,ite_true,band_step hy]
    exact road_parallel _ _ _ _

theorem div_bound {s b x : ℕ} (hx : x ≤ bound s b) : x/(b+3) ≤ s := by
  have h : x < (s+1)*(b+3) := by unfold bound at hx; rw [Nat.succ_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<b+3)).mpr h)

theorem not_band_div {s b x : ℕ} (hx : x ≤ bound s b) (hn : ¬ band b x) : x/(b+3) < s := by
  have hk := div_bound hx
  have he := coord_expand b x
  by_contra! h
  have eq : x/(b+3)=s := by omega
  rw [eq] at he
  unfold bound at hx
  unfold band at hn
  omega

theorem band_border {s b x : ℕ} (hx : x ≤ bound s b) (hb : band b x) :
    ¬ border s b x ↔ 0 < x/(b+3) ∧ x/(b+3) < s := by
  have eq := coord_expand b x
  have hd := div_bound hx
  unfold border
  constructor
  · intro h
    constructor
    · by_contra hn
      have hh : x/(b+3)=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hn)
      have hRem : x%(b+3) = x := by simpa [hh] using eq
      exact h (Or.inl (hRem ▸ hb))
    · by_contra! hn
      have hh : x/(b+3)=s := by omega
      rw [hh] at eq
      exact h (Or.inr (by omega))
  · rintro ⟨h₁,h₂⟩ (hb'|hb')
    · exact (Nat.ne_of_gt h₁) (Nat.div_eq_of_lt (by omega : x < b+3))
    · have h := (Nat.div_lt_iff_lt_mul (by omega : 0<b+3)).mp h₂
      omega

theorem border_band {s b x : ℕ} (hx : x ≤ bound s b) (h : border s b x) : band b x := by
  unfold band
  rcases h with h|h
  · rwa [Nat.mod_eq_of_lt (by omega)]
  · have e : x = s*(b+3)+(x-s*(b+3)) := by omega
    have hd : x-s*(b+3) ≤ b := by unfold bound at hx; omega
    conv_lhs => rw [e]
    rwa [(digits b s _ (by omega)).2]

theorem paint_pin_band {s b : ℕ} (A B : ℕ → ℕ → Bool) {x y : ℕ}
    (h : site s b x y) (hP : pinned s b x y) (hx : band b x) :
    paint s b A B x y = base x y := by
  by_cases hy : band b y
  · simp [paint,road,hx,hy]
  · have hBx : border s b x := by
      rcases hP with hb|hb|hb
      · exact hb
      · exact False.elim (hy (border_band h.2.1 hb))
      · exact False.elim (hy hb.2)
    have hOpp : ¬ (0 < x/(b+3) ∧ x/(b+3) < s) :=
      fun he => ((band_border h.1 hx).mpr he) hBx
    simp only [paint,hx,ite_true]
    exact road_off _ _ _ _ (by simp only [useFlag,ite_eq_right hOpp])

theorem paint_valid (s b : ℕ) (A B : ℕ → ℕ → Bool) : Valid s b (paint s b A B) := by
  intro x y h
  refine ⟨?_,fun h' => paint_step A B h h',?_⟩
  · intro h'
    rw [paint_swap s b A B x y,paint_swap s b A B (x+1) y]
    exact paint_step B A ⟨h.2.1,h.1,h.2.2.elim Or.inr Or.inl⟩ ⟨h'.2.1,h'.1,h'.2.2.elim Or.inr Or.inl⟩
  · intro hP
    rcases h.2.2 with hx|hy
    · exact paint_pin_band A B h hP hx
    · rw [paint_swap s b A B x y,base_swap x y]
      exact paint_pin_band B A ⟨h.2.1,h.1,Or.inl hy⟩ (by unfold pinned at *; tauto) hy

theorem normalize_rows {s b : ℕ} {f : Color} (hf : Valid s b f) :
    ∃ A : ℕ → ℕ → Bool, ∀ x y, site s b x y → band b x →
      f x y = road b x (useFlag s A (x/(b+3))) y := by
  classical
  have hex (a q : ℕ) : ∃ k : Bool, a ≤ s → q < s → ∀ r ≤ b, let x := a*(b+3)+r
      let y := q*(b+3)+b
      f x (y+1) = shade (base x y) 1 k ∧ f x (y+2) = shade (base x y) 2 k := by
    by_cases h : a ≤ s ∧ q < s
    · obtain ⟨k,hk⟩ := profile_strip hf h.1 h.2
      exact ⟨k,fun _ _ => hk⟩
    · exact ⟨false,fun ha hq => False.elim (h ⟨ha,hq⟩)⟩
  choose k hk using hex
  let A (a q : ℕ) := k (a+1) q
  refine ⟨A,fun x y h hx => ?_⟩
  by_cases hy : band b y
  · simpa [road,hy] using (hf x y h).2.2 (show pinned s b x y from Or.inr (Or.inr ⟨hx,hy⟩))
  · by_cases hI : 0 < x/(b+3) ∧ x/(b+3) < s
    · let a := x/(b+3)
      let q := y/(b+3)
      let t := y%(b+3)
      have hxE := coord_expand b x
      have hyE : q*(b+3)+t = y := coord_expand b y
      have ht : t < b+3 := Nat.mod_lt _ (by omega)
      have htB : b < t := Nat.lt_of_not_ge hy
      have hq : q < s := not_band_div h.2.1 hy
      have hh := hk a q (div_bound h.1) hq (x%(b+3)) hx
      dsimp only at hh
      change a*(b+3)+x%(b+3)=x at hxE
      rw [hxE] at hh
      have e : (a-1)+1 = a := by have := hI.1; omega
      simp only [road,hy,ite_false,useFlag,hI,ite_true,A]
      change f x y = shade (base x (q*(b+3)+b)) ((t-b : ℕ) : Fin 3) (k ((a-1)+1) q)
      rw [e]
      have hs : t = b+1 ∨ t = b+2 := by omega
      rcases hs with hs|hs
      · have ey : q*(b+3)+b+1 = y := by omega
        rw [show t-b=1 by omega,← ey]
        exact hh.1
      · have ey : q*(b+3)+b+2 = y := by omega
        rw [show t-b=2 by omega,← ey]
        exact hh.2
    · have hb : border s b x := by
        by_contra hh
        exact hI ((band_border h.1 hx).mp hh)
      have eq := road_off b x (useFlag s A (x/(b+3))) y (by simp only [useFlag,ite_eq_right hI])
      rw [eq]
      exact (hf x y h).2.2 (Or.inl hb)

theorem normalize {s b : ℕ} {f : Color} (hf : Valid s b f) :
    ∃ A B : ℕ → ℕ → Bool, ∀ x y, site s b x y → f x y = paint s b A B x y := by
  obtain ⟨A,hA⟩ := normalize_rows hf
  obtain ⟨B,hB⟩ := normalize_rows (valid_transpose hf)
  refine ⟨A,B,?_⟩
  intro x y h
  by_cases hx : band b x
  · simpa [paint,hx] using hA x y h hx
  · have hy := h.2.2.resolve_left hx
    simpa [paint,hx,hy] using hB y x ⟨h.2.1,h.1,Or.inl hy⟩ hy

def score (a c : Fin 3) : ℤ := if (a.val+1)%3 = c.val then 1 else -1
def charge (b : Bool) : ℤ := if b then 1 else 0

theorem shade0 : ∀ (c : Fin 3) (a : Bool), shade c 0 a = c := by decide

theorem score_shade : ∀ (a t : Fin 3) (k : Bool),
    score (shade a t k) (shade a (t+1) k) = 1-2*charge k := by decide

theorem cap_road (b x : ℕ) (k : ℕ → Bool) (q t : ℕ) (ht : t ≤ 3) :
    road b x k (q*(b+3)+b+t) = shade (base x (q*(b+3)+b)) (t : Fin 3) (k q) := by
  interval_cases t
  · rw [Nat.add_zero,road_at _ _ _ q b (by omega),ite_eq_left le_rfl]
    exact (shade0 _ _).symm
  · rw [show q*(b+3)+b+1=q*(b+3)+(b+1) by omega,road_at _ _ _ q (b+1) (by omega),
      ite_eq_right (by omega : ¬ b+1 ≤ b),show b+1-b=1 by omega]
  · rw [show q*(b+3)+b+2=q*(b+3)+(b+2) by omega,road_at _ _ _ q (b+2) (by omega),
      ite_eq_right (by omega : ¬ b+2 ≤ b),show b+2-b=2 by omega]
  · rw [show q*(b+3)+b+3=(q+1)*(b+3)+0 by ring,road_at _ _ _ (q+1) 0 (by omega),
      ite_eq_left (Nat.zero_le b),show (q+1)*(b+3)+0=q*(b+3)+b+3 by ring,base_span]
    exact (shade0 _ _).symm

theorem road_score (b x : ℕ) (k : ℕ → Bool) (q t : ℕ) (ht : t < 3) :
    score (road b x k (q*(b+3)+b+t)) (road b x k (q*(b+3)+b+t+1)) = 1-2*charge (k q) := by
  rw [show q*(b+3)+b+t+1=q*(b+3)+b+(t+1) by omega,
    cap_road _ _ _ _ _ (by omega),cap_road _ _ _ _ _ (by omega)]
  push_cast
  exact score_shade _ _ _

theorem xband (b a : ℕ) : band b (a*(b+3)) := by
  have h := (digits b a 0 (by omega)).2
  simp [band, show a*(b+3)%(b+3)=0 by simpa using h]

theorem dy_cap (s b : ℕ) (A B : ℕ → ℕ → Bool) (a q t : ℕ) (ht : t<3) (hx : band b a) :
    score (paint s b A B a (q*(b+3)+b+t)) (paint s b A B a (q*(b+3)+b+t+1)) =
      1-2*charge (useFlag s A (a/(b+3)) q) := by
  simp only [paint,hx,ite_true]
  exact road_score _ _ _ _ _ ht

theorem dx_cap (s b : ℕ) (A B : ℕ → ℕ → Bool) (a q t : ℕ) (ht : t<3) (hx : band b a) :
    score (paint s b A B (q*(b+3)+b+t) a) (paint s b A B (q*(b+3)+b+t+1) a) =
      1-2*charge (useFlag s B (a/(b+3)) q) := by
  rw [paint_swap s b A B _ a,paint_swap s b A B _ a]
  exact dy_cap s b B A a q t ht hx

def winding (b : ℕ) (f : Color) (i j : ℕ) : ℤ :=
  let x := i*(b+3)+b
  let y := j*(b+3)+b
  (∑ t ∈ Finset.range 3,
    (score (f (x+t) y) (f (x+t+1) y) + score (f (x+3) (y+t)) (f (x+3) (y+t+1)) -
     score (f (x+t) (y+3)) (f (x+t+1) (y+3)) - score (f x (y+t)) (f x (y+t+1)))) / 6

def corner (s : ℕ) (A B : ℕ → ℕ → Bool) (i j : ℕ) : ℤ :=
  charge (useFlag s B (j+1) i) + charge (useFlag s A i j) -
    charge (useFlag s B j i) - charge (useFlag s A (i+1) j)

theorem direct_winding (s b : ℕ) (A B : ℕ → ℕ → Bool) (i j : ℕ) :
    winding b (paint s b A B) i j = corner s A B i j := by
  unfold winding
  dsimp only
  have he (t : ℕ) (ht : t ∈ Finset.range 3) :
      score (paint s b A B (i*(b+3)+b+t) (j*(b+3)+b))
        (paint s b A B (i*(b+3)+b+t+1) (j*(b+3)+b)) +
      score (paint s b A B (i*(b+3)+b+3) (j*(b+3)+b+t))
        (paint s b A B (i*(b+3)+b+3) (j*(b+3)+b+t+1)) -
      score (paint s b A B (i*(b+3)+b+t) (j*(b+3)+b+3))
        (paint s b A B (i*(b+3)+b+t+1) (j*(b+3)+b+3)) -
      score (paint s b A B (i*(b+3)+b) (j*(b+3)+b+t))
        (paint s b A B (i*(b+3)+b) (j*(b+3)+b+t+1)) = 2*corner s A B i j := by
    have hl := Finset.mem_range.mp ht
    rw [dx_cap _ _ _ _ _ _ _ hl (cap_band0 b j),dy_cap _ _ _ _ _ _ _ hl (cap_band3 b i),
      dx_cap _ _ _ _ _ _ _ hl (cap_band3 b j),dy_cap _ _ _ _ _ _ _ hl (cap_band0 b i)]
    have eq (a : ℕ) : (a*(b+3)+b+3)/(b+3) = a+1 := by
      rw [show a*(b+3)+b+3=(a+1)*(b+3)+0 by ring,(digits b (a+1) 0 (by omega)).1]
    rw [eq i,eq j,(digits b i b (by omega)).1,(digits b j b (by omega)).1]
    unfold corner
    ring
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  omega

theorem winding_congr {s b : ℕ} {f g : Color} (i j : ℕ) (hi : i<s) (hj : j<s)
    (he : ∀ x y, site s b x y → f x y = g x y) : winding b f i j = winding b g i j := by
  unfold winding
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hl := Finset.mem_range.mp ht
  have aX (t : ℕ) (ht : t ≤ 3) := cap_range (b := b) hi ht
  have aY (t : ℕ) (ht : t ≤ 3) := cap_range (b := b) hj ht
  have h₁ (t' : ℕ) (ht' : t' ≤ 3) :
      f (i*(b+3)+b+t') (j*(b+3)+b) = g (i*(b+3)+b+t') (j*(b+3)+b) :=
    he _ _ ⟨aX t' ht',by simpa using aY 0 (by decide),Or.inr (cap_band0 b j)⟩
  have h₂ (t' : ℕ) (ht' : t' ≤ 3) :
      f (i*(b+3)+b+3) (j*(b+3)+b+t') = g (i*(b+3)+b+3) (j*(b+3)+b+t') :=
    he _ _ ⟨aX 3 (by decide),aY t' ht',Or.inl (cap_band3 b i)⟩
  have h₃ (t' : ℕ) (ht' : t' ≤ 3) :
      f (i*(b+3)+b+t') (j*(b+3)+b+3) = g (i*(b+3)+b+t') (j*(b+3)+b+3) :=
    he _ _ ⟨aX t' ht',aY 3 (by decide),Or.inr (cap_band3 b j)⟩
  have h₄ (t' : ℕ) (ht' : t' ≤ 3) :
      f (i*(b+3)+b) (j*(b+3)+b+t') = g (i*(b+3)+b) (j*(b+3)+b+t') :=
    he _ _ ⟨by simpa using aX 0 (by decide),aY t' ht',Or.inl (cap_band0 b i)⟩
  rw [show i*(b+3)+b+t+1=i*(b+3)+b+(t+1) by omega,
    show j*(b+3)+b+t+1=j*(b+3)+b+(t+1) by omega]
  rw [h₁ t (by omega),h₁ (t+1) (by omega),h₂ t (by omega),h₂ (t+1) (by omega),
      h₃ t (by omega),h₃ (t+1) (by omega),h₄ t (by omega),h₄ (t+1) (by omega)]

abbrev Hole (s : ℕ) := Fin s × Fin s
abbrev Edge (s : ℕ) := Hole s × Hole s
def grid (s : ℕ) : Finset (Edge s) := Finset.univ.filter fun e =>
  (e.1.1.val+1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨ (e.1.2.val+1 = e.2.2.val ∧ e.1.1 = e.2.1)

def edgeX (s i j : ℕ) (hi : i+1<s) (hj : j<s) : Edge s :=
  ((⟨i,by omega⟩,⟨j,hj⟩),(⟨i+1,hi⟩,⟨j,hj⟩))
def edgeY (s i j : ℕ) (hi : i<s) (hj : j+1<s) : Edge s :=
  ((⟨i,hi⟩,⟨j,by omega⟩),(⟨i,hi⟩,⟨j+1,hj⟩))

theorem edgeX_mem {i j : ℕ} (hi : i+1<s) (hj : j<s) : edgeX s i j hi hj ∈ grid s := by
  simp [grid,edgeX]

theorem edgeY_mem {i j : ℕ} (hi : i<s) (hj : j+1<s) : edgeY s i j hi hj ∈ grid s := by
  simp [grid,edgeY]

theorem grid_cases {e : Edge s} (he : e∈grid s) :
    (∃ (i j : ℕ) (hi : i+1<s) (hj : j<s), e = edgeX s i j hi hj) ∨
      ∃ (i j : ℕ) (hi : i<s) (hj : j+1<s), e = edgeY s i j hi hj := by
  have he' := (Finset.mem_filter.mp he).2
  obtain ⟨⟨i,j⟩,⟨u,v⟩⟩ := e
  rcases he' with ⟨h,he⟩|⟨h,he⟩
  · refine Or.inl ⟨i.val,j.val,by rw [h]; exact u.isLt,j.isLt,?_⟩
    exact Prod.ext rfl (Prod.ext (Fin.ext h.symm) he.symm)
  · refine Or.inr ⟨i.val,j.val,i.isLt,by rw [h]; exact v.isLt,?_⟩
    exact Prod.ext rfl (Prod.ext he.symm (Fin.ext h.symm))

def rect (b : ℕ) (e : Edge s) (x y : ℕ) : Prop :=
  if e.1.1 ≠ e.2.1 then
    e.2.1.val*(b+3) ≤ x ∧ x ≤ e.2.1.val*(b+3)+b ∧
    e.1.2.val*(b+3)+b < y ∧ y < e.1.2.val*(b+3)+b+3
  else e.1.2.val*(b+3)+(b+3) ≤ y ∧ y ≤ e.1.2.val*(b+3)+(b+3)+b ∧
    e.1.1.val*(b+3)+b < x ∧ x < e.1.1.val*(b+3)+b+3

theorem rect_x {s i j b x y : ℕ} (hi : i+1<s) (hj : j<s) :
    rect b (edgeX s i j hi hj) x y ↔
      (i+1)*(b+3) ≤ x ∧ x ≤ (i+1)*(b+3)+b ∧ j*(b+3)+b<y ∧ y<j*(b+3)+b+3 := by
  have h : (edgeX s i j hi hj).1.1 ≠ (edgeX s i j hi hj).2.1 := by
    intro h
    have h' : i=i+1 := congrArg Fin.val h
    omega
  rw [rect,ite_eq_left h]
  rfl

theorem rect_y {s i j b x y : ℕ} (hi : i<s) (hj : j+1<s) :
    rect b (edgeY s i j hi hj) x y ↔
      (j+1)*(b+3) ≤ y ∧ y ≤ (j+1)*(b+3)+b ∧ i*(b+3)+b < x ∧ x < i*(b+3)+b+3 := by
  have he : ¬ (edgeY s i j hi hj).1.1 ≠ (edgeY s i j hi hj).2.1 := by
    intro he
    exact he rfl
  rw [rect,ite_eq_right he]
  simp only [edgeY]
  rw [Nat.succ_mul]

theorem rect_coord {s i j b x y : ℕ} (hi : i+1<s) (hj : j<s)
    (hr : rect b (edgeX s i j hi hj) x y) :
    site s b x y ∧ band b x ∧ ¬ band b y ∧
      x/(b+3)=i+1 ∧ y/(b+3)=j ∧ (y%(b+3)-b=1 ∨ y%(b+3)-b=2) := by
  obtain ⟨hx,hx',hy,hy'⟩ := (rect_x hi hj).mp hr
  let rx := x-(i+1)*(b+3)
  let ry := y-j*(b+3)
  have xa : (i+1)*(b+3)+rx=x := by omega
  have ya : j*(b+3)+ry=y := by omega
  have hRx : rx ≤ b := by omega
  have hRy : ry=b+1 ∨ ry=b+2 := by omega
  have hXd := digits b (i+1) rx (by omega)
  have hYd := digits b j ry (by omega)
  rw [xa] at hXd
  rw [ya] at hYd
  have hsX : x ≤ bound s b := xa ▸ coord_le hi.le hRx
  have hsY : y ≤ bound s b := by
    have ht : j*(b+3)+b+(ry-b) = y := by omega
    exact ht ▸ cap_range hj (by omega : ry-b ≤ 3)
  refine ⟨⟨hsX,hsY,Or.inl (by rwa [band,hXd.2])⟩,by rwa [band,hXd.2],?_,hXd.1,hYd.1,?_⟩
  · rw [band,hYd.2]
    omega
  · rw [hYd.2]
    omega

def readFlag (A B : ℕ → ℕ → Bool) (e : Edge s) : Bool :=
  if e.1.1 ≠ e.2.1 then A e.1.1.val e.1.2.val else B e.1.2.val e.1.1.val

theorem read_x (A B : ℕ → ℕ → Bool) (hi : i+1<s) (hj : j<s) :
    readFlag A B (edgeX s i j hi hj) = A i j := by
  have h : (edgeX s i j hi hj).1.1 ≠ (edgeX s i j hi hj).2.1 := by
    intro h
    have h' : i=i+1 := congrArg Fin.val h
    omega
  rw [readFlag,ite_eq_left h]
  rfl

theorem read_y (A B : ℕ → ℕ → Bool) (hi : i<s) (hj : j+1<s) :
    readFlag A B (edgeY s i j hi hj) = B j i := by simp [readFlag,edgeY]

theorem shade_eq_flag : ∀ (a k : Fin 3) (u v : Bool), k ≠ 0 →
    (shade a k u = shade a k v ↔ u=v) := by decide

theorem rect_read {s b x y : ℕ} (A B A' B' : ℕ → ℕ → Bool)
    {e : Edge s} (he : e∈grid s) (hr : rect b e x y) :
    site s b x y ∧
      (paint s b A B x y = paint s b A' B' x y ↔ readFlag A B e = readFlag A' B' e) := by
  have xcase (A B A' B' : ℕ → ℕ → Bool) {i j x y : ℕ}
      (hi : i+1<s) (hj : j<s) (hr : rect b (edgeX s i j hi hj) x y) :
      site s b x y ∧ (paint s b A B x y = paint s b A' B' x y ↔ A i j = A' i j) := by
    obtain ⟨hs,hbx,hby,hx,hy,ht⟩ := rect_coord hi hj hr
    refine ⟨hs,?_⟩
    simp only [paint,hbx,road,hby,ite_true,ite_false,hx,hy,useFlag,
      show 0 < i+1 ∧ i+1<s from ⟨by omega,hi⟩,Nat.add_sub_cancel]
    rcases ht with h|h
    · rw [h]
      exact shade_eq_flag _ _ _ _ (by decide)
    · rw [h]
      exact shade_eq_flag _ _ _ _ (by decide)
  rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩
  · simpa only [read_x] using xcase A B A' B' hi hj hr
  · have hr' : rect b (edgeX s j i hj hi) y x := (rect_x hj hi).mpr ((rect_y hi hj).mp hr)
    obtain ⟨hs,he⟩ := xcase B A B' A' hj hi hr'
    refine ⟨⟨hs.2.1,hs.1,hs.2.2.elim Or.inr Or.inl⟩,?_⟩
    simpa only [read_y,paint_swap s b A B x y,paint_swap s b A' B' x y] using he

theorem site_classify {s b x y : ℕ} (hs : site s b x y) :
    pinned s b x y ∨ ∃ e∈grid s, rect b e x y := by
  classical
  by_cases hP : pinned s b x y
  · exact Or.inl hP
  right
  have mk {x y : ℕ} (hs : site s b x y) (hx : band b x) (hn : ¬ pinned s b x y) :
      ∃ (i j : ℕ) (hi : i+1<s) (hj : j<s), rect b (edgeX s i j hi hj) x y := by
    have hBo : ¬ border s b x := fun h => hn (Or.inl h)
    have hy : ¬ band b y := fun h => hn (Or.inr (Or.inr ⟨hx,h⟩))
    let a := x/(b+3)
    let q := y/(b+3)
    have ha : 0<a ∧ a<s := (band_border hs.1 hx).mp hBo
    have he : a-1+1=a := by omega
    have hq : q<s := not_band_div hs.2.1 hy
    have m : b < y%(b+3) := Nat.lt_of_not_ge hy
    have m' : y%(b+3) < b+3 := Nat.mod_lt _ (by omega)
    have xE : a*(b+3)+x%(b+3)=x := coord_expand b x
    have yE : q*(b+3)+y%(b+3)=y := coord_expand b y
    have hX : x%(b+3)≤b := hx
    refine ⟨a-1,q,he ▸ ha.2,hq,?_⟩
    apply (rect_x _ _).mpr
    rw [he]
    omega
  rcases hs.2.2 with hx|hy
  · obtain ⟨i,j,hi,hj,h⟩ := mk hs hx hP
    exact ⟨edgeX s i j hi hj,edgeX_mem hi hj,h⟩
  · obtain ⟨i,j,hi,hj,h⟩ := mk ⟨hs.2.1,hs.1,Or.inl hy⟩ hy (by unfold pinned at *; tauto)
    exact ⟨edgeY s j i hj hi,edgeY_mem hj hi,(rect_y hj hi).mpr ((rect_x hi hj).mp h)⟩

theorem rect_point {s b : ℕ} {e : Edge s} (he : e∈grid s) :
    ∃ x y, site s b x y ∧ rect b e x y := by
  rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩
  · have h : rect b (edgeX s i j hi hj) ((i+1)*(b+3)) (j*(b+3)+b+1) := (rect_x hi hj).mpr (by omega)
    exact ⟨_,_,(rect_coord hi hj h).1,h⟩
  · have h : rect b (edgeY s i j hi hj) (i*(b+3)+b+1) ((j+1)*(b+3)) := (rect_y hi hj).mpr (by omega)
    exact ⟨_,_,(rect_read (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) he h).1,h⟩

theorem rect_unique {s b x y : ℕ} {e e' : Edge s} (he : e∈grid s) (he' : e'∈grid s)
    (r : rect b e x y) (r' : rect b e' x y) : e=e' := by
  rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩ <;>
    rcases grid_cases he' with ⟨u,v,hu,hv,rfl⟩|⟨u,v,hu,hv,rfl⟩
  · obtain ⟨_,_,_,hX,hY,_⟩ := rect_coord hi hj r
    obtain ⟨_,_,_,hX',hY',_⟩ := rect_coord hu hv r'
    have e₁ : i=u := by omega
    have e₂ : j=v := by omega
    exact Prod.ext (Prod.ext (Fin.ext e₁) (Fin.ext e₂))
      (Prod.ext (Fin.ext (congrArg (·+1) e₁)) (Fin.ext e₂))
  · have r'' : rect b (edgeX s v u hv hu) y x := (rect_x hv hu).mpr ((rect_y hu hv).mp r')
    exact False.elim ((rect_coord hv hu r'').2.2.1 (rect_coord hi hj r).2.1)
  · have r'' : rect b (edgeX s j i hj hi) y x := (rect_x hj hi).mpr ((rect_y hi hj).mp r)
    exact False.elim ((rect_coord hj hi r'').2.2.1 (rect_coord hu hv r').2.1)
  · have r₁ : rect b (edgeX s j i hj hi) y x := (rect_x hj hi).mpr ((rect_y hi hj).mp r)
    have r₂ : rect b (edgeX s v u hv hu) y x := (rect_x hv hu).mpr ((rect_y hu hv).mp r')
    obtain ⟨_,_,_,hY,hX,_⟩ := rect_coord hj hi r₁
    obtain ⟨_,_,_,hY',hX',_⟩ := rect_coord hv hu r₂
    have e₁ : i=u := by omega
    have e₂ : j=v := by omega
    exact Prod.ext (Prod.ext (Fin.ext e₁) (Fin.ext e₂))
      (Prod.ext (Fin.ext e₁) (Fin.ext (congrArg (·+1) e₂)))

def swapEdge (e : Edge s) : Edge s := (e.1.swap,e.2.swap)
theorem swap_edge_inv : Function.Involutive (swapEdge (s := s)) := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

theorem swap_grid {e : Edge s} : swapEdge e ∈ grid s ↔ e∈grid s := by
  simp [grid,swapEdge,or_comm]

abbrev xAxis (e : Edge s) : Prop := e.1.1 ≠ e.2.1

theorem flip_axis {e : Edge s} (he : e∈grid s) : xAxis (swapEdge e) ↔ ¬ xAxis e := by
  rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩
  · have hn : (edgeX s i j hi hj).1.1 ≠ (edgeX s i j hi hj).2.1 := by
      intro h; have h' : i=i+1 := congrArg Fin.val h; omega
    exact ⟨fun h => False.elim (h rfl),fun h => False.elim (h hn)⟩
  · have hn : xAxis (swapEdge (edgeY s i j hi hj)) := by
      intro h; have h' : j=j+1 := congrArg Fin.val h; omega
    exact ⟨fun _ h => h rfl,fun _ => hn⟩

theorem cast_flags (s : ℕ) (q : Edge s → Bool) :
    ∃ A B : ℕ → ℕ → Bool, ∀ e∈grid s, readFlag A B e = q e := by
  let A (i j : ℕ) := if h : i+1<s ∧ j<s then q (edgeX s i j h.1 h.2) else false
  let B (j i : ℕ) := if h : i<s ∧ j+1<s then q (edgeY s i j h.1 h.2) else false
  refine ⟨A,B,fun e he => ?_⟩
  rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩
  · rw [read_x]
    have h : i+1<s ∧ j<s := ⟨hi,hj⟩
    simp only [A,dite_eq_left h]
  · rw [read_y]
    have h : i<s ∧ j+1<s := ⟨hi,hj⟩
    simp only [B,dite_eq_left h]

open Finset

noncomputable def xPort (s : ℕ) (q : ℕ → ℕ → Bool) (p : Hole s) (enter : Bool) : ℤ :=
  ∑ e ∈ grid s, if xAxis e ∧ (if enter then e.2 else e.1) = p then charge (q e.1.1.val e.1.2.val) else 0

theorem xAxis_x (hi : i+1<s) (hj : j<s) : xAxis (edgeX s i j hi hj) := by
  intro h
  have h' : i=i+1 := congrArg Fin.val h
  omega

theorem xAxis_y (hi : i<s) (hj : j+1<s) : ¬ xAxis (edgeY s i j hi hj) := fun h => h rfl

theorem xPort_out (s : ℕ) (q : ℕ → ℕ → Bool) (p : Hole s) :
    xPort s q p false = charge (useFlag s q (p.1.val+1) p.2.val) := by
  classical
  obtain ⟨i,j⟩ := p
  have indices (e : Edge s) (he : e ∈ grid s) (hx : xAxis e) (h : e.1=(i,j)) :
      i.val+1<s ∧ ∀ hi : i.val+1<s, e = edgeX s i.val j.val hi j.isLt := by
    rcases grid_cases he with ⟨a,b,ha,hb,rfl⟩|⟨a,b,ha,hb,rfl⟩
    · have h₁ : a=i.val := congrArg (fun x : Hole s => x.1.val) h
      have h₂ : b=j.val := congrArg (fun x : Hole s => x.2.val) h
      subst a b
      exact ⟨ha,fun _ => rfl⟩
    · exact False.elim (xAxis_y ha hb hx)
  by_cases hi : i.val+1<s
  · let e := edgeX s i.val j.val hi j.isLt
    unfold xPort
    rw [Finset.sum_eq_single_of_mem e (edgeX_mem hi j.isLt)]
    · have hp : e.1 = (i,j) := by cases i; cases j; rfl
      have hh : xAxis e ∧ (if false then e.2 else e.1) = (i,j) := ⟨xAxis_x hi j.isLt,hp⟩
      have hA : 0 < i.val+1 ∧ i.val+1 < s := ⟨by omega,hi⟩
      rw [ite_eq_left hh]
      simp only [useFlag,ite_eq_left hA,Nat.add_sub_cancel]
      rfl
    · intro u hu hun
      apply ite_eq_right
      intro h
      exact hun ((indices u hu h.1 h.2).2 hi)
  · have hB : ¬ (0 < i.val+1 ∧ i.val+1 < s) := fun h=> hi h.2
    simp only [xPort,useFlag,ite_eq_right hB,charge, Bool.false_eq_true,ite_false]
    change (∑ u ∈ grid s, _) = 0
    refine Finset.sum_eq_zero fun u hu => ?_
    apply ite_eq_right
    intro h
    exact hi (indices u hu h.1 h.2).1

theorem xPort_in (s : ℕ) (q : ℕ → ℕ → Bool) (p : Hole s) :
    xPort s q p true = charge (useFlag s q p.1.val p.2.val) := by
  classical
  obtain ⟨i,j⟩ := p
  have indices (e : Edge s) (he : e ∈ grid s) (hx : xAxis e) (h : e.2=(i,j)) :
      0 < i.val ∧ ∀ hi : i.val-1+1<s, e = edgeX s (i.val-1) j.val hi j.isLt := by
    rcases grid_cases he with ⟨a,b,ha,hb,rfl⟩|⟨a,b,ha,hb,rfl⟩
    · have h₁ : a+1=i.val := congrArg (fun x : Hole s => x.1.val) h
      have h₂ : b=j.val := congrArg (fun x : Hole s => x.2.val) h
      have h' : a = i.val-1 := by omega
      subst a b
      exact ⟨by omega,fun _ => rfl⟩
    · exact False.elim (xAxis_y ha hb hx)
  by_cases hi : 0 < i.val
  · have hk : i.val-1+1=i.val := by omega
    have ht : i.val-1+1<s := hk ▸ i.isLt
    have hu : 0 < i.val ∧ i.val<s := ⟨hi,i.isLt⟩
    let e := edgeX s (i.val-1) j.val ht j.isLt
    unfold xPort
    rw [Finset.sum_eq_single_of_mem e (edgeX_mem ht j.isLt)]
    · have hp : e.2 = (i,j) := Prod.ext (Fin.ext hk) rfl
      have hh : xAxis e ∧ (if true then e.2 else e.1) = (i,j) := ⟨xAxis_x ht j.isLt,hp⟩
      rw [ite_eq_left hh]
      simp only [useFlag,ite_eq_left hu]
      rfl
    · intro u hu hn
      apply ite_eq_right
      intro h
      exact hn ((indices u hu h.1 h.2).2 ht)
  · have hb : ¬ (0 < i.val ∧ i.val < s) := fun h => hi h.1
    simp only [xPort,useFlag,ite_eq_right hb,charge,Bool.false_eq_true,ite_false,ite_true]
    change (∑ u ∈ grid s, _) = 0
    refine Finset.sum_eq_zero fun u hu => ?_
    apply ite_eq_right
    intro h
    exact hi (indices u hu h.1 h.2).1

open SimpleGraph

section Abstract

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Arc (V : Type) := V × V

def incident (u : V) (S : Finset (Arc V)) : Finset (Arc V) :=
  S.filter (fun e => e.1 = u ∨ e.2 = u)

def Forest (T : Finset (Arc V)) : Prop :=
  ∀ U ⊆ T, U.Nonempty → ∃ a : V, (incident a U).card = 1

def oriented (S : Finset (Arc V)) : Prop :=
  (∀ e∈S, e.1 ≠ e.2) ∧ ∀ u v : V, (u,v) ∈ S → (v,u) ∉ S

def coef (e : Arc V) (v : V) : ℤ :=
  (if e.2 = v then 1 else 0) - (if e.1 = v then 1 else 0)

def flux (S : Finset (Arc V)) (f : Arc V → ℤ) (v : V) : ℤ :=
  ∑ e ∈ S, coef e v * f e

theorem anchored {S A : Finset (Arc V)} (hF : Forest A) (hs : oriented S)
    (z : Arc V → ℤ) (hA : ∀ e∈S, z e ≠ 0 → e∈A)
    (hZero : ∀ u, flux S z u = 0) : ∀ e∈S, z e = 0 := by
  classical
  by_contra! h
  obtain ⟨e,he,hne⟩ := h
  let U := S.filter (fun e => z e ≠ 0)
  have hu : U ⊆ A := fun e he => hA e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  obtain ⟨a,ha⟩ := hF U hu ⟨e,Finset.mem_filter.mpr ⟨he,hne⟩⟩
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp ha
  have hsum : flux S z a = ∑ e ∈ incident a U, coef e a * z e := by
    symm
    refine Finset.sum_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
    intro b hb hb'
    by_cases h : z b = 0
    · simp [h]
    · have hneq : ¬(b.1 = a ∨ b.2 = a) := fun h' => hb'
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,h⟩,h'⟩)
      push_neg at hneq
      simp [coef,hneq.1,hneq.2]
  rw [hZero a,hg,Finset.sum_singleton] at hsum
  have hgm : g∈incident a U := hg.symm ▸ Finset.mem_singleton_self g
  obtain ⟨hGU,hGA⟩ := Finset.mem_filter.mp hgm
  obtain ⟨hGS,hGZ⟩ := Finset.mem_filter.mp hGU
  have hgN := hs.1 g hGS
  rcases hGA with h|h
  · have hh : g.2 ≠ a := fun e => hgN (h.trans e.symm)
    simp [coef,h,hh,hGZ] at hsum
  · have hh : g.1 ≠ a := fun e => hgN (e.trans h.symm)
    simp [coef,h,hh,hGZ] at hsum
    exact hGZ hsum.symm

theorem forest_count {A : Finset V} {S : Finset (Arc V)} (hA : A.Nonempty)
    (hE : ∀ e∈S, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2) (hF : Forest S) :
    S.card+1 ≤ A.card := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u,hu⟩ := hF S (fun _ h => h) hS
      obtain ⟨e,he⟩ := Finset.card_eq_one.mp hu
      let S' := S.erase e
      let A' := A.erase u
      have he' : e ∈ incident u S := he.symm ▸ Finset.mem_singleton_self _
      have heS : e ∈ S := (Finset.mem_filter.mp he').1
      have hP := hE e heS
      have huA' : A'.Nonempty := by
        rcases (Finset.mem_filter.mp he').2 with h | h
        · exact ⟨e.2,Finset.mem_erase.mpr ⟨fun h' => hP.2.2 (h.trans h'.symm),hP.2.1⟩⟩
        · exact ⟨e.1,Finset.mem_erase.mpr ⟨fun h' => hP.2.2 (h'.trans h.symm),hP.1⟩⟩
      have huA : u∈A := (Finset.mem_filter.mp he').2.elim (fun h => h ▸ hP.1) (fun h => h ▸ hP.2.1)
      have ih' := ih S' (Finset.erase_ssubset heS) huA' ?_ ?_
      · have h₁ := Finset.card_erase_add_one heS
        have h₂ := Finset.card_erase_add_one huA
        change S'.card+1 = S.card at h₁
        change A'.card+1 = A.card at h₂
        omega
      · intro g hg
        obtain ⟨hge,hgS⟩ := Finset.mem_erase.mp hg
        have hsite := hE g hgS
        have he' : ¬(g.1 = u ∨ g.2 = u) := by
          intro hgU
          have hg' : g ∈ incident u S := Finset.mem_filter.mpr ⟨hgS,hgU⟩
          rw [he,Finset.mem_singleton] at hg'
          contradiction
        push_neg at he'
        exact ⟨Finset.mem_erase.mpr ⟨he'.1,hsite.1⟩,Finset.mem_erase.mpr ⟨he'.2,hsite.2.1⟩,hsite.2.2⟩
      · exact fun U hU => hF U (hU.trans (Finset.erase_subset _ _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,zero_add]
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr hA)

def graphOf (S : Finset (Arc V)) (hS : oriented S) : SimpleGraph V where
  Adj u v := (u,v)∈S ∨ (v,u)∈S
  symm := ⟨by intro u v h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro u h; exact hS.1 (u,u) (h.elim id id) rfl⟩

theorem graph_adj {S : Finset (Arc V)} {hS : oriented S} {u v : V} :
    (graphOf S hS).Adj u v ↔ (u,v)∈S ∨ (v,u)∈S := Iff.rfl

theorem graph_degree (S : Finset (Arc V)) (hS : oriented S) [DecidableRel (graphOf S hS).Adj] (u : V) :
    (graphOf S hS).degree u = (incident u S).card := by
  classical
  symm
  change (incident u S).card = ((graphOf S hS).neighborFinset u).card
  refine Finset.card_bij (fun e _ => if e.1=u then e.2 else e.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ he
    obtain ⟨h,eq|eq⟩ := Finset.mem_filter.mp he
    · change a=u at eq
      subst a
      simp [graph_adj,h]
    · change b=u at eq
      subst b
      have hn := hS.1 (a,u) h
      simp [graph_adj,h,hn]
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    obtain ⟨hab,h|h⟩ := Finset.mem_filter.mp ha <;>
      obtain ⟨hcd,k|k⟩ := Finset.mem_filter.mp hc
    · change a=u at h
      change c=u at k
      subst a c
      simpa using he
    · change a=u at h
      change d=u at k
      subst a d
      have hn := hS.1 (c,u) hcd
      simp [hn] at he
      subst c
      exact False.elim (hS.2 _ _ hab hcd)
    · change b=u at h
      change c=u at k
      subst b c
      have hn := hS.1 (a,u) hab
      simp [hn] at he
      subst a
      exact False.elim (hS.2 _ _ hcd hab)
    · change b=u at h
      change d=u at k
      subst b d
      have hna := hS.1 (a,u) hab
      have hnc := hS.1 (c,u) hcd
      simpa [hna,hnc] using he
  · intro v hv
    have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    rcases graph_adj.mp h with h | h
    · exact ⟨(u,v),Finset.mem_filter.mpr ⟨h,Or.inl rfl⟩,by simp⟩
    · have hn := hS.1 (v,u) h
      exact ⟨(v,u),Finset.mem_filter.mpr ⟨h,Or.inr rfl⟩,by simp [hn]⟩

theorem witness_cycle {S : Finset (Arc V)} (hS : oriented S) (hne : S.Nonempty)
    (hF : ∀ u : V, (incident u S).card ≠ 1) :
    ∃ (a : V) (p : (graphOf S hS).Walk a a), p.IsCycle := by
  classical
  let G := graphOf S hS
  by_contra! h
  have hA : G.IsAcyclic := fun a p hp => h a p hp
  obtain ⟨⟨u,v⟩,he⟩ := hne
  have huv : G.Adj u v := Or.inl he
  let C := G.connectedComponentMk u
  let u' : C := ⟨u,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  let v' : C := ⟨v,(C.mem_supp_congr_adj huv).mp u'.property⟩
  letI : Nontrivial C := ⟨⟨u',v',fun h => huv.ne (congrArg Subtype.val h)⟩⟩
  letI : Fintype C := (inferInstance : Fintype ↥C.supp)
  obtain ⟨a,ha⟩ := (hA.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  have hSub : G.neighborSet a.val ⊆ C.supp := fun x h =>
    (C.mem_supp_congr_adj h).mp a.property
  obtain ⟨b,hb,hu⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := C.toSimpleGraph) (v := a)).mp ha
  have hDegree : G.degree a.val = 1 := (SimpleGraph.degree_eq_one_iff_existsUnique_adj (v := a.val)).mpr
    ⟨b.val,hb,fun x hx => congrArg Subtype.val (hu ⟨x,hSub hx⟩ hx)⟩
  exact hF a.val ((graph_degree S hS a.val).symm.trans hDegree)

theorem walk_flux {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (a : V) :
    (p.darts.map (fun d => coef (d.fst,d.snd) a)).sum =
      (if v=a then (1 : ℤ) else 0) - (if u=a then 1 else 0) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.darts_cons,List.map_cons,List.sum_cons,ih]
    dsimp [coef]
    ring

theorem finset_list {W : Type} [DecidableEq W] (L : List W) (h : L.Nodup) (f : W → ℤ) :
    (∑ a ∈ L.toFinset,f a) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using h₁),ih h₂,List.map_cons,List.sum_cons]

theorem circulation {S T : Finset (Arc V)} (hS : oriented S) (hT : T ⊆ S) (h : ¬ Forest T) :
    ∃ z : Arc V → ℤ,
      (∀ e, z e = 0 ∨ z e = 1 ∨ z e = -1) ∧
      (∀ e, z e ≠ 0 → e ∈ T) ∧
      (∃ e ∈ S, z e ≠ 0) ∧
      ∀ u, flux S z u = 0 := by
  classical
  unfold Forest at h
  push_neg at h
  obtain ⟨U,hUT,hUn,hUF⟩ := h
  have hUS := hUT.trans hT
  have hU : oriented U := ⟨fun e he => hS.1 e (hUS he),fun u v he h => hS.2 u v (hUS he) (hUS h)⟩
  obtain ⟨a,p,hp⟩ := witness_cycle hU hUn hUF
  let G := graphOf U hU
  let store (d : G.Dart) : Arc V := if (d.fst,d.snd) ∈ U then (d.fst,d.snd) else (d.snd,d.fst)
  have store_mem (d : G.Dart) : store d ∈ U := by
    by_cases h : (d.fst,d.snd) ∈ U
    · simpa [store,h] using h
    · simpa [store,h] using (graph_adj.mp d.adj).resolve_left h
  have store_view (d : G.Dart) : store d = (d.fst,d.snd) ∨ store d = (d.snd,d.fst) := by
    unfold store
    split <;> simp
  have pair_edge (d : G.Dart) : d.edge = s((store d).1,(store d).2) := by
    rcases store_view d with h|h
    · rw [h]
      rfl
    · rw [h,Sym2.eq_swap]
      rfl
  have heN := hp.isTrail.edges_nodup
  rw [p.edges_eq_map_darts] at heN
  have hInj (d : G.Dart) (hd : d∈p.darts) (e : G.Dart) (he : e∈p.darts) (h : store d=store e) :
      d=e := List.inj_on_of_nodup_map heN hd he (by rw [pair_edge,pair_edge,h])
  let z (e : Arc V) : ℤ := if h : ∃ d∈p.darts,store d=e then
    (if (h.choose.fst,h.choose.snd) = e then 1 else -1) else 0
  have behavior (d : G.Dart) (hd : d∈p.darts) : z (store d) = if (d.fst,d.snd)=store d then 1 else -1 := by
    have he : ∃ d'∈p.darts,store d'=store d := ⟨d,hd,rfl⟩
    have h := hInj _ he.choose_spec.1 _ hd he.choose_spec.2
    simp only [z,dite_eq_left he,h]
  refine ⟨z,?_,?_,?_,?_⟩
  · intro e
    unfold z
    split
    · split <;> simp
    · simp
  · intro e he
    by_cases h : ∃ d∈p.darts, store d=e
    · obtain ⟨d,_,rfl⟩ := h
      exact hUT (store_mem d)
    · simp [z,dite_eq_right h] at he
  · have hp' : p.darts ≠ [] := by
      intro he
      have hl := hp.three_le_length
      have hd := p.length_darts
      rw [he] at hd
      simp only [List.length_nil] at hd
      omega
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hp'
    refine ⟨store d,hUS (store_mem d),?_⟩
    rw [behavior d hd]
    split <;> simp
  · intro v
    let Q := p.darts.toFinset.image store
    have hm (e : Arc V) : e∈Q ↔ ∃ d∈p.darts,store d=e := by simp [Q] <;> rfl
    have hQ : Q ⊆ S := fun e he => by
      obtain ⟨d,_,rfl⟩ := (hm e).mp he
      exact hUS (store_mem d)
    have hz : flux S z v = ∑ e∈Q,coef e v*z e := by
      symm
      exact Finset.sum_subset hQ (fun e _ he => by simp [z,dite_eq_right (mt (hm e).mpr he)])
    rw [hz]
    unfold Q
    rw [Finset.sum_image (by intro d hd e he h; exact hInj d (List.mem_toFinset.mp hd) e (List.mem_toFinset.mp he) h)]
    have eq (d : G.Dart) (hd : d ∈ p.darts.toFinset) :
        coef (store d) v * z (store d) = coef (d.fst,d.snd) v := by
      rw [behavior d (List.mem_toFinset.mp hd)]
      rcases store_view d with h|h
      · rw [h]
        simp
      · have hn : (d.fst,d.snd) ≠ (d.snd,d.fst) := fun hh => d.fst_ne_snd (congrArg Prod.fst hh)
        rw [h,ite_eq_right hn]
        unfold coef
        ring
    rw [Finset.sum_congr rfl eq,finset_list _ (List.Nodup.of_map _ heN),walk_flux]
    exact sub_self _

end Abstract

noncomputable def yPort (s : ℕ) (q : ℕ → ℕ → Bool) (p : Hole s) (enter : Bool) : ℤ :=
  ∑ e ∈ grid s, if ¬ xAxis e ∧ (if enter then e.2 else e.1) = p
    then charge (q e.1.2.val e.1.1.val) else 0

theorem yPort_flip (s : ℕ) (q : ℕ → ℕ → Bool) (p : Hole s) (enter : Bool) :
    yPort s q p enter = xPort s q p.swap enter := by
  classical
  unfold yPort xPort
  refine Finset.sum_bij (fun e _ => swapEdge e) (fun e he => swap_grid.mpr he) ?_ ?_ ?_
  · intro a _ b _ h
    exact swap_edge_inv.injective h
  · intro e he
    exact ⟨swapEdge e,swap_grid.mpr he,swap_edge_inv e⟩
  · intro e he
    have hs : (if enter then (swapEdge e).2 else (swapEdge e).1) =
        (if enter then e.2 else e.1).swap := by cases enter <;> rfl
    simp only [flip_axis he,hs]
    have h : ∀ p q : Hole s, p.swap = q.swap ↔ p=q := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [Prod.mk.injEq,and_comm]
    simp only [h,swapEdge]
    rfl

def load (A B : ℕ → ℕ → Bool) (e : Edge s) : ℤ :=
  if xAxis e then charge (readFlag A B e) else -charge (readFlag A B e)

theorem flux_corner (s : ℕ) (A B : ℕ → ℕ → Bool) (p : Hole s) :
    flux (grid s) (load A B) p = corner s A B p.1.val p.2.val := by
  have hcalc : flux (grid s) (load A B) p =
      xPort s A p true + yPort s B p false - xPort s A p false - yPort s B p true := by
    simp only [flux,xPort,yPort,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,ite_true,ite_false,
      Bool.false_eq_true]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : e.1.1 ≠ e.2.1
    · simp only [load,readFlag,xAxis,hx,ite_true,ite_false,not_true_eq_false,false_and,true_and]
      by_cases h₁ : e.1=p <;> by_cases h₂ : e.2=p <;> simp [coef,h₁,h₂] <;>
        try ring <;> split_ifs <;> ring
    · simp only [load,readFlag,xAxis,hx,ite_true,ite_false,not_false_eq_true,false_and,true_and]
      by_cases h₁ : e.1=p <;> by_cases h₂ : e.2=p <;> simp [coef,h₁,h₂] <;>
        try ring <;> split_ifs <;> ring
  rw [hcalc,yPort_flip,yPort_flip,xPort_in,xPort_out,xPort_out,xPort_in]
  unfold corner
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem load_eq {A B A' B' : ℕ → ℕ → Bool} (e : Edge s) :
    load A B e = load A' B' e ↔ readFlag A B e = readFlag A' B' e := by
  have c : ∀ a b : Bool, charge a = charge b ↔ a=b := by decide
  by_cases h : xAxis e <;> simp [load,h,c]

theorem subtract_flux {V : Type} [DecidableEq V] (S : Finset (Arc V)) (f g : Arc V → ℤ) (u : V) :
    flux S (fun e => f e-g e) u = flux S f u - flux S g u := by
  simp only [flux,mul_sub,Finset.sum_sub_distrib]

theorem grid_oriented (s : ℕ) : oriented (grid s) := by
  let rank (p : Hole s) := p.1.val+p.2.val
  have rises (e : Edge s) (he : e ∈ grid s) : rank e.1 < rank e.2 := by
    rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩ <;> simp [rank,edgeX,edgeY] <;> omega
  exact ⟨fun e he h => (rises e he).ne (congrArg rank h),fun u v h h' =>
    (rises (u,v) h).asymm (rises (v,u) h')⟩

def mesh (s b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (bound s b+1)) ×ˢ (Finset.range (bound s b+1))).filter
    (fun v => band b v.1 ∨ band b v.2)

theorem mesh_site {s b x y : ℕ} : (x,y)∈mesh s b ↔ site s b x y := by
  simp [mesh,site,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff,and_assoc]

noncomputable def corridor (s b : ℕ) (e : Edge s) : Finset (ℕ × ℕ) := by
  classical
  exact (mesh s b).filter (fun p => rect b e p.1 p.2)

theorem mem_corridor {s b : ℕ} {e : Edge s} {p : ℕ × ℕ} :
    p∈corridor s b e ↔ p∈mesh s b ∧ rect b e p.1 p.2 := by
  classical
  unfold corridor
  exact Finset.mem_filter

theorem corridor_point {s b : ℕ} {e : Edge s} (he : e ∈ grid s) : (corridor s b e).Nonempty := by
  obtain ⟨x,y,h,r⟩ := rect_point (b := b) he
  exact ⟨(x,y),mem_corridor.mpr ⟨mesh_site.mpr h,r⟩⟩

theorem corridor_disjoint {s b : ℕ} {e g : Edge s} (he : e ∈ grid s) (hg : g ∈ grid s)
    (hne : e≠g) : Disjoint (corridor s b e) (corridor s b g) :=
  Finset.disjoint_left.mpr fun _ h h' => hne (rect_unique he hg (mem_corridor.mp h).2 (mem_corridor.mp h').2)

noncomputable def unobserved (s b : ℕ) (O : Finset (ℕ × ℕ)) : Finset (Edge s) := by
  classical
  exact (grid s).filter (fun e => Disjoint O (corridor s b e))

theorem mem_unknown {s b : ℕ} {O : Finset (ℕ × ℕ)} {e : Edge s} :
    e∈unobserved s b O ↔ e∈grid s ∧ Disjoint O (corridor s b e) := by
  unfold unobserved
  exact Finset.mem_filter

def agreeOn (P : Finset (ℕ × ℕ)) (f g : Color) : Prop :=
  ∀ p∈P, f p.1 p.2 = g p.1 p.2

def Determines (s b : ℕ) (O : Finset (ℕ × ℕ)) : Prop :=
  ∀ f g : Color, Valid s b f → Valid s b g →
    (∀ p : Hole s, winding b f p.1.val p.2.val = winding b g p.1.val p.2.val) →
    agreeOn O f g → agreeOn (mesh s b) f g

theorem load_wind (s b : ℕ) (A B : ℕ → ℕ → Bool) (p : Hole s) :
    winding b (paint s b A B) p.1.val p.2.val = flux (grid s) (load A B) p :=
  (direct_winding s b A B _ _).trans (flux_corner s A B p).symm

theorem bits_match (s b : ℕ) (A B A' B' : ℕ → ℕ → Bool) (O : Finset (ℕ × ℕ))
    (hO : O ⊆ mesh s b)
    (hf : ∀ e ∈ grid s, ¬ Disjoint O (corridor s b e) → load A B e = load A' B' e) :
    agreeOn O (paint s b A B) (paint s b A' B') := by
  intro p hp
  obtain ⟨x,y⟩ := p
  have hs := mesh_site.mp (hO hp)
  rcases site_classify hs with hP|⟨e,he,hr⟩
  · exact ((paint_valid s b A B x y hs).2.2 hP).trans ((paint_valid s b A' B' x y hs).2.2 hP).symm
  · apply (rect_read A B A' B' he hr).2.mpr
    apply (load_eq e).mp (hf e he ?_)
    exact fun h => Finset.disjoint_left.mp h hp (mem_corridor.mpr ⟨hO hp,hr⟩)

theorem orientation_toggles (s : ℕ) (z : Edge s → ℤ)
    (hz : ∀ e, z e = 0 ∨ z e = 1 ∨ z e = -1) :
    ∃ A B A' B' : ℕ → ℕ → Bool, ∀ e ∈ grid s, load A B e - load A' B' e = z e := by
  let val (e : Edge s) := if xAxis e then z e else -z e
  let q (e : Edge s) := decide (val e = 1)
  let q' (e : Edge s) := decide (val e = -1)
  obtain ⟨A,B,hr⟩ := cast_flags s q
  obtain ⟨A',B',hr'⟩ := cast_flags s q'
  refine ⟨A,B,A',B',fun e he => ?_⟩
  unfold load
  rw [hr e he,hr' e he]
  by_cases h : xAxis e <;> rcases hz e with hZ|hZ|hZ <;> norm_num [h,hZ,q,q',val,charge]

theorem determines_forest (s b : ℕ) (O : Finset (ℕ × ℕ)) (hO : O ⊆ mesh s b) :
    Determines s b O ↔ Forest (unobserved s b O) := by
  classical
  constructor
  · intro h
    by_contra hn
    have su : unobserved s b O ⊆ grid s := fun _ he => (mem_unknown.mp he).1
    obtain ⟨z,hz,hs,⟨e,he,hnz⟩,hd⟩ := circulation (grid_oriented s) su hn
    obtain ⟨A,B,A',B',hr⟩ := orientation_toggles s z hz
    let f := paint s b A B
    let g := paint s b A' B'
    have slope (p : Hole s) : winding b f p.1.val p.2.val = winding b g p.1.val p.2.val := by
      have hh := hd p
      have tt : flux (grid s) z p = flux (grid s) (fun u => load A B u-load A' B' u) p := by
        exact Finset.sum_congr rfl (fun u hu => congrArg (fun x => coef u p*x) (hr u hu).symm)
      rw [tt,subtract_flux,← load_wind,← load_wind] at hh
      exact sub_eq_zero.mp hh
    have hObs : agreeOn O f g := bits_match s b A B A' B' O hO (fun u hu hn => by
      have eq : z u = 0 := by by_contra! h; exact hn (mem_unknown.mp (hs u h)).2
      apply sub_eq_zero.mp
      rw [hr u hu,eq])
    have hg := h f g (paint_valid s b A B) (paint_valid s b A' B') slope hObs
    obtain ⟨x,y,hXY,hrE⟩ := rect_point (b := b) he
    have hu := hg (x,y) (mesh_site.mpr hXY)
    have eq := (load_eq e).mpr ((rect_read A B A' B' he hrE).2.mp hu)
    apply hnz
    rw [← hr e he,eq,sub_self]
  · intro hF f g hf hg hWind hObs
    obtain ⟨A,B,hEq⟩ := normalize hf
    obtain ⟨A',B',hEq'⟩ := normalize hg
    let z (e : Edge s) := load A B e - load A' B' e
    have hZero (p : Hole s) : flux (grid s) z p = 0 := by
      rw [show flux (grid s) z p = _ from subtract_flux _ _ _ _,
        ← load_wind,← load_wind,← winding_congr _ _ p.1.isLt p.2.isLt hEq,
        ← winding_congr _ _ p.1.isLt p.2.isLt hEq',hWind p,sub_self]
    have hs (e : Edge s) (he : e∈grid s) (hZ : z e≠0) : e ∈ unobserved s b O := by
      refine mem_unknown.mpr ⟨he,Finset.disjoint_left.mpr ?_⟩
      rintro ⟨x,y⟩ hO hC
      obtain ⟨hV,hr⟩ := mem_corridor.mp hC
      have hv := mesh_site.mp hV
      have eY := hObs (x,y) hO
      have ee : paint s b A B x y = paint s b A' B' x y := (hEq x y hv).symm.trans (eY.trans (hEq' x y hv))
      have h := (load_eq e).mpr ((rect_read A B A' B' he hr).2.mp ee)
      exact hZ (sub_eq_zero.mpr h)
    have hSol := anchored hF (grid_oriented s) z hs hZero
    have hGeo := bits_match s b A B A' B' (mesh s b) (fun _ h => h) (fun e he _ => sub_eq_zero.mp (hSol e he))
    intro p hp
    have hv := mesh_site.mp hp
    exact (hEq _ _ hv).trans ((hGeo p hp).trans (hEq' _ _ hv).symm)

def idxX (s : ℕ) (a : Fin (s-1) × Fin s) : Edge s :=
  edgeX s a.1.val a.2.val (by have := a.1.isLt; omega) a.2.isLt

def idxY (s : ℕ) (a : Fin (s-1) × Fin s) : Edge s := swapEdge (idxX s a)

theorem idx_inj (s : ℕ) : Function.Injective (idxX s) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun e : Edge s => e.1.1.val) h))
    (Fin.ext (congrArg (fun e : Edge s => e.1.2.val) h))

theorem idx_mem (s : ℕ) (a : Fin (s-1) × Fin s) : idxX s a ∈ grid s := edgeX_mem _ _

theorem grid_card (s : ℕ) : (grid s).card = 2*(s-1)*s := by
  let X := Finset.univ.image (idxX s)
  let Y := Finset.univ.image (idxY s)
  have hX (e : Edge s) (h : e ∈ X) : e∈grid s ∧ xAxis e := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨idx_mem s a,xAxis_x _ _⟩
  have hY (e : Edge s) (h : e ∈ Y) : e∈grid s ∧ ¬ xAxis e := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨swap_grid.mpr (idx_mem s a),(flip_axis (idx_mem s a)).not.mpr (not_not.mpr (xAxis_x _ _))⟩
  have he : grid s = X ∪ Y := by
    ext e
    constructor
    · intro h
      rcases grid_cases h with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(⟨i,by omega⟩,⟨j,hj⟩),Finset.mem_univ _,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(⟨j,by omega⟩,⟨i,hi⟩),Finset.mem_univ _,rfl⟩)
    · intro h
      exact (Finset.mem_union.mp h).elim (fun h => (hX _ h).1) (fun h => (hY _ h).1)
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun e hx hy => (hY e hy).2 (hX e hx).2
  have hc : Function.Injective (idxY s) := swap_edge_inv.injective.comp (idx_inj s)
  rw [he,Finset.card_union_of_disjoint hd]
  unfold X Y
  simp [Finset.card_image_of_injective _ (idx_inj s),Finset.card_image_of_injective _ hc,Fintype.card_prod]
  ring

def comb (s : ℕ) : Finset (Edge s) :=
  (grid s).filter (fun e => xAxis e ∨ e.1.1.val=0)

theorem comb_forest (s : ℕ) : Forest (comb s) := by
  classical
  intro U hU hN
  have hGrid (e : Edge s) (he : e∈U) : e∈grid s := (Finset.mem_filter.mp (hU he)).1
  let support : Finset (Hole s) := U.image Prod.fst ∪ U.image Prod.snd
  let rank (p : Hole s) := p.1.val+p.2.val
  have hs : support.Nonempty := by
    obtain ⟨u,hu⟩ := hN
    exact ⟨u.1,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image support rank hs
  have rising (e : Edge s) (he : e∈U) : rank e.1 < rank e.2 := by
    rcases grid_cases (hGrid _ he) with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩ <;> simp [rank,edgeX,edgeY] <;> omega
  have inbound (e : Edge s) (he : e ∈ incident p U) : e.2=p := by
    obtain ⟨he,hh|hh⟩ := Finset.mem_filter.mp he
    · have hh' := hmax e.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
      have hr := rising e he
      rw [hh] at hr
      exact False.elim ((not_lt_of_ge hh') hr)
    · exact hh
  have hNon : (incident p U).Nonempty := by
    rcases Finset.mem_union.mp hp with hh|hh
    · obtain ⟨e,he,h⟩ := Finset.mem_image.mp hh
      exact ⟨e,Finset.mem_filter.mpr ⟨he,Or.inl h⟩⟩
    · obtain ⟨e,he,h⟩ := Finset.mem_image.mp hh
      exact ⟨e,Finset.mem_filter.mpr ⟨he,Or.inr h⟩⟩
  have unique (e e' : Edge s) (he : e∈incident p U) (he' : e'∈incident p U) : e=e' := by
    have h₁ := (Finset.mem_filter.mp he).1
    have h₂ := (Finset.mem_filter.mp he').1
    have eq := (inbound e he).trans (inbound e' he').symm
    have eX := congrArg (fun a : Hole s => a.1.val) eq
    have eY := congrArg (fun a : Hole s => a.2.val) eq
    have c₁ := (Finset.mem_filter.mp (hU h₁)).2
    have c₂ := (Finset.mem_filter.mp (hU h₂)).2
    rcases grid_cases (hGrid e h₁) with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩ <;>
      rcases grid_cases (hGrid e' h₂) with ⟨a,b,ha,hb,rfl⟩|⟨a,b,ha,hb,rfl⟩
    · change i+1=a+1 at eX
      change j=b at eY
      have ei : i=a := by omega
      subst a b
      rfl
    · have hz : a=0 := c₂.resolve_left (xAxis_y ha hb)
      change i+1=a at eX
      omega
    · have hz : i=0 := c₁.resolve_left (xAxis_y hi hj)
      change i=a+1 at eX
      omega
    · change i=a at eX
      change j+1=b+1 at eY
      have ej : j=b := by omega
      subst a b
      rfl
  obtain ⟨e,he⟩ := hNon
  exact ⟨p,Finset.card_eq_one.mpr ⟨e,Finset.eq_singleton_iff_unique_mem.mpr
    ⟨he,fun x hx => unique x e hx he⟩⟩⟩

def omitEdge (s : ℕ) (p : Fin (s-1) × Fin (s-1)) : Edge s :=
  edgeY s (p.1.val+1) p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)

theorem comb_missing (s : ℕ) : ((grid s) \ comb s).card = (s-1)^2 := by
  classical
  have hm (a : Fin (s-1) × Fin (s-1)) : omitEdge s a ∈ grid s \ comb s := by
    refine Finset.mem_sdiff.mpr ⟨edgeY_mem _ _,?_⟩
    intro h
    rcases (Finset.mem_filter.mp h).2 with h|h
    · exact xAxis_y _ _ h
    · change a.1.val+1=0 at h
      omega
  have hE : grid s \ comb s = Finset.univ.image (omitEdge s) := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hN⟩ := Finset.mem_sdiff.mp he
      rcases grid_cases he with ⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩
      · exact False.elim (hN (Finset.mem_filter.mpr ⟨he,Or.inl (xAxis_x hi hj)⟩))
      · have h₁ : i ≠ 0 := fun h => hN (Finset.mem_filter.mpr ⟨he,Or.inr h⟩)
        let u : Fin (s-1) := ⟨i-1,by omega⟩
        let v : Fin (s-1) := ⟨j,by omega⟩
        have h₂ : (i-1)+1=i := by omega
        exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_univ _,Prod.ext
          (Prod.ext (Fin.ext h₂) rfl) (Prod.ext (Fin.ext h₂) rfl)⟩
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact hm a
  have hInj : Function.Injective (omitEdge s) := by
    intro a b h
    have h₁ : a.1.val+1=b.1.val+1 := congrArg (fun e : Edge s => e.1.1.val) h
    have h₂ : a.2.val=b.2.val := congrArg (fun e : Edge s => e.1.2.val) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h₂)
  rw [hE,Finset.card_image_of_injective _ hInj]
  simp [Fintype.card_prod,pow_two]

theorem hit_bound (s b : ℕ) (P : Finset (ℕ × ℕ)) :
    (grid s \ unobserved s b P).card ≤ P.card := by
  classical
  let K := grid s \ unobserved s b P
  have pos (e : ↥K) : ∃ v, v ∈ P ∧ v ∈ corridor s b e.val := by
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp e.property
    exact Finset.not_disjoint_iff.mp (fun h => hn (mem_unknown.mpr ⟨he,h⟩))
  let f (e : ↥K) := (pos e).choose
  have hf : Function.Injective f := by
    intro e g eq
    apply Subtype.ext
    have he := (Finset.mem_sdiff.mp e.property).1
    have hg := (Finset.mem_sdiff.mp g.property).1
    have h := (pos e).choose_spec.2
    change f e ∈ corridor s b e.val at h
    rw [eq] at h
    exact rect_unique he hg (mem_corridor.mp h).2 (mem_corridor.mp (pos g).choose_spec.2).2
  have h := Finset.card_le_card (show K.attach.image f ⊆ P from fun v hv => by
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
    exact (pos e).choose_spec.1)
  rwa [Finset.card_image_of_injective _ hf,Finset.card_attach] at h

theorem optimal (s b : ℕ) (hs : 2 ≤ s) (q : ℕ) :
    (∃ P ⊆ mesh s b, P.card ≤ q ∧ Forest (unobserved s b P)) ↔ (s-1)^2≤q := by
  classical
  constructor
  · rintro ⟨P,_,hc,hF⟩
    have univN : (Finset.univ : Finset (Hole s)).Nonempty :=
      ⟨(⟨0,by omega⟩,⟨0,by omega⟩),Finset.mem_univ _⟩
    have h := forest_count univN
      (fun e he => ⟨Finset.mem_univ _,Finset.mem_univ _,(grid_oriented s).1 e (mem_unknown.mp he).1⟩) hF
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
    have hHit := hit_bound s b P
    have part := Finset.card_sdiff_add_card_eq_card (show unobserved s b P ⊆ grid s from fun _ h => (mem_unknown.mp h).1)
    rw [grid_card] at part
    have hId : (s-1)^2+s*s=2*(s-1)*s+1 := by
      let k := s-1
      have he : s=k+1 := by omega
      change k^2+s*s=2*k*s+1
      rw [he]
      ring
    omega
  · intro hq
    let T := grid s \ comb s
    have ex (e : ↥T) : ∃ p, p ∈ corridor s b e.val :=
      corridor_point (Finset.mem_sdiff.mp e.property).1
    let c (e : ↥T) := (ex e).choose
    let P := T.attach.image c
    have hc (e : ↥T) : c e ∈ corridor s b e.val := (ex e).choose_spec
    refine ⟨P,?_ ,?_ ,?_⟩
    · intro p hp
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
      exact (mem_corridor.mp (hc e)).1
    · exact Finset.card_image_le.trans (by rw [Finset.card_attach,comb_missing]; exact hq)
    · have hu : unobserved s b P ⊆ comb s := by
        intro e he
        obtain ⟨hg,hd⟩ := mem_unknown.mp he
        by_contra! he
        let a : ↥T := ⟨e,Finset.mem_sdiff.mpr ⟨hg,he⟩⟩
        exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem c (Finset.mem_attach _ _)) (hc a)
      intro U hU huN
      exact comb_forest s U (hU.trans hu) huN

end PEqualNP.Outside.L_lib_2150_aux

set_option maxHeartbeats 2500000 in

theorem PEqualNP.Outside.L_lib_2150 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b : Nat, 2 ≤ s → 0 < b →
  let p := b+3
  let D := s*p+b
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let V := ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter
    (fun v => band v.1 ∨ band v.2)
  let affine := fun (x y : Nat) => (x+y) % 3
  let valid := fun (f : C) => ∀ v ∈ V,
    ((v.1+1,v.2) ∈ V → f v.1 v.2 ≠ f (v.1+1) v.2) ∧
    ((v.1,v.2+1) ∈ V → f v.1 v.2 ≠ f v.1 (v.2+1)) ∧
    (border v.1 ∨ border v.2 ∨ (band v.1 ∧ band v.2) → (f v.1 v.2).val = affine v.1 v.2)
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let wind := fun (f : C) (a : F) =>
    let x := a.1.val*p+b
    let y := a.2.val*p+b
    (∑ i ∈ Finset.range 3, (dx f (x+i) y + dy f (x+3) (y+i) -
      dx f (x+i) (y+3) - dy f x (y+i))) / 6
  let agree := fun (U : Finset (Nat × Nat)) (f g : C) => ∀ v ∈ U, f v.1 v.2 = g v.1 v.2
  let works := fun (P : Finset (Nat × Nat)) (t : Nat) => ∀ f g : C,
    valid f → valid g → wind f = wind g → ∀ E ⊆ P, E.card < t →
      agree (P \ E) f g → agree V f g
  let edges := (Finset.univ : Finset (F × F)).filter (fun e =>
    (e.1.1.val+1 = e.2.1.val ∧ e.1.2 = e.2.2) ∨
    (e.1.2.val+1 = e.2.2.val ∧ e.1.1 = e.2.1))
  let sites := fun (e : F × F) => V.filter (fun v =>
    if e.1.1 ≠ e.2.1 then
      e.2.1.val*p ≤ v.1 ∧ v.1 ≤ e.2.1.val*p+b ∧
      e.1.2.val*p+b < v.2 ∧ v.2 < e.1.2.val*p+b+3
    else e.1.2.val*p+p ≤ v.2 ∧ v.2 ≤ e.1.2.val*p+p+b ∧
      e.1.1.val*p+b < v.1 ∧ v.1 < e.1.1.val*p+b+3)
  let forest := fun (T : Finset (F × F)) => ∀ U ⊆ T, U.Nonempty →
    ∃ a : F, (U.filter (fun e => e.1 = a ∨ e.2 = a)).card = 1
  (∀ P ⊆ V, ∀ t : Nat, 0 < t → (works P t ↔ ∀ E ⊆ P, E.card < t →
    forest (edges.filter (fun e => Disjoint (P \ E) (sites e))))) ∧
  ∀ budget : Nat, (∃ P ⊆ V, P.card ≤ budget ∧ works P 1) ↔ (s-1)^2 ≤ budget := by
  intro s b hs hb p D F C band border V affine valid step dx dy wind agree works edges sites forest
  classical
  let eEq : DecidableEq (Fin s × Fin s) := inferInstance
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hV : V = L_lib_2150_aux.mesh s b := by
    ext v
    simp only [V,L_lib_2150_aux.mesh,p,D,L_lib_2150_aux.bound,band,L_lib_2150_aux.band,Finset.mem_filter]
  have hG : edges = L_lib_2150_aux.grid s := by
    ext e
    simp only [edges,L_lib_2150_aux.grid,Finset.mem_filter]
  have hz (e : F × F) : sites e = L_lib_2150_aux.corridor s b e := by
    ext q
    simp only [sites,hV,L_lib_2150_aux.mem_corridor,Finset.mem_filter,L_lib_2150_aux.rect,p]
    all_goals by_cases h : e.1.1 = e.2.1 <;> simp [h]
  have hFore (T : Finset (F × F)) : forest T ↔ @L_lib_2150_aux.Forest F eEq T := by
    have eq (U : Finset (F × F)) (p : F) :
        (U.filter (fun e => e.1 = p ∨ e.2 = p)) = @L_lib_2150_aux.incident F eEq p U := by
      ext e
      simp only [Finset.mem_filter,L_lib_2150_aux.incident]
    change (∀ U ⊆ T, U.Nonempty → ∃ a : F, (U.filter (fun e => e.1=a ∨ e.2=a)).card=1) ↔ _
    simp only [L_lib_2150_aux.Forest,eq] <;> rfl
  have cval (x y : ℕ) : (L_lib_2150_aux.base x y).val = affine x y := rfl
  have hmem (x y : ℕ) : (x,y)∈V ↔ L_lib_2150_aux.site s b x y := hV ▸ L_lib_2150_aux.mesh_site
  have well (f : C) : valid f ↔ L_lib_2150_aux.Valid s b f := by
    constructor
    · intro hv x y h
      obtain ⟨hx,hy,hP⟩ := hv (x,y) ((hmem x y).mpr h)
      refine ⟨fun hh => hx ((hmem _ _).mpr hh),fun hh => hy ((hmem _ _).mpr hh),?_⟩
      intro hh
      exact Fin.ext ((hP hh).trans (cval x y).symm)
    · rintro hv ⟨x,y⟩ h
      obtain ⟨hx,hy,hP⟩ := hv x y ((hmem x y).mp h)
      exact ⟨fun hh => hx ((hmem _ _).mp hh),fun hh => hy ((hmem _ _).mp hh),fun hh =>
        (congrArg Fin.val (hP hh)).trans (cval x y)⟩
  have hsco (a b : Fin 3) : step a b = L_lib_2150_aux.score a b := by
    by_cases h : (a.val+1)%3=b.val <;> simp [step,L_lib_2150_aux.score,h]
  have hwind (f : C) (a : F) : wind f a = L_lib_2150_aux.winding b f a.1.val a.2.val := by
    simp only [wind,dx,dy,L_lib_2150_aux.winding,p,hsco]
  have allwind (f g : C) : wind f = wind g ↔
      ∀ a : F, L_lib_2150_aux.winding b f a.1.val a.2.val = L_lib_2150_aux.winding b g a.1.val a.2.val := by
    simp only [funext_iff,hwind]
  have det (O : Finset (ℕ × ℕ)) (ho : O ⊆ V) :
      (∀ f g : C, valid f → valid g → wind f = wind g → agree O f g → agree V f g) ↔
        forest (edges.filter (fun e => Disjoint O (sites e))) := by
    have eq : edges.filter (fun e => Disjoint O (sites e)) = L_lib_2150_aux.unobserved s b O := by
      ext e
      simp only [Finset.mem_filter,L_lib_2150_aux.mem_unknown,hG,hz]
      exact L_lib_2150_aux.mem_unknown.symm
    rw [eq,hFore]
    have hh := L_lib_2150_aux.determines_forest s b O (hV ▸ ho)
    constructor
    · intro h
      apply hh.mp
      intro f g hf hg he ho
      have hEq := h f g ((well f).mpr hf) ((well g).mpr hg) ((allwind f g).mpr he) ho
      rwa [hV] at hEq
    · intro h f g hf hg he hObs
      have hEq := (hh.mpr h) f g ((well f).mp hf) ((well g).mp hg) ((allwind f g).mp he) hObs
      rwa [hV]
  have wEquiv (P : Finset (ℕ × ℕ)) (hp : P⊆V) (t : ℕ) :
      works P t ↔ ∀ E ⊆ P, E.card<t → forest (edges.filter (fun e => Disjoint (P\E) (sites e))) := by
    constructor
    · intro h E he hc
      have hh := det (P \ E) (fun _ hz => hp ((Finset.mem_sdiff.mp hz).1))
      exact hh.mp (fun f g hf hg hwind hAgree => h f g hf hg hwind E he hc hAgree)
    · intro h f g hf hg hw E he hc hAgree
      have hh := det (P \ E) (fun _ hz => hp ((Finset.mem_sdiff.mp hz).1))
      exact (hh.mpr (h E he hc)) f g hf hg hw hAgree
  refine ⟨fun P hp t _ => wEquiv P hp t,?_⟩
  have hOne (P : Finset (ℕ × ℕ)) (hp : P⊆V) :
      works P 1 ↔ @L_lib_2150_aux.Forest F eEq (L_lib_2150_aux.unobserved s b P) := by
    rw [wEquiv P hp 1]
    have hEq : edges.filter (fun e => Disjoint P (sites e)) = L_lib_2150_aux.unobserved s b P := by
      ext e
      simp only [Finset.mem_filter,L_lib_2150_aux.mem_unknown,hG,hz]
      exact L_lib_2150_aux.mem_unknown.symm
    constructor
    · intro h
      have hh := h ∅ (Finset.empty_subset _) (by simp)
      simpa only [Finset.sdiff_empty,hEq,hFore] using hh
    · intro h E he hc
      have hZ : E = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hc)
      simpa only [hZ,Finset.sdiff_empty,hEq,hFore] using h
  intro budget
  have h := L_lib_2150_aux.optimal s b hs budget
  constructor
  · rintro ⟨P,hp,hc,hW⟩
    exact h.mp ⟨P,hV ▸ hp,hc,(hOne P hp).mp hW⟩
  · intro hB
    obtain ⟨P,hp,hc,hF⟩ := h.mpr hB
    have hp' : P⊆V := hV.symm ▸ hp
    exact ⟨P,hp',hc,(hOne P hp').mpr hF⟩

