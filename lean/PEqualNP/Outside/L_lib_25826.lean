import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25826_aux

def val (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    val A ((F.getD c []).getD p 0) ≠ val A ((F.getD c []).getD q 0)

theorem nae_transfer {F G : List (List ℕ)} {A B : ℕ → Bool} {c d : ℕ}
    (hlen : (G.getD d []).length = (F.getD c []).length)
    (hv : ∀ p, p < (F.getD c []).length →
      val A ((G.getD d []).getD p 0) = val B ((F.getD c []).getD p 0)) :
    nae G A d ↔ nae F B c := by
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    rw [hlen] at hp hq
    exact ⟨p, hp, q, hq, by rwa [← hv p hp, ← hv q hq]⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, hlen ▸ hp, q, hlen ▸ hq, by rwa [hv p hp, hv q hq]⟩

theorem nae_congr {F : List (List ℕ)} {A B : ℕ → Bool} {c : ℕ}
    (h : ∀ p, p < (F.getD c []).length →
      A ((F.getD c []).getD p 0 / 2) = B ((F.getD c []).getD p 0 / 2)) :
    nae F A c ↔ nae F B c :=
  nae_transfer rfl (fun p hp => by simp only [val, h p hp])

theorem val_compl (B : ℕ → Bool) (l : ℕ) : val (fun v => !B v) l = !(val B l) := by
  simp only [val]
  cases B (l / 2) <;> cases (l % 2 == 1) <;> rfl

theorem nae_compl {F : List (List ℕ)} {B : ℕ → Bool} {c : ℕ} :
    nae F (fun v => !B v) c ↔ nae F B c := by
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rw [val_compl, val_compl] at h
    intro e
    exact h (by rw [e])
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rw [val_compl, val_compl]
    intro e
    apply h
    cases h1 : val B ((F.getD c []).getD p 0) <;> cases h2 : val B ((F.getD c []).getD q 0) <;>
      simp_all

theorem pos_neg_of_sum_zero {ι : Type} (s : Finset ι) (t : ι → ℚ) (hs : ∑ i ∈ s, t i = 0)
    (i0 : ι) (hi0 : i0 ∈ s) (hne : t i0 ≠ 0) :
    (∃ i ∈ s, 0 < t i) ∧ (∃ i ∈ s, t i < 0) := by
  constructor
  · by_contra h
    push_neg at h
    exact hne ((Finset.sum_eq_zero_iff_of_nonpos h).mp hs i0 hi0)
  · by_contra h
    push_neg at h
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg h).mp hs i0 hi0)

def sgn (l : ℕ) : ℚ := if l % 2 = 1 then -1 else 1

theorem sgn_ne (l : ℕ) : sgn l ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

theorem kernel_vec (F : List (List ℕ)) (m : ℕ) (g : ℕ → ℕ) (hlt : F.length < m) :
    ∃ y : Fin m → ℚ, y ≠ 0 ∧ ∀ c, c < F.length →
      ∑ p ∈ Finset.range (F.getD c []).length, sgn ((F.getD c []).getD p 0) *
        (∑ i : Fin m, if g i = (F.getD c []).getD p 0 / 2 then y i else 0) = 0 := by
  classical
  let M : Matrix (Fin F.length) (Fin m) ℚ := fun c i =>
    ∑ p ∈ Finset.range (F.getD c []).length,
      if g i = (F.getD c []).getD p 0 / 2 then sgn ((F.getD c []).getD p 0) else 0
  have hk : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
  obtain ⟨y, hy, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨y, hne, fun c hc => ?_⟩
  have h1 : (Matrix.mulVec M y) ⟨c, hc⟩ = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    rw [hy]
    rfl
  refine Eq.trans ?_ h1
  simp only [Matrix.mulVec, dotProduct, M, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

theorem val_sign (A : ℕ → Bool) (X : ℕ → ℚ) (hA : ∀ w, X w ≠ 0 → A w = decide (0 < X w))
    (l : ℕ) : (0 < sgn l * X (l / 2) → val A l = true) ∧
      (sgn l * X (l / 2) < 0 → val A l = false) := by
  unfold sgn val
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · rw [if_neg (show ¬ (l % 2 = 1) by omega), one_mul, h]
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rw [hA _ (ne_of_gt hp)]; simp [hp]
    · rw [hA _ (ne_of_lt hn)]; simp [not_lt.mpr hn.le]
  · rw [if_pos h, h]
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · have : X (l / 2) < 0 := by linarith
      rw [hA _ (ne_of_lt this)]; simp [not_lt.mpr this.le]
    · have : 0 < X (l / 2) := by linarith
      rw [hA _ (ne_of_gt this)]; simp [this]

/-- Seymour-type deficiency bound for NAE: a list in which every clause can be dropped
to get a satisfiable list, and which has more occurring variables than clauses, is
satisfiable. -/
theorem deficiency (F : List (List ℕ)) (m : ℕ) (g : ℕ → ℕ)
    (ginj : ∀ i j, i < m → j < m → g i = g j → i = j)
    (gocc : ∀ i, i < m → ∃ c, c < F.length ∧ ∃ p, p < (F.getD c []).length ∧
      (F.getD c []).getD p 0 / 2 = g i)
    (hlt : F.length < m)
    (hmin : ∀ c, c < F.length → ∃ A : ℕ → Bool, ∀ d, d < F.length → d ≠ c → nae F A d) :
    ∃ A : ℕ → Bool, ∀ c, c < F.length → nae F A c := by
  classical
  obtain ⟨y, hy0, hy⟩ := kernel_vec F m g hlt
  set X : ℕ → ℚ := fun w => ∑ i : Fin m, if g i = w then y i else 0 with hX
  have hXg : ∀ i : Fin m, X (g i) = y i := by
    intro i
    simp only [hX]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (Fin.ext (ginj _ _ j.isLt i.isLt h))
    · simp
  obtain ⟨i0, hi0⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  obtain ⟨c0, hc0, p0, hp0, hv0⟩ := gocc i0 i0.isLt
  obtain ⟨B, hB⟩ := hmin c0 hc0
  let A : ℕ → Bool := fun w => if X w ≠ 0 then decide (0 < X w) else B w
  have hA : ∀ w, X w ≠ 0 → A w = decide (0 < X w) := fun w hw => by simp [A, hw]
  refine ⟨A, fun d hd => ?_⟩
  by_cases ht : ∃ p, p < (F.getD d []).length ∧ X ((F.getD d []).getD p 0 / 2) ≠ 0
  · obtain ⟨p1, hp1, hX1⟩ := ht
    have hsum := hy d hd
    obtain ⟨⟨q1, hq1, hpos⟩, ⟨q2, hq2, hneg⟩⟩ :=
      pos_neg_of_sum_zero _ (fun p => sgn ((F.getD d []).getD p 0) *
        X ((F.getD d []).getD p 0 / 2)) hsum p1 (Finset.mem_range.mpr hp1)
        (mul_ne_zero (sgn_ne _) hX1)
    refine ⟨q1, Finset.mem_range.mp hq1, q2, Finset.mem_range.mp hq2, ?_⟩
    rw [(val_sign A X hA _).1 hpos, (val_sign A X hA _).2 hneg]
    simp
  · push_neg at ht
    have hdc : d ≠ c0 := by
      rintro rfl
      have := ht p0 hp0
      rw [hv0, hXg] at this
      exact hi0 this
    refine (nae_congr (fun p hp => ?_)).mpr (hB d hd hdc)
    simp only [A]
    rw [if_neg (not_not.mpr (ht p hp))]


/-! ### Literal maps and lists -/

def img (f : ℕ → ℕ) (l : ℕ) : ℕ := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def sb (x z e l : ℕ) : ℕ := if l / 2 = x then 2 * z + (l % 2 + e) % 2 else l

theorem map_len {L1 L2 : List ℕ} {f g : ℕ → ℕ} (h : L1.map f = L2.map g) :
    L1.length = L2.length := by
  simpa using congrArg List.length h

theorem map_pt {L1 L2 : List ℕ} {f g : ℕ → ℕ} (h : L1.map f = L2.map g) {p : ℕ}
    (hp : p < L1.length) : f (L1.getD p 0) = g (L2.getD p 0) := by
  have hlen : L1.length = L2.length := map_len h
  have hp2 : p < L2.length := hlen ▸ hp
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp2]
  have := congrArg (fun L => L[p]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp2] using this

theorem list_ext_getD {L1 L2 : List ℕ} (h : L1.length = L2.length)
    (hp : ∀ p, p < L1.length → L1.getD p 0 = L2.getD p 0) : L1 = L2 := by
  apply List.ext_getElem h
  intro p h1 h2
  have := hp p h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem map_getD (L : List ℕ) (f : ℕ → ℕ) {p : ℕ} (hp : p < L.length) :
    (L.map f).getD p 0 = f (L.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    List.getD_eq_getElem _ _ hp]

theorem bit_add (a b : ℕ) : ((a + b) % 2 == 1) = ((a % 2 == 1) != (b % 2 == 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [Nat.add_mod, h1, h2]

theorem bool4 : ∀ α E Lb S : Bool, ((α != E) != Lb) = ((α != S) != ((Lb != E) != S)) := by
  decide

theorem bool3 : ∀ β Lb S : Bool, (β != Lb) = ((β != S) != (Lb != S)) := by
  decide

theorem flip01 : ∀ α β : Bool, α ≠ (β != (0 % 2 == 1)) → α = (β != (1 % 2 == 1)) := by
  decide

theorem flip10 : ∀ α β : Bool, α ≠ (β != (1 % 2 == 1)) → α = β := by
  decide

theorem notb : ∀ α β : Bool, ¬ α = β → (!α) = β := by
  decide

theorem eq01 : ∀ α β : Bool, α = β → α = (β != (0 % 2 == 1)) := by
  decide

theorem ne01 : ∀ α β : Bool, ¬ α = β → α = (β != (1 % 2 == 1)) := by
  decide

theorem classify {x z e u l L : ℕ} {fe : ℕ → ℕ} (hxz : x ≠ z) (h : img fe l = sb x z e L)
    (hone : fe (l / 2) / 2 = z → l / 2 = u) (hfu : fe u / 2 = z) :
    (L / 2 = x → l / 2 = u ∧
      (l % 2 == 1) = (((L % 2 == 1) != (e % 2 == 1)) != (fe u % 2 == 1))) ∧
    (L / 2 = z → l / 2 = u ∧ (l % 2 == 1) = ((L % 2 == 1) != (fe u % 2 == 1))) ∧
    (L / 2 ≠ x → L / 2 ≠ z → l / 2 ≠ u ∧ img fe l = L) := by
  have h' := h
  simp only [img, sb] at h'
  refine ⟨fun hx => ?_, fun hz => ?_, fun hx hz => ?_⟩
  · rw [if_pos hx] at h'
    have hu : l / 2 = u := hone (by omega)
    refine ⟨hu, ?_⟩
    rw [hu] at h'
    have : l % 2 = (L % 2 + e + fe u % 2) % 2 := by omega
    rw [this, bit_add, bit_add]
    simp only [Nat.mod_mod]
  · have hx : L / 2 ≠ x := fun e => hxz (e ▸ hz)
    rw [if_neg hx] at h'
    have hu : l / 2 = u := hone (by omega)
    refine ⟨hu, ?_⟩
    rw [hu] at h'
    have : l % 2 = (L % 2 + fe u % 2) % 2 := by omega
    rw [this, bit_add]
    simp only [Nat.mod_mod]
  · have h2 : img fe l = L := by rw [h]; unfold sb; rw [if_neg hx]
    refine ⟨fun hu => ?_, h2⟩
    rw [if_neg hx, hu, hfu] at h'
    omega

/-! ### One side of the glued list -/

def newlit (x z a b o l L : ℕ) : ℕ :=
  if L / 2 = x then 2 * a + L % 2 else if L / 2 = z then 2 * b + L % 2 else l + 2 * o

def side (Cl C : List (List ℕ)) (D : ℕ → ℕ) (x z a b o : ℕ) : List (List ℕ) :=
  (List.range C.length).map (fun c => (List.range (C.getD c []).length).map
     (fun p => newlit x z a b o ((C.getD c []).getD p 0) ((Cl.getD (D c) []).getD p 0)))

section sidebasic
variable {Cl C : List (List ℕ)} {D : ℕ → ℕ} {x z a b o : ℕ}

theorem side_length : (side Cl C D x z a b o).length = C.length := by simp [side]

theorem side_getD {c : ℕ} (hc : c < C.length) : (side Cl C D x z a b o).getD c [] =
    (List.range (C.getD c []).length).map
     (fun p => newlit x z a b o ((C.getD c []).getD p 0) ((Cl.getD (D c) []).getD p 0)) := by
  simp [side, List.getD_eq_getElem?_getD, hc]

theorem side_len {c : ℕ} (hc : c < C.length) :
    ((side Cl C D x z a b o).getD c []).length = (C.getD c []).length := by
  rw [side_getD hc]; simp

theorem side_lit {c p : ℕ} (hc : c < C.length) (hp : p < (C.getD c []).length) :
    ((side Cl C D x z a b o).getD c []).getD p 0 =
      newlit x z a b o ((C.getD c []).getD p 0) ((Cl.getD (D c) []).getD p 0) := by
  have hp' : p < ((side Cl C D x z a b o).getD c []).length := by rw [side_len hc]; exact hp
  rw [List.getD_eq_getElem _ _ hp']
  simp only [side_getD hc, List.getElem_map, List.getElem_range]

end sidebasic

structure SideH (Cl C : List (List ℕ)) (D fe : ℕ → ℕ) (x z e u : ℕ) : Prop where
  xz : x ≠ z
  vars : ∀ c, c < C.length → ∀ p, p < (C.getD c []).length →
    (C.getD c []).getD p 0 / 2 < C.length
  one : ∀ v, v < C.length → fe v / 2 = z → v = u
  hu : fe u / 2 = z
  dlt : ∀ c, c < C.length → D c < Cl.length
  deq : ∀ c, c < C.length → (C.getD c []).map (img fe) = (Cl.getD (D c) []).map (sb x z e)

def pull (u o s b : ℕ) (A : ℕ → Bool) (v : ℕ) : Bool :=
  if v = u then (A b != (s % 2 == 1)) else A (v + o)

theorem pull_u (u o s b : ℕ) (A : ℕ → Bool) : pull u o s b A u = (A b != (s % 2 == 1)) := by
  simp [pull]

theorem pull_ne {u o s b v : ℕ} (A : ℕ → Bool) (h : v ≠ u) : pull u o s b A v = A (v + o) := by
  simp [pull, h]

section sidelemmas
variable {Cl C : List (List ℕ)} {D fe : ℕ → ℕ} {x z e u a b o : ℕ}

theorem side_val (H : SideH Cl C D fe x z e u) (A : ℕ → Bool)
    (hab : A a = (A b != (e % 2 == 1))) {c p : ℕ} (hc : c < C.length)
    (hp : p < (C.getD c []).length) :
    val A (newlit x z a b o ((C.getD c []).getD p 0) ((Cl.getD (D c) []).getD p 0)) =
      val (pull u o (fe u) b A) ((C.getD c []).getD p 0) := by
  obtain ⟨k1, k2, k3⟩ := classify H.xz (map_pt (H.deq c hc) hp)
    (fun h => H.one _ (H.vars c hc p hp) h) H.hu
  generalize (C.getD c []).getD p 0 = l at k1 k2 k3 ⊢
  generalize (Cl.getD (D c) []).getD p 0 = L at k1 k2 k3 ⊢
  unfold newlit
  by_cases hx : L / 2 = x
  · obtain ⟨hu, hs⟩ := k1 hx
    rw [if_pos hx]
    simp only [val]
    rw [hu, pull_u, hs, show (2 * a + L % 2) / 2 = a by omega,
      show (2 * a + L % 2) % 2 = L % 2 by omega, hab]
    exact bool4 _ _ _ _
  · rw [if_neg hx]
    by_cases hz : L / 2 = z
    · obtain ⟨hu, hs⟩ := k2 hz
      rw [if_pos hz]
      simp only [val]
      rw [hu, pull_u, hs, show (2 * b + L % 2) / 2 = b by omega,
        show (2 * b + L % 2) % 2 = L % 2 by omega]
      exact bool3 _ _ _
    · obtain ⟨hu, -⟩ := k3 hx hz
      rw [if_neg hz]
      simp only [val]
      rw [pull_ne A hu, show (l + 2 * o) / 2 = l / 2 + o by omega,
        show (l + 2 * o) % 2 = l % 2 by omega]

theorem side_nae (H : SideH Cl C D fe x z e u) (A : ℕ → Bool)
    (hab : A a = (A b != (e % 2 == 1))) {c : ℕ} (hc : c < C.length) :
    nae (side Cl C D x z a b o) A c ↔ nae C (pull u o (fe u) b A) c :=
  nae_transfer (side_len hc) (fun p hp => by rw [side_lit hc hp]; exact side_val H A hab hc hp)

theorem side_var (H : SideH Cl C D fe x z e u) {c p : ℕ} (hc : c < C.length)
    (hp : p < (C.getD c []).length) :
    ((side Cl C D x z a b o).getD c []).getD p 0 / 2 = a ∨
    ((side Cl C D x z a b o).getD c []).getD p 0 / 2 = b ∨
    (∃ v, v < C.length ∧ v ≠ u ∧ ((side Cl C D x z a b o).getD c []).getD p 0 / 2 = v + o) := by
  rw [side_lit hc hp]
  obtain ⟨k1, k2, k3⟩ := classify H.xz (map_pt (H.deq c hc) hp)
    (fun h => H.one _ (H.vars c hc p hp) h) H.hu
  have hv := H.vars c hc p hp
  generalize (C.getD c []).getD p 0 = l at k1 k2 k3 hv ⊢
  generalize (Cl.getD (D c) []).getD p 0 = L at k1 k2 k3 ⊢
  unfold newlit
  split_ifs with hx hz
  · left; omega
  · right; left; omega
  · right; right; exact ⟨l / 2, hv, (k3 hx hz).1, by omega⟩

theorem side_congr (H : SideH Cl C D fe x z e u) {A A' : ℕ → Bool} (ha : A a = A' a)
    (hb : A b = A' b) (ho : ∀ v, v < C.length → v ≠ u → A (v + o) = A' (v + o))
    {c : ℕ} (hc : c < C.length) :
    nae (side Cl C D x z a b o) A c ↔ nae (side Cl C D x z a b o) A' c := by
  apply nae_congr
  intro p hp
  rw [side_len hc] at hp
  rcases side_var (a := a) (b := b) (o := o) H hc hp with h | h | ⟨v, hv, hvu, h⟩
  · rw [h, ha]
  · rw [h, hb]
  · rw [h, ho v hv hvu]

theorem side_onto (H : SideH Cl C D fe x z e u) {f : ℕ → ℕ} (ha : f a = 2 * x)
    (hb : f b = 2 * z) (ho : ∀ v, v < C.length → v ≠ u → f (v + o) = fe v)
    {c : ℕ} (hc : c < C.length) :
    ((side Cl C D x z a b o).getD c []).map (img f) = Cl.getD (D c) [] := by
  have hlen : (C.getD c []).length = (Cl.getD (D c) []).length := map_len (H.deq c hc)
  refine list_ext_getD (by rw [List.length_map, side_len hc, hlen]) ?_
  intro p hp
  rw [List.length_map, side_len hc] at hp
  have hp' : p < ((side Cl C D x z a b o).getD c []).length := by rw [side_len hc]; exact hp
  rw [map_getD _ _ hp', side_lit hc hp]
  obtain ⟨k1, k2, k3⟩ := classify H.xz (map_pt (H.deq c hc) hp)
    (fun h => H.one _ (H.vars c hc p hp) h) H.hu
  have hv := H.vars c hc p hp
  generalize (C.getD c []).getD p 0 = l at k1 k2 k3 hv ⊢
  generalize (Cl.getD (D c) []).getD p 0 = L at k1 k2 k3 ⊢
  unfold newlit
  split_ifs with hx hz
  · simp only [img]
    rw [show (2 * a + L % 2) / 2 = a by omega, ha]
    omega
  · simp only [img]
    rw [show (2 * b + L % 2) / 2 = b by omega, hb]
    omega
  · obtain ⟨hu, himg⟩ := k3 hx hz
    rw [← himg]
    simp only [img]
    rw [show (l + 2 * o) / 2 = l / 2 + o by omega, ho _ hv hu,
      show (l + 2 * o) % 2 = l % 2 by omega]

theorem side_occ_var (H : SideH Cl C D fe x z e u)
    (hocc : ∀ v, v < C.length → ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (C.getD c []).getD p 0 / 2 = v) {i : ℕ} (hi : i < C.length) (hiu : i ≠ u) :
    ∃ c, c < C.length ∧ ∃ p, p < ((side Cl C D x z a b o).getD c []).length ∧
      ((side Cl C D x z a b o).getD c []).getD p 0 / 2 = i + o := by
  obtain ⟨c, hc, p, hp, hpi⟩ := hocc i hi
  refine ⟨c, hc, p, by rw [side_len hc]; exact hp, ?_⟩
  rw [side_lit hc hp]
  obtain ⟨k1, k2, k3⟩ := classify H.xz (map_pt (H.deq c hc) hp)
    (fun h => H.one _ (H.vars c hc p hp) h) H.hu
  generalize (C.getD c []).getD p 0 = l at k1 k2 k3 hpi ⊢
  generalize (Cl.getD (D c) []).getD p 0 = L at k1 k2 k3 ⊢
  unfold newlit
  split_ifs with hx hz
  · exact absurd ((k1 hx).1.symm.trans hpi) (Ne.symm hiu)
  · exact absurd ((k2 hz).1.symm.trans hpi) (Ne.symm hiu)
  · omega

theorem side_occ_a (H : SideH Cl C D fe x z e u)
    (hX : ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = x) :
    ∃ c, c < C.length ∧ ∃ p, p < ((side Cl C D x z a b o).getD c []).length ∧
      ((side Cl C D x z a b o).getD c []).getD p 0 / 2 = a := by
  obtain ⟨c, hc, p, hp, hx⟩ := hX
  refine ⟨c, hc, p, by rw [side_len hc]; exact hp, ?_⟩
  rw [side_lit hc hp]
  unfold newlit
  rw [if_pos hx]
  omega

theorem side_occ_b (H : SideH Cl C D fe x z e u)
    (hZ : ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = z) :
    ∃ c, c < C.length ∧ ∃ p, p < ((side Cl C D x z a b o).getD c []).length ∧
      ((side Cl C D x z a b o).getD c []).getD p 0 / 2 = b := by
  obtain ⟨c, hc, p, hp, hz⟩ := hZ
  refine ⟨c, hc, p, by rw [side_len hc]; exact hp, ?_⟩
  rw [side_lit hc hp]
  unfold newlit
  rw [if_neg (fun h => H.xz (h.symm.trans hz)), if_pos hz]
  omega

def liftA (a b o u s e : ℕ) (B : ℕ → Bool) (w : ℕ) : Bool :=
  if w = b then (B u != (s % 2 == 1)) else
    if w = a then ((B u != (s % 2 == 1)) != (e % 2 == 1)) else B (w - o)

theorem side_lift (H : SideH Cl C D fe x z e u) (hab : a ≠ b)
    (hsep : ∀ v, v < C.length → v ≠ u → v + o ≠ a ∧ v + o ≠ b) (B : ℕ → Bool)
    {c : ℕ} (hc : c < C.length) :
    nae (side Cl C D x z a b o) (liftA a b o u (fe u) e B) c ↔ nae C B c := by
  have hab' : liftA a b o u (fe u) e B a =
      (liftA a b o u (fe u) e B b != (e % 2 == 1)) := by
    simp [liftA, hab]
  rw [side_nae H _ hab' hc]
  apply nae_congr
  intro p hp
  have hv := H.vars c hc p hp
  generalize (C.getD c []).getD p 0 / 2 = w at hv ⊢
  by_cases hw : w = u
  · subst hw
    rw [pull_u]
    simp only [liftA, if_true]
    cases B w <;> cases (fe w % 2 == 1) <;> rfl
  · rw [pull_ne _ hw]
    have := hsep w hv hw
    simp [liftA, this.1, this.2]

theorem side_flip (H : SideH Cl C D fe x z e u) (huC : u < C.length)
    (hocc : ∀ v, v < C.length → ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (C.getD c []).getD p 0 / 2 = v)
    (hab : a ≠ b) (hsep : ∀ v, v < C.length → v ≠ u → v + o ≠ a ∧ v + o ≠ b)
    (hX : ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = x)
    (hZ : ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = z)
    (hbad : ¬ ∃ B : ℕ → Bool, ∀ c, c < C.length → nae C B c)
    (hmin : ∀ c, c < C.length → ∃ B : ℕ → Bool, ∀ d, d < C.length → d ≠ c → nae C B d) :
    ∃ A : ℕ → Bool, A a ≠ (A b != (e % 2 == 1)) ∧
      ∀ c, c < C.length → nae (side Cl C D x z a b o) A c := by
  have key : ∀ i, i < C.length + 1 →
      (fun w => if w = a then C.length else if w = b then u else w - o)
        ((fun i => if i = C.length then a else if i = u then b else i + o) i) = i := by
    intro i hi
    simp only
    by_cases h1 : i = C.length
    · rw [if_pos h1, if_pos rfl, h1]
    · by_cases h2 : i = u
      · rw [if_neg h1, if_pos h2, if_neg (Ne.symm hab), if_pos rfl, h2]
      · have := hsep i (by omega) h2
        rw [if_neg h1, if_neg h2, if_neg this.1, if_neg this.2]
        omega
  obtain ⟨A, hA⟩ := deficiency (side Cl C D x z a b o) (C.length + 1)
    (fun i => if i = C.length then a else if i = u then b else i + o)
    (fun i j hi hj hij => (key i hi).symm.trans ((congrArg
      (fun w => if w = a then C.length else if w = b then u else w - o) hij).trans (key j hj)))
    (fun i hi => by
      rw [side_length]
      split_ifs with h1 h2
      · exact side_occ_a H hX
      · exact side_occ_b H hZ
      · exact side_occ_var H hocc (by omega) h2)
    (by rw [side_length]; omega)
    (fun c hc => by
      rw [side_length] at hc
      obtain ⟨B, hB⟩ := hmin c hc
      refine ⟨liftA a b o u (fe u) e B, fun d hd hdc => ?_⟩
      rw [side_length] at hd
      exact (side_lift H hab hsep B hd).mpr (hB d hd hdc))
  refine ⟨A, fun h => hbad ⟨_, fun c hc => (side_nae H A h hc).mp
    (hA c (by rw [side_length]; exact hc))⟩, fun c hc => hA c (by rw [side_length]; exact hc)⟩

end sidelemmas

/-! ### Easy cases -/

theorem easyX {Cl C : List (List ℕ)} {D fe : ℕ → ℕ} {x z e : ℕ}
    (dlt : ∀ c, c < C.length → D c < Cl.length)
    (deq : ∀ c, c < C.length → (C.getD c []).map (img fe) = (Cl.getD (D c) []).map (sb x z e))
    (hX : ¬ ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = x) :
    ∀ c, c < C.length → ∃ d, d < Cl.length ∧ (C.getD c []).map (img fe) = Cl.getD d [] := by
  intro c hc
  refine ⟨D c, dlt c hc, ?_⟩
  have hlen := map_len (deq c hc)
  rw [deq c hc]
  refine list_ext_getD (by simp) ?_
  intro p hp
  rw [List.length_map] at hp
  rw [map_getD _ _ hp]
  unfold sb
  rw [if_neg]
  intro h
  exact hX ⟨c, hc, p, by rw [hlen]; exact hp, h⟩

theorem easyZ {Cl C : List (List ℕ)} {D fe : ℕ → ℕ} {x z e : ℕ} (hxz : x ≠ z)
    (dlt : ∀ c, c < C.length → D c < Cl.length)
    (deq : ∀ c, c < C.length → (C.getD c []).map (img fe) = (Cl.getD (D c) []).map (sb x z e))
    (hZ : ¬ ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = z) :
    (∀ c, c < C.length → ∃ d, d < Cl.length ∧ (C.getD c []).map
      (img (fun w => if fe w / 2 = z then 2 * x + (fe w % 2 + e) % 2 else fe w)) =
        Cl.getD d []) ∧
    ∀ w, (fun w => if fe w / 2 = z then 2 * x + (fe w % 2 + e) % 2 else fe w) w / 2 ≠ z := by
  refine ⟨fun c hc => ⟨D c, dlt c hc, ?_⟩, fun w => ?_⟩
  · have hlen := map_len (deq c hc)
    refine list_ext_getD (by rw [List.length_map, hlen]) ?_
    intro p hp
    rw [List.length_map] at hp
    rw [map_getD _ _ hp]
    have h := map_pt (deq c hc) hp
    have hz : (Cl.getD (D c) []).getD p 0 / 2 ≠ z := fun h' => hZ ⟨c, hc, p, hp, h'⟩
    generalize (C.getD c []).getD p 0 = l at h hz ⊢
    generalize (Cl.getD (D c) []).getD p 0 = L at h hz ⊢
    simp only [img, sb] at h ⊢
    by_cases hx : L / 2 = x
    · rw [if_pos hx] at h
      have hk : fe (l / 2) / 2 = z := by omega
      rw [if_pos hk]
      omega
    · rw [if_neg hx] at h
      have hk : fe (l / 2) / 2 ≠ z := by omega
      rw [if_neg hk]
      exact h
  · show (if fe w / 2 = z then 2 * x + (fe w % 2 + e) % 2 else fe w) / 2 ≠ z
    split_ifs with h
    · omega
    · exact h

theorem get_u {Cl C : List (List ℕ)} {D fe : ℕ → ℕ} {x z e : ℕ}
    (vars : ∀ c, c < C.length → ∀ p, p < (C.getD c []).length →
      (C.getD c []).getD p 0 / 2 < C.length)
    (deq : ∀ c, c < C.length → (C.getD c []).map (img fe) = (Cl.getD (D c) []).map (sb x z e))
    (hX : ∃ c, c < C.length ∧ ∃ p, p < (C.getD c []).length ∧
      (Cl.getD (D c) []).getD p 0 / 2 = x) :
    ∃ u, u < C.length ∧ fe u / 2 = z := by
  obtain ⟨c, hc, p, hp, hx⟩ := hX
  have h := map_pt (deq c hc) hp
  refine ⟨(C.getD c []).getD p 0 / 2, vars c hc p hp, ?_⟩
  generalize (C.getD c []).getD p 0 = l at h ⊢
  generalize (Cl.getD (D c) []).getD p 0 = L at h hx ⊢
  simp only [img, sb] at h
  rw [if_pos hx] at h
  omega

/-! ### Gluing -/

def Sq (F : List (List ℕ)) : Prop :=
  (∀ c, c < F.length → ∀ p, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v, v < F.length → ∃ c, c < F.length ∧ ∃ p, p < (F.getD c []).length ∧
    (F.getD c []).getD p 0 / 2 = v)

def Bad (F : List (List ℕ)) : Prop := ¬ ∃ A : ℕ → Bool, ∀ c, c < F.length → nae F A c

def Minl (F : List (List ℕ)) : Prop :=
  ∀ c, c < F.length → ∃ A : ℕ → Bool, ∀ d, d < F.length → d ≠ c → nae F A d

def Onto (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c, c < Cp.length → ∃ d, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []

def One (z : ℕ) (Cp : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ u v, u < Cp.length → v < Cp.length → f u / 2 = z → f v / 2 = z → u = v

theorem nae_app_left {F G : List (List ℕ)} {A : ℕ → Bool} {c : ℕ} (hc : c < F.length) :
    nae (F ++ G) A c ↔ nae F A c := by
  unfold nae
  rw [List.getD_append _ _ _ _ hc]

theorem nae_app_right {F G : List (List ℕ)} {A : ℕ → Bool} {c k : ℕ} (hk : k = F.length + c) :
    nae (F ++ G) A k ↔ nae G A c := by
  subst hk
  unfold nae
  rw [List.getD_append_right F G [] (F.length + c) (by omega), Nat.add_sub_cancel_left]

theorem occ_left {F G : List (List ℕ)} {w n : ℕ} (hn : F.length = n)
    (h : ∃ c, c < n ∧ ∃ p, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = w) :
    ∃ c, c < (F ++ G).length ∧ ∃ p, p < ((F ++ G).getD c []).length ∧
      ((F ++ G).getD c []).getD p 0 / 2 = w := by
  obtain ⟨c, hc, p, hp, h⟩ := h
  subst hn
  refine ⟨c, by rw [List.length_append]; omega, p, ?_⟩
  rw [List.getD_append _ _ _ _ hc]
  exact ⟨hp, h⟩

theorem occ_right {F G : List (List ℕ)} {w n : ℕ} (hn : G.length = n)
    (h : ∃ c, c < n ∧ ∃ p, p < (G.getD c []).length ∧ (G.getD c []).getD p 0 / 2 = w) :
    ∃ c, c < (F ++ G).length ∧ ∃ p, p < ((F ++ G).getD c []).length ∧
      ((F ++ G).getD c []).getD p 0 / 2 = w := by
  obtain ⟨c, hc, p, hp, h⟩ := h
  subst hn
  refine ⟨F.length + c, by rw [List.length_append]; omega, p, ?_⟩
  rw [List.getD_append_right F G [] (F.length + c) (by omega), Nat.add_sub_cancel_left]
  exact ⟨hp, h⟩

def glueF (n0 u0 u1 x z : ℕ) (f0 f1 : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w = u0 then 2 * x else if w = n0 + u1 then 2 * z else if w < n0 then f0 w else f1 (w - n0)

def comb0 (n0 u0 b : ℕ) (A1 B : ℕ → Bool) (w : ℕ) : Bool :=
  if w < n0 then (if w = u0 then A1 b else B w) else A1 w

def comb1 (n0 b : ℕ) (A0 B : ℕ → Bool) (w : ℕ) : Bool :=
  if w < n0 then A0 w else if w = b then A0 b else B (w - n0)

theorem main_case (Cl C0 C1 : List (List ℕ)) (D0 D1 f0 f1 : ℕ → ℕ) (x z u0 u1 : ℕ)
    (H0 : SideH Cl C0 D0 f0 x z 0 u0) (H1 : SideH Cl C1 D1 f1 x z 1 u1)
    (hu0 : u0 < C0.length) (hu1 : u1 < C1.length)
    (occ0 : ∀ v, v < C0.length → ∃ c, c < C0.length ∧ ∃ p, p < (C0.getD c []).length ∧
      (C0.getD c []).getD p 0 / 2 = v)
    (occ1 : ∀ v, v < C1.length → ∃ c, c < C1.length ∧ ∃ p, p < (C1.getD c []).length ∧
      (C1.getD c []).getD p 0 / 2 = v)
    (bad0 : Bad C0) (min0 : Minl C0) (bad1 : Bad C1) (min1 : Minl C1)
    (X0 : ∃ c, c < C0.length ∧ ∃ p, p < (C0.getD c []).length ∧
      (Cl.getD (D0 c) []).getD p 0 / 2 = x)
    (Z0 : ∃ c, c < C0.length ∧ ∃ p, p < (C0.getD c []).length ∧
      (Cl.getD (D0 c) []).getD p 0 / 2 = z)
    (X1 : ∃ c, c < C1.length ∧ ∃ p, p < (C1.getD c []).length ∧
      (Cl.getD (D1 c) []).getD p 0 / 2 = x)
    (Z1 : ∃ c, c < C1.length ∧ ∃ p, p < (C1.getD c []).length ∧
      (Cl.getD (D1 c) []).getD p 0 / 2 = z) :
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), (Sq Cp ∧ Bad Cp ∧ Minl Cp ∧ Onto Cp Cl f) ∧
      One z Cp f ∧ Cp.length ≤ C0.length + C1.length := by
  have hab : u0 ≠ C0.length + u1 := by omega
  have sep0 : ∀ v, v < C0.length → v ≠ u0 → v + 0 ≠ u0 ∧ v + 0 ≠ C0.length + u1 :=
    fun v hv hvu => ⟨by omega, by omega⟩
  have sep1 : ∀ v, v < C1.length → v ≠ u1 →
      v + C0.length ≠ u0 ∧ v + C0.length ≠ C0.length + u1 :=
    fun v hv hvu => ⟨by omega, by omega⟩
  obtain ⟨A0, hA0ne, hA0⟩ := side_flip (o := 0) H0 hu0 occ0 hab sep0 X0 Z0 bad0 min0
  obtain ⟨A1, hA1ne, hA1⟩ := side_flip (o := C0.length) H1 hu1 occ1 hab sep1 X1 Z1 bad1 min1
  have L0 : (side Cl C0 D0 x z u0 (C0.length + u1) 0).length = C0.length := side_length
  have L1 : (side Cl C1 D1 x z u0 (C0.length + u1) C0.length).length = C1.length := side_length
  have fa : glueF C0.length u0 u1 x z f0 f1 u0 = 2 * x := by simp [glueF]
  have fb : glueF C0.length u0 u1 x z f0 f1 (C0.length + u1) = 2 * z := by
    simp [glueF, hab.symm]
  have flo : ∀ w, w ≠ u0 → w ≠ C0.length + u1 → w < C0.length →
      glueF C0.length u0 u1 x z f0 f1 w = f0 w := by
    intro w h1 h2 h3; simp [glueF, h1, h2, h3]
  have fhi : ∀ w, w ≠ u0 → w ≠ C0.length + u1 → ¬ w < C0.length →
      glueF C0.length u0 u1 x z f0 f1 w = f1 (w - C0.length) := by
    intro w h1 h2 h3; simp [glueF, h1, h2, h3]
  refine ⟨side Cl C0 D0 x z u0 (C0.length + u1) 0 ++
      side Cl C1 D1 x z u0 (C0.length + u1) C0.length,
    glueF C0.length u0 u1 x z f0 f1, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- every variable is in range
    intro c hc p hp
    rw [List.length_append, L0, L1] at hc ⊢
    by_cases hc0 : c < C0.length
    · rw [List.getD_append _ _ _ _ (by rw [L0]; exact hc0)] at hp ⊢
      rw [side_len hc0] at hp
      rcases side_var (a := u0) (b := C0.length + u1) (o := 0) H0 hc0 hp with
        h | h | ⟨v, hv, -, h⟩ <;> rw [h] <;> omega
    · obtain ⟨c', rfl⟩ : ∃ c', c = C0.length + c' := ⟨c - C0.length, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by rw [L0]; omega), L0, Nat.add_sub_cancel_left]
        at hp ⊢
      rw [side_len (by omega)] at hp
      rcases side_var (a := u0) (b := C0.length + u1) (o := C0.length) H1 (by omega) hp with
        h | h | ⟨v, hv, -, h⟩ <;> rw [h] <;> omega
  · -- every variable occurs
    intro w hw
    rw [List.length_append, L0, L1] at hw
    by_cases hw0 : w < C0.length
    · by_cases hwu : w = u0
      · rw [hwu]
        exact occ_left L0 (side_occ_a (a := u0) (b := C0.length + u1) (o := 0) H0 X0)
      · obtain ⟨c, hc, p, hp, h⟩ :=
          side_occ_var (a := u0) (b := C0.length + u1) (o := 0) H0 occ0 hw0 hwu
        exact occ_left L0 ⟨c, hc, p, hp, h.trans (Nat.add_zero w)⟩
    · obtain ⟨w', rfl⟩ : ∃ w', w = C0.length + w' := ⟨w - C0.length, by omega⟩
      by_cases hwu : w' = u1
      · rw [hwu]
        exact occ_left L0 (side_occ_b (a := u0) (b := C0.length + u1) (o := 0) H0 Z0)
      · have hw1 : w' < C1.length := by omega
        obtain ⟨c, hc, p, hp, h⟩ :=
          side_occ_var (a := u0) (b := C0.length + u1) (o := C0.length) H1 occ1 hw1 hwu
        exact occ_right L1 ⟨c, hc, p, hp, h.trans (Nat.add_comm _ _)⟩
  · -- not satisfiable
    rintro ⟨A, hA⟩
    rw [List.length_append, L0, L1] at hA
    by_cases h : A u0 = A (C0.length + u1)
    · apply bad0
      refine ⟨_, fun c hc => (side_nae (o := 0) H0 A (eq01 _ _ h) hc).mp ?_⟩
      exact (nae_app_left (by rw [L0]; exact hc)).mp (hA c (by omega))
    · apply bad1
      refine ⟨_, fun c hc => (side_nae (o := C0.length) H1 A (ne01 _ _ h) hc).mp ?_⟩
      exact (nae_app_right (by rw [L0])).mp (hA (C0.length + c) (by omega))
  · -- dropping any clause gives a satisfiable list
    intro c hc
    rw [List.length_append, L0, L1] at hc
    by_cases hc0 : c < C0.length
    · obtain ⟨B, hB⟩ := min0 c hc0
      obtain ⟨B', hB'u, hB'⟩ : ∃ B' : ℕ → Bool,
          B' u0 = (A1 (C0.length + u1) != (f0 u0 % 2 == 1)) ∧
          ∀ d, d < C0.length → d ≠ c → nae C0 B' d := by
        by_cases hq : B u0 = (A1 (C0.length + u1) != (f0 u0 % 2 == 1))
        · exact ⟨B, hq, hB⟩
        · refine ⟨fun v => !B v, ?_, fun d hd hdc => nae_compl.mpr (hB d hd hdc)⟩
          exact notb _ _ hq
      have c_u0 : comb0 C0.length u0 (C0.length + u1) A1 B' u0 = A1 (C0.length + u1) := by
        simp [comb0, hu0]
      have c_b : comb0 C0.length u0 (C0.length + u1) A1 B' (C0.length + u1) =
          A1 (C0.length + u1) := by
        simp [comb0]
      have c_lo : ∀ w, w < C0.length → w ≠ u0 →
          comb0 C0.length u0 (C0.length + u1) A1 B' w = B' w := by
        intro w h1 h2; simp [comb0, h1, h2]
      have c_hi : ∀ w, ¬ w < C0.length → comb0 C0.length u0 (C0.length + u1) A1 B' w = A1 w := by
        intro w h1; simp [comb0, h1]
      have hA1eq : A1 u0 = A1 (C0.length + u1) := flip10 _ _ hA1ne
      refine ⟨comb0 C0.length u0 (C0.length + u1) A1 B', fun d hd hdc => ?_⟩
      rw [List.length_append, L0, L1] at hd
      by_cases hd0 : d < C0.length
      · apply (nae_app_left (by rw [L0]; exact hd0)).mpr
        have hab0 : comb0 C0.length u0 (C0.length + u1) A1 B' u0 =
            (comb0 C0.length u0 (C0.length + u1) A1 B' (C0.length + u1) != (0 % 2 == 1)) := by
          rw [c_u0, c_b]; exact eq01 _ _ rfl
        apply (side_nae (o := 0) H0 _ hab0 hd0).mpr
        refine (nae_congr (fun p hp => ?_)).mp (hB' d hd0 hdc)
        have hv := H0.vars d hd0 p hp
        generalize (C0.getD d []).getD p 0 / 2 = w at hv ⊢
        by_cases hw : w = u0
        · subst hw
          rw [pull_u, c_b, hB'u]
        · rw [pull_ne _ hw, Nat.add_zero, c_lo w hv hw]
      · obtain ⟨d', rfl⟩ : ∃ d', d = C0.length + d' := ⟨d - C0.length, by omega⟩
        apply (nae_app_right (by rw [L0])).mpr
        refine (side_congr (o := C0.length) H1 ?_ ?_ ?_ (by omega)).mpr (hA1 d' (by omega))
        · rw [c_u0, hA1eq]
        · rw [c_b]
        · intro v hv hvu
          rw [c_hi _ (by omega)]
    · obtain ⟨c', rfl⟩ : ∃ c', c = C0.length + c' := ⟨c - C0.length, by omega⟩
      obtain ⟨B, hB⟩ := min1 c' (by omega)
      obtain ⟨B', hB'u, hB'⟩ : ∃ B' : ℕ → Bool,
          B' u1 = (A0 (C0.length + u1) != (f1 u1 % 2 == 1)) ∧
          ∀ d, d < C1.length → d ≠ c' → nae C1 B' d := by
        by_cases hq : B u1 = (A0 (C0.length + u1) != (f1 u1 % 2 == 1))
        · exact ⟨B, hq, hB⟩
        · refine ⟨fun v => !B v, ?_, fun d hd hdc => nae_compl.mpr (hB d hd hdc)⟩
          exact notb _ _ hq
      have c_lo : ∀ w, w < C0.length → comb1 C0.length (C0.length + u1) A0 B' w = A0 w := by
        intro w h1; simp [comb1, h1]
      have c_b : comb1 C0.length (C0.length + u1) A0 B' (C0.length + u1) =
          A0 (C0.length + u1) := by
        simp [comb1]
      have c_hi : ∀ v, v ≠ u1 →
          comb1 C0.length (C0.length + u1) A0 B' (v + C0.length) = B' v := by
        intro v h1
        have h2 : v + C0.length ≠ C0.length + u1 := by omega
        simp [comb1, h2]
      refine ⟨comb1 C0.length (C0.length + u1) A0 B', fun d hd hdc => ?_⟩
      rw [List.length_append, L0, L1] at hd
      by_cases hd0 : d < C0.length
      · apply (nae_app_left (by rw [L0]; exact hd0)).mpr
        refine (side_congr (o := 0) H0 ?_ ?_ ?_ hd0).mpr (hA0 d hd0)
        · exact c_lo _ hu0
        · exact c_b
        · intro v hv hvu
          exact c_lo _ (by omega)
      · obtain ⟨d', rfl⟩ : ∃ d', d = C0.length + d' := ⟨d - C0.length, by omega⟩
        have hd'c : d' ≠ c' := fun h => hdc (by rw [h])
        apply (nae_app_right (by rw [L0])).mpr
        have hab1 : comb1 C0.length (C0.length + u1) A0 B' u0 =
            (comb1 C0.length (C0.length + u1) A0 B' (C0.length + u1) != (1 % 2 == 1)) := by
          rw [c_lo _ hu0, c_b]; exact flip01 _ _ hA0ne
        apply (side_nae (o := C0.length) H1 _ hab1 (by omega)).mpr
        refine (nae_congr (fun p hp => ?_)).mp (hB' d' (by omega) hd'c)
        generalize (C1.getD d' []).getD p 0 / 2 = w
        by_cases hw : w = u1
        · subst hw
          rw [pull_u, c_b, hB'u]
        · rw [pull_ne _ hw, c_hi _ hw]
  · -- every clause maps onto a clause of Cl
    intro c hc
    rw [List.length_append, L0, L1] at hc
    by_cases hc0 : c < C0.length
    · refine ⟨D0 c, H0.dlt c hc0, ?_⟩
      rw [List.getD_append _ _ _ _ (by rw [L0]; exact hc0)]
      exact side_onto H0 fa fb (fun v hv hvu => by
        rw [Nat.add_zero, flo v hvu (by omega) hv]) hc0
    · obtain ⟨c', rfl⟩ : ∃ c', c = C0.length + c' := ⟨c - C0.length, by omega⟩
      refine ⟨D1 c', H1.dlt c' (by omega), ?_⟩
      rw [List.getD_append_right _ _ _ _ (by rw [L0]; omega), L0, Nat.add_sub_cancel_left]
      exact side_onto H1 fa fb (fun v hv hvu => by
        rw [fhi _ (by omega) (by omega) (by omega), Nat.add_sub_cancel]) (by omega)
  · -- only one variable maps to z
    intro v w hv hw hfv hfw
    rw [List.length_append, L0, L1] at hv hw
    have key : ∀ t, t < C0.length + C1.length → glueF C0.length u0 u1 x z f0 f1 t / 2 = z →
        t = C0.length + u1 := by
      intro t ht hft
      by_cases h1 : t = u0
      · rw [h1, fa] at hft
        exact absurd (by omega) H0.xz
      · by_cases h2 : t = C0.length + u1
        · exact h2
        · by_cases h3 : t < C0.length
          · rw [flo t h1 h2 h3] at hft
            exact absurd (H0.one t h3 hft) h1
          · rw [fhi t h1 h2 h3] at hft
            have := H1.one (t - C0.length) (by omega) hft
            omega
    rw [key v hv hfv, key w hw hfw]
  · rw [List.length_append, L0, L1]

theorem core (Cl C0 C1 : List (List ℕ)) (f0 f1 : ℕ → ℕ) (x z : ℕ) (hxz : x ≠ z)
    (sq0 : Sq C0) (bad0 : Bad C0) (min0 : Minl C0) (one0 : One z C0 f0)
    (h0 : ∀ c, c < C0.length → ∃ d, d < Cl.length ∧
      (C0.getD c []).map (img f0) = (Cl.getD d []).map (sb x z 0))
    (sq1 : Sq C1) (bad1 : Bad C1) (min1 : Minl C1) (one1 : One z C1 f1)
    (h1 : ∀ c, c < C1.length → ∃ d, d < Cl.length ∧
      (C1.getD c []).map (img f1) = (Cl.getD d []).map (sb x z 1)) :
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), (Sq Cp ∧ Bad Cp ∧ Minl Cp ∧ Onto Cp Cl f) ∧
      One z Cp f ∧ Cp.length ≤ C0.length + C1.length := by
  choose! D0 hD0lt hD0eq using h0
  choose! D1 hD1lt hD1eq using h1
  by_cases X0 : ∃ c, c < C0.length ∧ ∃ p, p < (C0.getD c []).length ∧
      (Cl.getD (D0 c) []).getD p 0 / 2 = x
  swap
  · exact ⟨C0, f0, ⟨sq0, bad0, min0, easyX hD0lt hD0eq X0⟩, one0, by omega⟩
  by_cases Z0 : ∃ c, c < C0.length ∧ ∃ p, p < (C0.getD c []).length ∧
      (Cl.getD (D0 c) []).getD p 0 / 2 = z
  swap
  · obtain ⟨hon, hnz⟩ := easyZ hxz hD0lt hD0eq Z0
    exact ⟨C0, _, ⟨sq0, bad0, min0, hon⟩, fun u _ _ _ hu _ => absurd hu (hnz u), by omega⟩
  by_cases X1 : ∃ c, c < C1.length ∧ ∃ p, p < (C1.getD c []).length ∧
      (Cl.getD (D1 c) []).getD p 0 / 2 = x
  swap
  · exact ⟨C1, f1, ⟨sq1, bad1, min1, easyX hD1lt hD1eq X1⟩, one1, by omega⟩
  by_cases Z1 : ∃ c, c < C1.length ∧ ∃ p, p < (C1.getD c []).length ∧
      (Cl.getD (D1 c) []).getD p 0 / 2 = z
  swap
  · obtain ⟨hon, hnz⟩ := easyZ hxz hD1lt hD1eq Z1
    exact ⟨C1, _, ⟨sq1, bad1, min1, hon⟩, fun u _ _ _ hu _ => absurd hu (hnz u), by omega⟩
  obtain ⟨u0, hu0, hfu0⟩ := get_u sq0.1 hD0eq X0
  obtain ⟨u1, hu1, hfu1⟩ := get_u sq1.1 hD1eq X1
  exact main_case Cl C0 C1 D0 D1 f0 f1 x z u0 u1
    ⟨hxz, sq0.1, fun v hv h => one0 v u0 hv hu0 h hfu0, hfu0, hD0lt, hD0eq⟩
    ⟨hxz, sq1.1, fun v hv h => one1 v u1 hv hu1 h hfu1, hfu1, hD1lt, hD1eq⟩
    hu0 hu1 sq0.2 sq1.2 bad0 min0 bad1 min1 X0 Z0 X1 Z1

end PEqualNP.Outside.L_lib_25826_aux

theorem PEqualNP.Outside.L_lib_25826 : ∀ (Cl C0 C1 : List (List ℕ)) (f0 f1 : ℕ → ℕ) (x z : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  let sb : ℕ → ℕ → ℕ := fun e l => if l / 2 = x then 2 * z + (l % 2 + e) % 2 else l
  let one : List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp f =>
    ∀ u v : ℕ, u < Cp.length → v < Cp.length → f u / 2 = z → f v / 2 = z → u = v
  x ≠ z →
  sq C0 → bad C0 → minl C0 → one C0 f0 →
  (∀ c : ℕ, c < C0.length → ∃ d : ℕ, d < Cl.length ∧ (C0.getD c []).map (img f0) = (Cl.getD d []).map (sb 0)) →
  sq C1 → bad C1 → minl C1 → one C1 f1 →
  (∀ c : ℕ, c < C1.length → ∃ d : ℕ, d < Cl.length ∧ (C1.getD c []).map (img f1) = (Cl.getD d []).map (sb 1)) →
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ one Cp f ∧ Cp.length ≤ C0.length + C1.length := by
  intro Cl C0 C1 f0 f1 x z naeL bad minl img onto sq fold sb one hxz sq0 bad0 min0 one0 h0
    sq1 bad1 min1 one1 h1
  exact L_lib_25826_aux.core Cl C0 C1 f0 f1 x z hxz sq0 bad0 min0 one0 h0 sq1 bad1 min1 one1 h1
