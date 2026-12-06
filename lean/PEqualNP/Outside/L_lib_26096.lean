import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26096

variable (Cl : List (List ℕ))

def len (c : ℕ) : ℕ := (Cl.getD c []).length
def lit (c p : ℕ) : ℕ := (Cl.getD c []).getD p 0
def litv (A : ℕ → Bool) (c p : ℕ) : Bool := (A (lit Cl c p / 2) != (lit Cl c p % 2 == 1))
def nae (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len Cl c ∧ ∃ q : ℕ, q < len Cl c ∧ litv Cl A c p ≠ litv Cl A c q
def vars (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun c => (Finset.range (len Cl c)).image (fun p => lit Cl c p / 2))
def aa (c v : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (len Cl c), (if lit Cl c p / 2 = v then (if lit Cl c p % 2 = 0 then (1 : ℤ) else -1) else 0)
def sg (x : ℕ) : ℤ := if x % 2 = 0 then 1 else -1

def Dist (n : ℕ) : Prop := ∀ c : ℕ, c < Cl.length → ∀ p : ℕ, p < len Cl c →
  (lit Cl c p / 2 < n ∧ (∀ q : ℕ, q < p → lit Cl c q / 2 ≠ lit Cl c p / 2))

variable {Cl}

lemma mem_vars {S : Finset ℕ} {j : ℕ} :
    j ∈ vars Cl S ↔ ∃ c ∈ S, ∃ p < len Cl c, lit Cl c p / 2 = j := by
  simp [vars, Finset.mem_biUnion, Finset.mem_image]

lemma aa_pos {n c p : ℕ} (hD : Dist Cl n) (hc : c < Cl.length) (hp : p < len Cl c) :
    aa Cl c (lit Cl c p / 2) = sg (lit Cl c p) := by
  unfold aa sg
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    have hq' := Finset.mem_range.mp hq
    rw [if_neg]
    rcases lt_or_gt_of_ne hqp with h | h
    · exact (hD c hc p hp).2 q h
    · exact fun e => (hD c hc q hq').2 p h e.symm
  · intro h; exact absurd (Finset.mem_range.mpr hp) h

lemma aa_zero {c v : ℕ} (h : ∀ p < len Cl c, lit Cl c p / 2 ≠ v) : aa Cl c v = 0 := by
  unfold aa
  apply Finset.sum_eq_zero
  intro p hp
  rw [if_neg (h p (Finset.mem_range.mp hp))]

lemma aa_ne_zero {c v : ℕ} (h : aa Cl c v ≠ 0) : ∃ p < len Cl c, lit Cl c p / 2 = v := by
  by_contra h'
  push_neg at h'
  exact h (aa_zero h')

lemma sg_abs (x : ℕ) : |sg x| = 1 := by unfold sg; split_ifs <;> simp

lemma aa_abs {n c v : ℕ} (hD : Dist Cl n) (hc : c < Cl.length) : |aa Cl c v| ≤ 1 := by
  by_cases h : aa Cl c v = 0
  · simp [h]
  · obtain ⟨p, hp, rfl⟩ := aa_ne_zero h
    rw [aa_pos hD hc hp, sg_abs]

lemma litv_eq (A : ℕ → Bool) (c p : ℕ) :
    litv Cl A c p = decide (0 < (sg (lit Cl c p) : ℝ) * (if A (lit Cl c p / 2) then 1 else -1)) := by
  unfold litv sg
  rcases Nat.mod_two_eq_zero_or_one (lit Cl c p) with h | h <;>
    cases A (lit Cl c p / 2) <;> simp [h] <;> norm_num

lemma litv_glue (Y : ℝ → ℝ) (A' : ℕ → Bool) (Yn : ℕ → ℝ) (c p : ℕ) (h : Yn (lit Cl c p / 2) ≠ 0) :
    litv Cl (fun u => if Yn u ≠ 0 then decide (0 < Yn u) else A' u) c p =
      decide (0 < (sg (lit Cl c p) : ℝ) * Yn (lit Cl c p / 2)) := by
  rw [litv_eq]
  simp only [h, ne_eq, not_false_eq_true, if_true]
  congr 1
  apply propext
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp only [not_lt.mpr h1.le, decide_false, Bool.false_eq_true, if_false]
    constructor <;> intro hh <;> nlinarith
  · simp only [h1, decide_true, if_true]
    constructor <;> intro hh <;> nlinarith

lemma glue {n : ℕ} (hD : Dist Cl n) (F : Finset ℕ) (hF : ∀ c ∈ F, c < Cl.length)
    (w : ℕ → ℕ → ℝ) (hw : ∀ c ∈ F, ∀ v < n, 0 < w c v)
    (Y : ℕ → ℝ) (hrow : ∀ c ∈ F, ∑ v ∈ Finset.range n, w c v * (aa Cl c v : ℝ) * Y v = 0)
    (A' : ℕ → Bool) (hA' : ∀ d ∈ F, (∀ p < len Cl d, Y (lit Cl d p / 2) = 0) → nae Cl A' d) :
    ∀ d ∈ F, nae Cl (fun u => if Y u ≠ 0 then decide (0 < Y u) else A' u) d := by
  intro d hd
  by_cases hz : ∀ p < len Cl d, Y (lit Cl d p / 2) = 0
  · obtain ⟨p, hp, q, hq, hne⟩ := hA' d hd hz
    refine ⟨p, hp, q, hq, ?_⟩
    have e : ∀ r < len Cl d, litv Cl (fun u => if Y u ≠ 0 then decide (0 < Y u) else A' u) d r
        = litv Cl A' d r := by
      intro r hr; simp [litv, hz r hr]
    rwa [e p hp, e q hq]
  · push Not at hz
    obtain ⟨p0, hp0, hY⟩ := hz
    have hdl := hF d hd
    have hv0 : lit Cl d p0 / 2 < n := (hD d hdl p0 hp0).1
    have hsgne : ∀ x, (sg x : ℝ) ≠ 0 := by intro x; unfold sg; split_ifs <;> norm_num
    have hf0 : w d (lit Cl d p0 / 2) * (aa Cl d (lit Cl d p0 / 2) : ℝ) * Y (lit Cl d p0 / 2) ≠ 0 := by
      rw [aa_pos hD hdl hp0]
      exact mul_ne_zero (mul_ne_zero (hw d hd _ hv0).ne' (hsgne _)) hY
    have hsum := hrow d hd
    have hpos : ∃ v ∈ Finset.range n, 0 < w d v * (aa Cl d v : ℝ) * Y v := by
      by_contra h
      push Not at h
      have := Finset.sum_pos' (s := Finset.range n)
        (f := fun v => -(w d v * (aa Cl d v : ℝ) * Y v)) (fun v hv => by linarith [h v hv])
        ⟨_, Finset.mem_range.mpr hv0, by
          have := lt_of_le_of_ne (h _ (Finset.mem_range.mpr hv0)) hf0; linarith⟩
      rw [Finset.sum_neg_distrib] at this; linarith
    have hneg : ∃ v ∈ Finset.range n, w d v * (aa Cl d v : ℝ) * Y v < 0 := by
      by_contra h
      push Not at h
      have := Finset.sum_pos' (s := Finset.range n)
        (f := fun v => (w d v * (aa Cl d v : ℝ) * Y v)) (fun v hv => h v hv)
        ⟨_, Finset.mem_range.mpr hv0, lt_of_le_of_ne (h _ (Finset.mem_range.mpr hv0)) hf0.symm⟩
      linarith
    obtain ⟨v1, hv1, h1⟩ := hpos
    obtain ⟨v2, hv2, h2⟩ := hneg
    have k1 : aa Cl d v1 ≠ 0 := by intro e; rw [e] at h1; simp at h1
    have k2 : aa Cl d v2 ≠ 0 := by intro e; rw [e] at h2; simp at h2
    obtain ⟨p1, hp1, rfl⟩ := aa_ne_zero k1
    obtain ⟨p2, hp2, rfl⟩ := aa_ne_zero k2
    rw [aa_pos hD hdl hp1] at h1
    rw [aa_pos hD hdl hp2] at h2
    have w1 := hw d hd _ (Finset.mem_range.mp hv1)
    have w2 := hw d hd _ (Finset.mem_range.mp hv2)
    have y1 : Y (lit Cl d p1 / 2) ≠ 0 := by intro e; rw [e] at h1; simp at h1
    have y2 : Y (lit Cl d p2 / 2) ≠ 0 := by intro e; rw [e] at h2; simp at h2
    refine ⟨p1, hp1, p2, hp2, ?_⟩
    rw [litv_glue (fun x => x) A' Y d p1 y1, litv_glue (fun x => x) A' Y d p2 y2]
    have a1 : 0 < (sg (lit Cl d p1) : ℝ) * Y (lit Cl d p1 / 2) := by
      by_contra hh; push Not at hh
      have : w d (lit Cl d p1 / 2) * ((sg (lit Cl d p1) : ℝ) * Y (lit Cl d p1 / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos w1.le hh
      linarith [mul_assoc (w d (lit Cl d p1 / 2)) (sg (lit Cl d p1) : ℝ) (Y (lit Cl d p1 / 2))]
    have a2 : ¬ 0 < (sg (lit Cl d p2) : ℝ) * Y (lit Cl d p2 / 2) := by
      intro hh
      have : 0 < w d (lit Cl d p2 / 2) * ((sg (lit Cl d p2) : ℝ) * Y (lit Cl d p2 / 2)) :=
        mul_pos w2 hh
      linarith [mul_assoc (w d (lit Cl d p2 / 2)) (sg (lit Cl d p2) : ℝ) (Y (lit Cl d p2 / 2))]
    simp [a1, a2]

lemma kernel (F X : Finset ℕ) (M : ℕ → ℕ → ℝ) (h : F.card < X.card) :
    ∃ Y : ℕ → ℝ, (∀ v, v ∉ X → Y v = 0) ∧ (∃ v ∈ X, Y v ≠ 0) ∧
      ∀ c ∈ F, ∑ v ∈ X, M c v * Y v = 0 := by
  let col : X → (F → ℝ) := fun v c => M c v
  have hni : ¬ LinearIndependent ℝ col := by
    intro hl
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hni
  obtain ⟨g, hg, i, hi⟩ := hni
  refine ⟨fun v => if hv : v ∈ X then g ⟨v, hv⟩ else 0, ?_, ⟨i.1, i.2, by simpa using hi⟩, ?_⟩
  · intro v hv; simp [hv]
  · intro c hc
    have := congrFun hg ⟨c, hc⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col] at this
    rw [← Finset.sum_attach]
    rw [← this]
    apply Finset.sum_congr rfl
    intro x _
    simp [x.2, mul_comm]

lemma vars_lt {n : ℕ} (hD : Dist Cl n) {F : Finset ℕ} (hF : ∀ c ∈ F, c < Cl.length) :
    vars Cl F ⊆ Finset.range n := by
  intro v hv
  obtain ⟨c, hc, p, hp, rfl⟩ := mem_vars.mp hv
  exact Finset.mem_range.mpr (hD c (hF c hc) p hp).1

lemma seymour {n : ℕ} (hD : Dist Cl n) : ∀ F : Finset ℕ, (∀ c ∈ F, c < Cl.length) →
    (∀ S ⊆ F, S.Nonempty → S.card < (vars Cl S).card) → ∃ A : ℕ → Bool, ∀ d ∈ F, nae Cl A d := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hF hH
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => true, by simp⟩
  obtain ⟨Y, hYout, ⟨v0, hv0X, hv0⟩, hrow⟩ :=
    kernel F (vars Cl F) (fun c v => (aa Cl c v : ℝ)) (hH F subset_rfl hne)
  have hsub := vars_lt hD hF
  obtain ⟨c0, hc0, p0, hp0, hcv⟩ := mem_vars.mp hv0X
  have hss : F.filter (fun d => ∀ p < len Cl d, Y (lit Cl d p / 2) = 0) ⊂ F := by
    rw [Finset.filter_ssubset]
    exact ⟨c0, hc0, fun h => hv0 (hcv ▸ h p0 hp0)⟩
  obtain ⟨A', hA'⟩ := ih _ hss (fun c hc => hF c (Finset.mem_filter.1 hc).1)
    (fun S hS hSne => hH S (hS.trans (Finset.filter_subset _ _)) hSne)
  refine ⟨_, glue hD F hF (fun _ _ => 1) (by intros; norm_num) Y ?_ A'
    (fun d hd hz => hA' d (Finset.mem_filter.2 ⟨hd, hz⟩))⟩
  intro c hc
  rw [← hrow c hc]
  simp only [one_mul]
  symm
  apply Finset.sum_subset hsub
  intro v _ hv
  simp [hYout v hv]

variable (Cl) in
def Bm (n : ℕ) (W : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => W i j * (aa Cl i j : ℝ)

variable (Cl) in
lemma det_Bm (n : ℕ) (W : Fin n → Fin n → ℝ) :
    (Bm Cl n W).det = ∑ r : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign r : ℤˣ) : ℤ) : ℝ) * (∏ i : Fin n, (aa Cl i.val (r i).val : ℝ)) * ∏ i, W i (r i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Bm, Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib, Units.smul_def]
  rw [zsmul_eq_mul]
  ring

lemma ns {n : ℕ} (hD : Dist Cl n)
    (hcov : ∀ v < n, ∃ c < Cl.length, ∃ p < len Cl c, lit Cl c p / 2 = v) (hnm : n = Cl.length)
    (hun : ¬ ∃ A, ∀ c < Cl.length, nae Cl A c)
    (hmin : ∀ c < Cl.length, ∃ A, ∀ d < Cl.length, d ≠ c → nae Cl A d)
    (W : Fin n → Fin n → ℝ) (hW : ∀ i j, 0 < W i j) : (Bm Cl n W).det ≠ 0 := by
  intro h0
  obtain ⟨y, hy, hBy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy
  let Y : ℕ → ℝ := fun v => if hv : v < n then y ⟨v, hv⟩ else 0
  have hY0 : Y i0.val ≠ 0 := by simpa [Y, i0.2] using hi0
  obtain ⟨c0, hc0, p0, hp0, hcv⟩ := hcov i0.val i0.2
  obtain ⟨A', hA'⟩ := hmin c0 hc0
  let w : ℕ → ℕ → ℝ := fun c v => if h : c < n ∧ v < n then W ⟨c, h.1⟩ ⟨v, h.2⟩ else 1
  have key := glue hD (Finset.range Cl.length) (fun c hc => Finset.mem_range.mp hc) w
    (by intro c hc v hv; simp only [w]; split_ifs <;> simp [hW]) Y ?_ A' ?_
  · exact hun ⟨_, fun c hc => key c (Finset.mem_range.mpr hc)⟩
  · intro c hc
    have hcn : c < n := hnm ▸ Finset.mem_range.mp hc
    have := congrFun hBy ⟨c, hcn⟩
    simp only [Matrix.mulVec, dotProduct, Bm, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range (fun v => w c v * (aa Cl c v : ℝ) * Y v)]
    apply Finset.sum_congr rfl
    intro j _
    simp [w, Y, hcn, j.2]
  · intro d hd hz
    apply hA' d (Finset.mem_range.mp hd)
    rintro rfl
    exact hY0 (hcv ▸ hz p0 hp0)

def yA (A : ℕ → Bool) (v : ℕ) : ℝ := if A v then 1 else -1

variable (Cl) in
def Spos (n : ℕ) (A : ℕ → Bool) (c : ℕ) : ℝ :=
  ∑ v ∈ Finset.range n, max ((aa Cl c v : ℝ) * yA A v) 0
variable (Cl) in
def Sneg (n : ℕ) (A : ℕ → Bool) (c : ℕ) : ℝ :=
  ∑ v ∈ Finset.range n, max (-((aa Cl c v : ℝ) * yA A v)) 0
variable (Cl) in
noncomputable def wt (n : ℕ) (A : ℕ → Bool) (c v : ℕ) : ℝ :=
  if 0 < (aa Cl c v : ℝ) * yA A v then Sneg Cl n A c else Spos Cl n A c

lemma wrow (n : ℕ) (A : ℕ → Bool) (c : ℕ) :
    ∑ v ∈ Finset.range n, wt Cl n A c v * (aa Cl c v : ℝ) * yA A v = 0 := by
  have e : ∀ v, wt Cl n A c v * (aa Cl c v : ℝ) * yA A v =
      Sneg Cl n A c * max ((aa Cl c v : ℝ) * yA A v) 0
        - Spos Cl n A c * max (-((aa Cl c v : ℝ) * yA A v)) 0 := by
    intro v
    unfold wt
    split_ifs with h
    · rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
    · push Not at h
      rw [max_eq_right h, max_eq_left (by linarith)]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold Spos Sneg
  ring

lemma wpos {n c : ℕ} (hD : Dist Cl n) (hc : c < Cl.length) (A : ℕ → Bool) (h : nae Cl A c) :
    0 < Spos Cl n A c ∧ 0 < Sneg Cl n A c := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  have key : ∀ r < len Cl c, litv Cl A c r = true →
      0 < (aa Cl c (lit Cl c r / 2) : ℝ) * yA A (lit Cl c r / 2) := by
    intro r hr ht
    rw [litv_eq] at ht
    rw [aa_pos hD hc hr]
    simpa [yA] using ht
  have key2 : ∀ r < len Cl c, litv Cl A c r = false →
      (aa Cl c (lit Cl c r / 2) : ℝ) * yA A (lit Cl c r / 2) < 0 := by
    intro r hr ht
    rw [litv_eq] at ht
    rw [aa_pos hD hc hr]
    simp only [decide_eq_false_iff_not, not_lt] at ht
    have : (sg (lit Cl c r) : ℝ) * yA A (lit Cl c r / 2) ≠ 0 := by
      unfold sg yA; split_ifs <;> norm_num
    exact lt_of_le_of_ne (by simpa [yA] using ht) this
  have both : ∃ r1 < len Cl c, ∃ r2 < len Cl c, litv Cl A c r1 = true ∧ litv Cl A c r2 = false := by
    cases h1 : litv Cl A c p <;> cases h2 : litv Cl A c q <;> simp_all
    · exact ⟨q, hq, p, hp, h2, h1⟩
    · exact ⟨p, hp, q, hq, h1, h2⟩
  obtain ⟨r1, hr1, r2, hr2, t1, t2⟩ := both
  have m1 := (hD c hc r1 hr1).1
  have m2 := (hD c hc r2 hr2).1
  constructor
  · apply Finset.sum_pos' (fun v _ => le_max_right _ _)
    exact ⟨_, Finset.mem_range.mpr m1, lt_max_of_lt_left (key r1 hr1 t1)⟩
  · apply Finset.sum_pos' (fun v _ => le_max_right _ _)
    exact ⟨_, Finset.mem_range.mpr m2, lt_max_of_lt_left (by linarith [key2 r2 hr2 t2])⟩

lemma prod_dom_le {n : ℕ} (K : ℝ) (hK : 1 ≤ K) (s r : Equiv.Perm (Fin n)) (hrs : r ≠ s) :
    ∏ i, (if r i = s i then K else 1) ≤ K ^ (n - 1) := by
  obtain ⟨i0, hi0⟩ : ∃ i, r i ≠ s i := by
    by_contra h; push Not at h; exact hrs (Equiv.ext h)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), if_neg hi0, one_mul]
  calc ∏ i ∈ Finset.univ.erase i0, (if r i = s i then K else 1)
      ≤ ∏ i ∈ Finset.univ.erase i0, K := by
        apply Finset.prod_le_prod₀
        · intro i _; split_ifs <;> linarith
        · intro i _; split_ifs <;> linarith
    _ = K ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

lemma dom {n : ℕ} (hn : 0 < n) (s : Equiv.Perm (Fin n)) (e : Equiv.Perm (Fin n) → ℝ)
    (he : ∀ r, |e r| ≤ 1) (hes : e s * e s = 1) :
    0 < e s * ∑ r, e r * ∏ i, (if r i = s i then ((n.factorial : ℝ) + 1) else 1) := by
  set K : ℝ := (n.factorial : ℝ) + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have := Nat.factorial_pos n; linarith [(Nat.cast_pos (α := ℝ)).mpr this]
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hs : ∏ i, (if s i = s i then K else 1) = K ^ n := by simp
  rw [hs]
  have hlow : ∀ r ∈ Finset.univ.erase s,
      -(K ^ (n - 1)) ≤ e s * (e r * ∏ i, (if r i = s i then K else 1)) := by
    intro r hr
    have hP := prod_dom_le K hK1 s r (Finset.ne_of_mem_erase hr)
    have hP0 : 0 ≤ ∏ i, (if r i = s i then K else 1) := by
      apply Finset.prod_nonneg; intro i _; split_ifs <;> linarith
    have hab : |e s * e r| ≤ 1 := by
      rw [abs_mul]
      have := he s; have := he r
      nlinarith [abs_nonneg (e s), abs_nonneg (e r)]
    have := neg_abs_le (e s * e r)
    nlinarith
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hKn : K ^ n = K * K ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpow : 0 < K ^ (n - 1) := by positivity
  have hfac : ((n.factorial - 1 : ℕ) : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.sub_le _ _
  have : e s * (e s * K ^ n) = K ^ n := by rw [← mul_assoc, hes, one_mul]
  rw [this]
  nlinarith

lemma ivt {n : ℕ} (W1 W2 : Fin n → Fin n → ℝ) (h1 : ∀ i j, 0 < W1 i j) (h2 : ∀ i j, 0 < W2 i j)
    (hs : (Bm Cl n W1).det * (Bm Cl n W2).det < 0) :
    ∃ W : Fin n → Fin n → ℝ, (∀ i j, 0 < W i j) ∧ (Bm Cl n W).det = 0 := by
  let f : ℝ → ℝ := fun t => (Bm Cl n (fun i j => (1 - t) * W1 i j + t * W2 i j)).det
  have hc : Continuous f := by
    simp only [f, det_Bm]
    fun_prop
  have f0 : f 0 = (Bm Cl n W1).det := by simp [f]
  have f1 : f 1 = (Bm Cl n W2).det := by simp [f]
  have hz : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
    rcases le_or_gt (f 0) 0 with h | h
    · have hm : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
        constructor
        · exact h
        · rw [f0, f1] at *; nlinarith
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hm
      exact ⟨t, ht, hft⟩
    · have hm : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
        constructor
        · rw [f0, f1] at *; nlinarith
        · exact h.le
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hm
      exact ⟨t, ht, hft⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ := hz
  refine ⟨fun i j => (1 - t) * W1 i j + t * W2 i j, ?_, hft⟩
  intro i j
  have a := h1 i j
  have b := h2 i j
  rcases eq_or_lt_of_le ht1 with h | h
  · subst h; simp [b]
  · have : 0 < (1 - t) * W1 i j := mul_pos (by linarith) a
    have : 0 ≤ t * W2 i j := mul_nonneg ht0 b.le
    linarith

lemma hall {n : ℕ} (hD : Dist Cl n) (hnm : n = Cl.length)
    (hmin : ∀ c < Cl.length, ∃ A, ∀ d < Cl.length, d ≠ c → nae Cl A d)
    (hNS : ∀ W : Fin n → Fin n → ℝ, (∀ i j, 0 < W i j) → (Bm Cl n W).det ≠ 0)
    (S : Finset ℕ) (hS : S ⊆ Finset.range Cl.length) (hne : S.Nonempty)
    (hneq : S ≠ Finset.range Cl.length) : S.card < (vars Cl S).card := by
  by_contra hle
  push Not at hle
  obtain ⟨c0, hc0, hc0S⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hS hneq)
  obtain ⟨A, hA⟩ := hmin c0 (Finset.mem_range.mp hc0)
  have hSlt : ∀ c ∈ S, c < Cl.length := fun c hc => Finset.mem_range.mp (hS hc)
  have hSn : ∀ c ∈ S, nae Cl A c := fun c hc => hA c (hSlt c hc) (by rintro rfl; exact hc0S hc)
  let w : ℕ → ℕ → ℝ := fun c v => if c ∈ S then wt Cl n A c v else 1
  have hwpos : ∀ c v, 0 < w c v := by
    intro c v
    simp only [w]
    split_ifs with h
    · have := wpos (n := n) hD (hSlt c h) A (hSn c h)
      unfold wt; split_ifs <;> linarith [this.1, this.2]
    · norm_num
  have hrowS : ∀ c ∈ S, ∑ v ∈ Finset.range n, w c v * (aa Cl c v : ℝ) * yA A v = 0 := by
    intro c hc
    simp only [w, hc, if_true]
    exact wrow n A c
  obtain ⟨c1, hc1⟩ := hne
  obtain ⟨p1, hp1, -⟩ := hSn c1 hc1
  set X := vars Cl S with hX
  have hj0 : lit Cl c1 p1 / 2 ∈ X := mem_vars.mpr ⟨c1, hc1, p1, hp1, rfl⟩
  set j0 := lit Cl c1 p1 / 2
  have hXn : X ⊆ Finset.range n := vars_lt hD hSlt
  have hcard : (X.erase j0).card < S.card := by
    rw [Finset.card_erase_of_mem hj0]
    have : 0 < X.card := Finset.card_pos.mpr ⟨_, hj0⟩
    omega
  obtain ⟨Z, hZout, ⟨c2, hc2S, hZ2⟩, hZ⟩ :=
    kernel (X.erase j0) S (fun j c => w c j * (aa Cl c j : ℝ)) hcard
  let col : ℕ → ℝ := fun j => ∑ c ∈ S, w c j * (aa Cl c j : ℝ) * Z c
  have hcol1 : ∀ j, j ≠ j0 → col j = 0 := by
    intro j hj
    by_cases hjX : j ∈ X
    · exact hZ j (Finset.mem_erase.mpr ⟨hj, hjX⟩)
    · apply Finset.sum_eq_zero
      intro c hc
      have : aa Cl c j = 0 := aa_zero (fun p hp e => hjX (mem_vars.mpr ⟨c, hc, p, hp, e⟩))
      simp [this]
  have hy0 : yA A j0 ≠ 0 := by unfold yA; split_ifs <;> norm_num
  have hcol0 : col j0 = 0 := by
    have htot : ∑ j ∈ Finset.range n, yA A j * col j = 0 := by
      simp only [col, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro c hc
      have := hrowS c hc
      calc ∑ j ∈ Finset.range n, yA A j * (w c j * (aa Cl c j : ℝ) * Z c)
          = Z c * ∑ j ∈ Finset.range n, w c j * (aa Cl c j : ℝ) * yA A j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [this, mul_zero]
    rw [Finset.sum_eq_single j0] at htot
    · rcases mul_eq_zero.mp htot with h | h
      · exact absurd h hy0
      · exact h
    · intro j _ hj; rw [hcol1 j hj, mul_zero]
    · intro h; exact absurd (hXn hj0) h
  have hcol : ∀ j, col j = 0 := by
    intro j; by_cases h : j = j0
    · rw [h]; exact hcol0
    · exact hcol1 j h
  apply hNS (fun i j => w i j) (fun i j => hwpos _ _)
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i => Z i, ?_, ?_⟩
  · intro h
    have hc2n : c2 < n := hnm ▸ hSlt c2 hc2S
    have := congrFun h ⟨c2, hc2n⟩
    exact hZ2 this
  · funext j
    simp only [Matrix.vecMul, dotProduct, Bm, Matrix.of_apply, Pi.zero_apply]
    rw [← hcol j]
    rw [Fin.sum_univ_eq_sum_range (fun i => Z i * (w i j * (aa Cl i j : ℝ)))]
    have e1 : col j = ∑ c ∈ S, Z c * (w c j * (aa Cl c j : ℝ)) :=
      Finset.sum_congr rfl (fun c _ => by ring)
    rw [e1]
    symm
    apply Finset.sum_subset (fun c hc => Finset.mem_range.mpr (by have := hSlt c hc; omega))
    intro c _ hc; simp [hZout c hc]

lemma term_abs {n : ℕ} (hD : Dist Cl n) (hnm : n = Cl.length) (r : Equiv.Perm (Fin n)) :
    |((Equiv.Perm.sign r : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (r i).val| ≤ 1 := by
  have hs1 : |((Equiv.Perm.sign r : ℤˣ) : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign r) with h | h <;> simp [h]
  rw [abs_mul, hs1, one_mul, Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
  intro i _
  exact aa_abs hD (hnm ▸ i.2)

lemma det_E {n : ℕ} (W : Fin n → Fin n → ℝ) :
    (Bm Cl n W).det = ∑ r : Equiv.Perm (Fin n),
      ((((Equiv.Perm.sign r : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (r i).val : ℤ) : ℝ) *
        ∏ i, W i (r i) := by
  rw [det_Bm]; push_cast; rfl

theorem main (n : ℕ) (hD : Dist Cl n)
    (hcov : ∀ v < n, ∃ c < Cl.length, ∃ p < len Cl c, lit Cl c p / 2 = v)
    (hnm : n = Cl.length) (hn : 0 < n) :
    ((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → nae Cl A c) ∧
      (∀ c : ℕ, c < Cl.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cl.length → d ≠ c → nae Cl A d)) ↔
    ((∀ S : Finset ℕ, S ⊆ Finset.range Cl.length → S.Nonempty → S ≠ Finset.range Cl.length →
        S.card < (vars Cl S).card) ∧
      (∃ s : Equiv.Perm (Fin n), ∏ i : Fin n, aa Cl i.val (s i).val ≠ 0) ∧
      (∀ s t : Equiv.Perm (Fin n), ∏ i : Fin n, aa Cl i.val (s i).val ≠ 0 →
        ∏ i : Fin n, aa Cl i.val (t i).val ≠ 0 →
        ((Equiv.Perm.sign s : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (s i).val =
          ((Equiv.Perm.sign t : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (t i).val)) := by
  set E : Equiv.Perm (Fin n) → ℤ :=
    fun r => ((Equiv.Perm.sign r : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (r i).val with hE
  have hEabs : ∀ r, |E r| ≤ 1 := term_abs hD hnm
  have hEpm : ∀ r, ∏ i : Fin n, aa Cl i.val (r i).val ≠ 0 → E r = 1 ∨ E r = -1 := by
    intro r hr
    have h1 := abs_le.mp (hEabs r)
    have h2 : E r ≠ 0 := mul_ne_zero (Units.ne_zero _) hr
    omega
  constructor
  · rintro ⟨hun, hmin⟩
    have NS := ns hD hcov hnm hun hmin
    refine ⟨hall hD hnm hmin NS, ?_, ?_⟩
    · have := NS (fun _ _ => 1) (fun _ _ => one_pos)
      rw [det_E] at this
      obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
      refine ⟨r, fun h0 => hr ?_⟩
      simp [h0]
    · intro s t hs ht
      by_contra hne
      have hts : E t = - E s := by
        rcases hEpm s hs with a | a <;> rcases hEpm t ht with b | b <;>
          simp only [hE] at a b ⊢ <;> simp_all
      let Wd : Equiv.Perm (Fin n) → Fin n → Fin n → ℝ :=
        fun u i j => if j = u i then ((n.factorial : ℝ) + 1) else 1
      have hWpos : ∀ u i j, 0 < Wd u i j := by
        intro u i j; simp only [Wd]; split_ifs
        · positivity
        · norm_num
      have hdom : ∀ u, ∏ i : Fin n, aa Cl i.val (u i).val ≠ 0 →
          0 < (E u : ℝ) * (Bm Cl n (Wd u)).det := by
        intro u hu
        rw [det_E]
        have := dom hn u (fun r => (E r : ℝ)) (fun r => by exact_mod_cast hEabs r)
          (by rcases hEpm u hu with a | a <;> simp [a])
        exact this
      have ds := hdom s hs
      have dt := hdom t ht
      rw [hts] at dt
      push_cast at dt
      have hsq : (E s : ℝ) * E s = 1 := by rcases hEpm s hs with a | a <;> simp [a]
      have hneg : (Bm Cl n (Wd s)).det * (Bm Cl n (Wd t)).det < 0 := by
        have := mul_pos ds dt
        nlinarith
      obtain ⟨W, hW, h0⟩ := ivt (Wd s) (Wd t) (hWpos s) (hWpos t) hneg
      exact NS W hW h0
  · rintro ⟨hH, ⟨s0, hs0⟩, hsg⟩
    constructor
    · rintro ⟨A, hA⟩
      have hwp : ∀ i j : Fin n, 0 < wt Cl n A i j := by
        intro i j
        have := wpos (n := n) hD (hnm ▸ i.2) A (hA i (hnm ▸ i.2))
        unfold wt; split_ifs <;> linarith [this.1, this.2]
      have hdet : (Bm Cl n (fun i j => wt Cl n A i j)).det = 0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨fun i => yA A i, ?_, ?_⟩
        · intro h
          have := congrFun h ⟨0, hn⟩
          simp only [yA, Pi.zero_apply] at this
          split_ifs at this <;> norm_num at this
        · funext i
          simp only [Matrix.mulVec, dotProduct, Bm, Matrix.of_apply, Pi.zero_apply]
          rw [Fin.sum_univ_eq_sum_range (fun j => wt Cl n A i j * (aa Cl i j : ℝ) * yA A j)]
          exact wrow n A i
      have hpos : 0 < (E s0 : ℝ) * (Bm Cl n (fun i j => wt Cl n A i j)).det := by
        rw [det_E, Finset.mul_sum]
        have hsq : (E s0 : ℝ) * E s0 = 1 := by rcases hEpm s0 hs0 with a | a <;> simp [a]
        apply Finset.sum_pos'
        · intro r _
          by_cases hr : ∏ i : Fin n, aa Cl i.val (r i).val = 0
          · simp [hr]
          · have := hsg r s0 hr hs0
            have e : (((Equiv.Perm.sign r : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (r i).val : ℤ) = E s0 := this
            rw [e, ← mul_assoc, hsq, one_mul]
            exact (Finset.prod_pos (fun i _ => hwp i (r i))).le
        · refine ⟨s0, Finset.mem_univ _, ?_⟩
          have e : (((Equiv.Perm.sign s0 : ℤˣ) : ℤ) * ∏ i : Fin n, aa Cl i.val (s0 i).val : ℤ) = E s0 := rfl
          rw [e, ← mul_assoc, hsq, one_mul]
          exact Finset.prod_pos (fun i _ => hwp i (s0 i))
      rw [hdet, mul_zero] at hpos
      exact lt_irrefl _ hpos
    · intro c hc
      obtain ⟨A, hA⟩ := seymour hD ((Finset.range Cl.length).erase c)
        (fun d hd => Finset.mem_range.mp (Finset.mem_of_mem_erase hd))
        (fun S hS hne => hH S (hS.trans (Finset.erase_subset _ _)) hne (by
          intro h
          have : c ∈ S := h ▸ Finset.mem_range.mpr hc
          exact (Finset.notMem_erase c _) (hS this)))
      exact ⟨A, fun d hd hdc => hA d (Finset.mem_erase.mpr ⟨hdc, Finset.mem_range.mpr hd⟩)⟩

end PEqualNP.Outside.L_lib_26096

theorem PEqualNP.Outside.L_lib_26096 : ∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let a : ℕ → ℕ → ℤ := fun c v =>
    ∑ p ∈ Finset.range (len c), (if lit c p / 2 = v then (if lit c p % 2 = 0 then (1 : ℤ) else -1) else 0)
  let term : Equiv.Perm (Fin n) → ℤ := fun s => ∏ i : Fin n, a i.val (s i).val
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  n = m →
  0 < n →
  (((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d)) ↔
   ((∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S ≠ Finset.range m → S.card < (vars S).card) ∧
    (∃ s : Equiv.Perm (Fin n), term s ≠ 0) ∧
    (∀ s t : Equiv.Perm (Fin n), term s ≠ 0 → term t ≠ 0 →
       ((Equiv.Perm.sign s : ℤˣ) : ℤ) * term s = ((Equiv.Perm.sign t : ℤˣ) : ℤ) * term t))) := by
  intro Cl n m len lit nae vars a term h1 h2 h3 h4
  exact PEqualNP.Outside.L_lib_26096.main n h1 h2 h3 h4
