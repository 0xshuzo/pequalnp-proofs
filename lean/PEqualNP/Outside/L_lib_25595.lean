import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25595_aux

open PEqualNP.UniformTemplate

theorem maskBit (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [ite_eq_left hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      rcases lt_trichotomy t N with h | h | h
      · have h' : t < N+1 := by omega
        have hn : N ≠ t := by omega
        simp [h, h', hn]
      · subst t
        simp [hp]
      · have h' : ¬ t < N+1 := by omega
        have hn : N ≠ t := by omega
        simp [h', hn, show ¬ t < N by omega]
    · rw [ite_eq_right hp, ih]
      rcases lt_trichotomy t N with h | h | h
      · simp [h, show t < N+1 by omega]
      · subst t
        simp [show p N = false by simpa using hp]
      · simp [show ¬ t < N by omega, show ¬ t < N+1 by omega]

def Rel (N M : Nat) (Z : Nat → Nat → Prop) (x y : Nat) : Prop :=
  (∀ s t, Z s t → x.testBit s = y.testBit t) ∧
  (∀ s, N ≤ s → x.testBit s = false) ∧
  (∀ t, M ≤ t → y.testBit t = false)

theorem zeroRel (N M : Nat) (Z : Nat → Nat → Prop) : Rel N M Z 0 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp

theorem maskRel {N M : Nat} {Z : Nat → Nat → Prop}
    (hR : ∀ s t, Z s t → s < N ∧ t < M) (p q : Nat → Bool)
    (h : ∀ s t, Z s t → p s = q t) : Rel N M Z (maskOf N p) (maskOf M q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    obtain ⟨hs,ht⟩ := hR s t hz
    simpa only [maskBit, hs, ht, decide_true, Bool.true_and] using h s t hz
  · intro s hs
    simp [maskBit, Nat.not_lt.mpr hs]
  · intro t ht
    simp [maskBit, Nat.not_lt.mpr ht]

theorem unionRel {N M x y u v : Nat} {Z : Nat → Nat → Prop}
    (a : Rel N M Z x y) (b : Rel N M Z u v) : Rel N M Z (x ||| u) (y ||| v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    simp [Nat.testBit_or, a.1 s t hz, b.1 s t hz]
  · intro s hs
    simp [Nat.testBit_or, a.2.1 s hs, b.2.1 s hs]
  · intro t ht
    simp [Nat.testBit_or, a.2.2 t ht, b.2.2 t ht]

theorem interRel {N M x y u v : Nat} {Z : Nat → Nat → Prop}
    (a : Rel N M Z x y) (b : Rel N M Z u v) : Rel N M Z (x &&& u) (y &&& v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    simp [Nat.testBit_and, a.1 s t hz, b.1 s t hz]
  · intro s hs
    simp [Nat.testBit_and, a.2.1 s hs]
  · intro t ht
    simp [Nat.testBit_and, a.2.2 t ht]

theorem negRel {N M x y : Nat} {Z : Nat → Nat → Prop}
    (hR : ∀ s t, Z s t → s < N ∧ t < M) (a : Rel N M Z x y) :
    Rel N M Z ((2^N-1) ^^^ x) ((2^M-1) ^^^ y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hz
    obtain ⟨hs,ht⟩ := hR s t hz
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hs, ht, a.1 s t hz]
  · intro s hs
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr hs, a.2.1 s hs]
  · intro t ht
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.not_lt.mpr ht, a.2.2 t ht]

theorem readRel {N M : Nat} {Z : Nat → Nat → Prop} {x y : List Nat}
    (h : List.Forall₂ (Rel N M Z) x y) (i : Nat) : Rel N M Z (getRel x i) (getRel y i) := by
  unfold getRel
  generalize i - 1 = j
  induction h generalizing j with
  | nil => exact zeroRel N M Z
  | cons hr _ ih =>
    cases j with
    | zero => exact hr
    | succ j => exact ih j

theorem replaceLow (n u k v : Nat) (hn : 1 ≤ n) (hv : v < n) :
    setDig n u (k+1) v % n^(k+1) = u % n^k + n^k * v := by
  let p := n^k
  let d := (u / p) % n
  let h := (u / p) / n
  let z := u % p
  have hp : 0 < p := Nat.pow_pos hn
  have hz : z < p := Nat.mod_lt _ hp
  have splitU : u = p * (n*h) + z + d*p := calc
    u = p * (u/p) + z := (Nat.div_add_mod _ _).symm
    _ = p * (n*h+d) + z := by rw [show n*h+d = u/p from Nat.div_add_mod _ _]
    _ = _ := by ring
  have stepU : setDig n u (k+1) v = p*(n*h+v)+z := by
    simp only [setDig, dig, Nat.add_sub_cancel]
    change u - d*p + v*p = _
    conv_lhs => rw [splitU, Nat.add_sub_cancel]
    ring
  rw [stepU, Nat.mod_pow_succ]
  change (p*(n*h+v)+z)%p + p*((p*(n*h+v)+z)/p%n) = z + p*v
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz, Nat.mul_add_div hp, Nat.div_eq_of_lt hz,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem leftTotal {n n' r : Nat} {Z : Nat → Nat → Prop} (hn : 1 ≤ n)
    (hR : ∀ s t, Z s t → s < n^r ∧ t < n'^r)
    (step : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < n →
      ∃ w, w < n' ∧ Z (setDig n s a v) (setDig n' t a w))
    (seed : ∃ s t, Z s t) (s : Nat) (hs : s < n^r) : ∃ t, Z s t := by
  have partialMatch (k : Nat) (hk : k ≤ r) : ∃ u t, Z u t ∧ u % n^k = s % n^k := by
    induction k with
    | zero =>
      obtain ⟨u,t,h⟩ := seed
      exact ⟨u,t,h,by simp [Nat.mod_one]⟩
    | succ k ih =>
      obtain ⟨u,t,h,e⟩ := ih (by omega)
      have hv : (s/n^k)%n < n := Nat.mod_lt _ hn
      obtain ⟨w,_,hw⟩ := step u t h (k+1) _ (by omega) hk hv
      refine ⟨_,_,hw,?_⟩
      rw [replaceLow n _ k _ hn hv, e, Nat.mod_pow_succ]
  obtain ⟨u,t,h,e⟩ := partialMatch r (le_refl _)
  rw [Nat.mod_eq_of_lt (hR u t h).1, Nat.mod_eq_of_lt hs] at e
  exact ⟨t,e ▸ h⟩

theorem full {N x : Nat} (hb : ∀ s, N ≤ s → x.testBit s = false) :
    x = 2^N-1 ↔ ∀ s < N, x.testBit s = true := by
  constructor
  · intro eq s hs
    simp [eq, Nat.testBit_two_pow_sub_one, hs]
  · intro ha
    apply Nat.eq_of_testBit_eq
    intro s
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hs : s < N
    · simp [ha s hs, hs]
    · simp [hb s (Nat.le_of_not_gt hs), hs]


lemma set_normal (n t j v : Nat) :
    setDig n t (j+1) v =
      t % n^j + n^j * (v + n * (t / (n^j*n))) := by
  have h := Nat.mod_add_div (t / n^j) n
  rw [Nat.div_div_eq_div_mul] at h
  have ht : t = t % n^j + n^j * (n * (t / (n^j*n))) + (t / n^j % n) * n^j := by
    calc
      t = t % n^j + n^j*(t / n^j) := (Nat.mod_add_div _ _).symm
      _ = _ := by nth_rw 1 [← h]; ring
  have hs := congrArg (fun x => x - (t / n^j % n)*n^j) ht
  simp only [Nat.add_sub_cancel] at hs
  unfold setDig dig
  rw [show j+1-1=j by omega, hs]
  ring

lemma set_quot (n t j v : Nat) (hn : 0 < n) :
    setDig n t (j+1) v / n^j = v + n * (t / (n^j*n)) := by
  have hp : 0 < n^j := pow_pos hn _
  rw [set_normal, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

lemma set_hi (n t j v : Nat) (hn : 0 < n) (hv : v < n) :
    setDig n t (j+1) v / n^(j+1) = t / n^(j+1) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, set_quot n t j v hn,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

lemma set_lt (n r t j v : Nat) (hn : 0 < n) (hj : j < r) (ht : t < n^r)
    (hv : v < n) : setDig n t (j+1) v < n^r := by
  have hprod : n^r = n^(r-(j+1))*n^(j+1) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < n^(j+1) := pow_pos hn _
  rw [hprod, ← Nat.div_lt_iff_lt_mul hp] at ht ⊢
  rwa [set_hi n t j v hn hv]


def Gap (B u v x y : ℕ) : Prop :=
  min (v-u) B = min (y-x) B ∧ min (u-v) B = min (x-y) B

theorem gap_swap {B u v x y : ℕ} (h : Gap B u v x y) : Gap B v u y x := ⟨h.2,h.1⟩

theorem gap_le {B u v x y : ℕ} (hb : 0 < B) (h : Gap B u v x y) : u ≤ v ↔ x ≤ y := by
  obtain ⟨_,h⟩ := h
  omega

theorem gap_cap {B b u v x y : ℕ} (hb : b ≤ B) (h : Gap B u v x y) : Gap b u v x y := by
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> omega

theorem gap_plus (b a c d e : ℕ) (h₁ : min a b = min c b) (h₂ : min d b = min e b) :
    min (a+d) b = min (c+e) b := by omega

theorem interval_match (b l v r l' r' : ℕ) (hlv : l ≤ v) (hvr : v ≤ r) (h' : l' ≤ r')
    (hlen : min (r-l) (2*b) = min (r'-l') (2*b)) :
    ∃ w, l' ≤ w ∧ w ≤ r' ∧ min (v-l) b = min (w-l') b ∧ min (r-v) b = min (r'-w) b := by
  by_cases hsmall : r-l < 2*b
  · refine ⟨l'+(v-l), ?_, ?_, ?_, ?_⟩ <;> omega
  · by_cases hnear : v-l < b
    · refine ⟨l'+(v-l), ?_, ?_, ?_, ?_⟩ <;> omega
    · by_cases hr : r-v < b
      · refine ⟨r'-(r-v), ?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨l'+b, ?_, ?_, ?_, ?_⟩ <;> omega

theorem extend_gap {s b m : ℕ} (f g : Fin s → ℕ) (hg : ∀ i, g i < m) (hb : 0 < b)
    (h : ∀ i j, Gap (2*b) (f i) (f j) (g i) (g j)) (v : ℕ)
    (lo : ∃ i, f i ≤ v) (hi : ∃ i, v ≤ f i) :
    ∃ w < m, ∀ i, Gap b (f i) v (g i) w := by
  classical
  let L := Finset.univ.filter (fun i : Fin s => f i ≤ v)
  let R := Finset.univ.filter (fun i : Fin s => v ≤ f i)
  have hL : L.Nonempty := by obtain ⟨i,hi⟩ := lo; exact ⟨i,by simp [L,hi]⟩
  have hR : R.Nonempty := by obtain ⟨i,hi⟩ := hi; exact ⟨i,by simp [R,hi]⟩
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image L f hL
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image R f hR
  have hlv : f l ≤ v := (Finset.mem_filter.mp hl).2
  have hvr : v ≤ f r := (Finset.mem_filter.mp hr).2
  have hOrd (i j : Fin s) := gap_le (by omega : 0 < 2*b) (h i j)
  obtain ⟨w,hlw,hwr,eL,eR⟩ := interval_match b (f l) v (f r) (g l) (g r) hlv hvr
    ((hOrd l r).mp (hlv.trans hvr)) (h l r).1
  refine ⟨w, hwr.trans_lt (hg r), fun i => ?_⟩
  by_cases hv : f i ≤ v
  · have hf := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
    have hi' := (hOrd i l).mp hf
    have hcap := (gap_cap (by omega : b ≤ 2*b) (h i l)).1
    refine ⟨?_,by omega⟩
    have e₁ : v - f i = (f l - f i) + (v - f l) := by omega
    have e₂ : w - g i = (g l - g i) + (w - g l) := by omega
    rw [e₁,e₂]
    exact gap_plus b _ _ _ _ hcap eL
  · have hv' : v ≤ f i := by omega
    have hf := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩)
    have hi' := (hOrd r i).mp hf
    have hcap := (gap_cap (by omega : b ≤ 2*b) (h r i)).1
    refine ⟨by omega,?_⟩
    have e₁ : f i - v = (f i - f r) + (f r - v) := by omega
    have e₂ : g i - w = (g i - g r) + (g r - w) := by omega
    rw [e₁,e₂]
    exact gap_plus b _ _ _ _ hcap eR

theorem rewrite_same {n s a v : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (hv : v < n) :
    dig n (setDig n s a v) a = v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [dig, Nat.add_sub_cancel, Nat.succ_eq_add_one]
  rw [set_quot n s k v hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

theorem rewrite_distinct {n s a b v : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hv : v < n) : dig n (setDig n s a v) b = dig n s b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [dig,Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
  by_cases hk : k < j
  · have hpow : n^j = n^(k+1) * n^(j-(k+1)) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, set_hi n s k v hn hv, Nat.div_div_eq_div_mul]
  · have hdiv : n^(j+1) ∣ n^k := by
      refine ⟨n^(k-(j+1)),?_⟩
      rw [← pow_add]
      congr 1
      omega
    have cut : setDig n s (k+1) v % n^(j+1) = s % n^(j+1) := by
      rw [set_normal,Nat.add_mod, Nat.mod_mod_of_dvd _ hdiv,
        Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _)), Nat.add_zero, Nat.mod_mod]
    have digTh (t : ℕ) : t / n^j % n = (t % n^(j+1)) / n^j := by
      rw [Nat.mod_pow_succ,Nat.add_mul_div_left _ _ (pow_pos hn _),
        Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hn _)), Nat.zero_add]
    rw [digTh _, cut, ← digTh]

def coord (n r s : ℕ) (i : Fin (r+2)) : ℕ :=
  if i.val = 0 then 0 else if i.val = r+1 then n-1 else dig n s i.val

def Z (n m r k s t : ℕ) : Prop :=
  s < n^r ∧ t < m^r ∧
    ∀ i j : Fin (r+2), Gap (2^(k+1)) (coord n r s i) (coord n r s j) (coord m r t i) (coord m r t j)

theorem Zflip {n m r k s t : ℕ} : Z n m r k s t → Z m n r k t s :=
  fun h => ⟨h.2.1,h.1,fun i j => ⟨(h.2.2 i j).1.symm,(h.2.2 i j).2.symm⟩⟩

theorem Zdown {n m r k K s t : ℕ} (hK : k ≤ K) (h : Z n m r K s t) : Z n m r k s t :=
  ⟨h.1,h.2.1,fun i j => gap_cap
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega)) (h.2.2 i j)⟩

theorem coord_lt {n r s : ℕ} (hn : 0 < n) (i : Fin (r+2)) : coord n r s i < n := by
  unfold coord
  split
  · exact hn
  split
  · omega
  · exact Nat.mod_lt _ hn

theorem forth {n m r k s t a v : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hz : Z n m r (k+1) s t) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    ∃ w < m, Z n m r k (setDig n s a v) (setDig m t a w) := by
  have h : ∀ i j : Fin (r+2), Gap (2*2^(k+1)) (coord n r s i) (coord n r s j) (coord m r t i) (coord m r t j) := by
    intro i j
    have cap : 2^((k+1)+1) = 2*2^(k+1) := by rw [pow_succ]; exact Nat.mul_comm _ _
    exact cap ▸ hz.2.2 i j
  obtain ⟨w,hw,hs⟩ := extend_gap (coord n r s) (coord m r t) (coord_lt hm)
    (by positivity) h v
    ⟨⟨0,by omega⟩,by simp [coord]⟩
    ⟨⟨r+1,by omega⟩,by simp [coord, show r+1 ≠ 0 by omega]; omega⟩
  have sz {N q z : ℕ} (hN : 0 < N) (hq : q < N^r) (hZ : z < N) :
      setDig N q a z < N^r := by
    have eq : a-1+1=a := by omega
    simpa only [eq] using set_lt N r q (a-1) z hN (by omega) hq hZ
  have c_rw {N q z : ℕ} (hN : 0 < N) (hZ : z < N) (i : Fin (r+2)) :
      coord N r (setDig N q a z) i = if i.val = a then z else coord N r q i := by
    by_cases he : i.val = a
    · simp only [coord,he,show a ≠ 0 by omega,show a ≠ r+1 by omega,ite_false,ite_true]
      exact rewrite_same hN ha hZ
    · by_cases h0 : i.val = 0
      · simp [coord,h0,show 0 ≠ a by omega]
      · by_cases hlast : i.val = r+1
        · simp [coord,hlast,show r+1 ≠ a by omega]
        · simp only [coord,he,h0,hlast,ite_false]
          exact rewrite_distinct hN ha (by omega) (fun e => he e.symm) hZ
  refine ⟨w,hw,sz hn hz.1 hv,sz hm hz.2.1 hw,?_⟩
  intro i j
  simp only [c_rw hn hv, c_rw hm hw]
  by_cases hi : i.val = a <;> by_cases hj : j.val = a
  · simp [hi,hj,Gap]
  · simpa [hi,hj] using gap_swap (hs j)
  · simpa [hi,hj] using hs i
  · simpa [hi,hj] using (Zdown (k := k) (by omega) hz).2.2 i j

theorem initialZ {n m r k : ℕ} (hn : 2^(k+1) ≤ n-1) (hm : 2^(k+1) ≤ m-1) : Z n m r k 0 0 := by
  have hp : 0 < 2^(k+1) := by positivity
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  refine ⟨by positivity,by positivity,?_⟩
  intro i j
  have shape (N : ℕ) (i : Fin (r+2)) : coord N r 0 i = if i.val = r+1 then N-1 else 0 := by
    by_cases h : i.val = r+1
    · simp [coord,h,show r+1 ≠ 0 by omega]
    · simp [coord,h,dig]
  simp only [shape]
  by_cases hi : i.val = r+1 <;> by_cases hj : j.val = r+1 <;>
    simp [hi,hj,Gap,min_eq_right hn,min_eq_right hm]

theorem total_left {n m r d : ℕ} (hn : 0 < n) (hm : 0 < m) (init : Z n m r (d+r) 0 0)
    (s : ℕ) (hs : s < n^r) : ∃ t, Z n m r d s t := by
  have step (j : ℕ) (hj : j ≤ r) :
      ∃ u t, Z n m r (d+(r-j)) u t ∧ u % n^j = s % n^j := by
    induction j with
    | zero => exact ⟨0,0,by simpa using init,by simp [Nat.mod_one]⟩
    | succ j ih =>
      obtain ⟨u,t,hu,he⟩ := ih (by omega)
      have hcap : d+(r-j) = d+(r-(j+1))+1 := by omega
      rw [hcap] at hu
      have hv : s/n^j % n < n := Nat.mod_lt _ hn
      obtain ⟨w,hw,hz⟩ := forth hn hm hu (show 1 ≤ j+1 by omega) hj hv
      refine ⟨_,_,hz,?_⟩
      rw [replaceLow n _ j _ hn hv,he,Nat.mod_pow_succ]
  obtain ⟨u,t,hu,he⟩ := step r le_rfl
  rw [Nat.mod_eq_of_lt hu.1,Nat.mod_eq_of_lt hs] at he
  exact ⟨t,by simpa [he] using hu⟩


def Wheel (n u v : ℕ) : Prop :=
  (u = 0 ∧ 0 < v) ∨ (v = 0 ∧ 0 < u) ∨
    (0 < u ∧ 0 < v ∧ (u+1=v ∨ v+1=u ∨ (u=1 ∧ v=n-1) ∨ (v=1 ∧ u=n-1)))

theorem wheel_symm (n u v : ℕ) : Wheel n u v ↔ Wheel n v u := by unfold Wheel; tauto

theorem wheel_visible {B n m u v x y : ℕ} (hB : 2 ≤ B)
    (h0u : Gap B 0 u 0 x) (h0v : Gap B 0 v 0 y)
    (hLu : Gap B u (n-1) x (m-1)) (hLv : Gap B v (n-1) y (m-1))
    (huv : Gap B u v x y) : Wheel n u v ↔ Wheel m x y := by
  have z₁ : u = 0 ↔ x = 0 := by have h := h0u.1; omega
  have z₂ : v = 0 ↔ y = 0 := by have h := h0v.1; omega
  have a₁ : 0 < u ↔ 0 < x := by omega
  have a₂ : 0 < v ↔ 0 < y := by omega
  have b₁ : u = 1 ↔ x = 1 := by have h := h0u.1; omega
  have b₂ : v = 1 ↔ y = 1 := by have h := h0v.1; omega
  have l₁ : u = n-1 ↔ x = m-1 := by obtain ⟨a,b⟩ := hLu; omega
  have l₂ : v = n-1 ↔ y = m-1 := by obtain ⟨a,b⟩ := hLv; omega
  have s₁ : u+1 = v ↔ x+1 = y := by have h := huv.1; omega
  have s₂ : v+1 = u ↔ y+1 = x := by have h := huv.2; omega
  simp only [Wheel,z₁,z₂,a₁,a₂,b₁,b₂,l₁,l₂,s₁,s₂]

theorem choose_add_one (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

theorem pair_lt_eq {u v : ℕ} (h : u < v) : pairIdx u v = v.choose 2 + u := by
  simp [pairIdx, min_eq_left h.le, max_eq_right h.le, Nat.choose_two_right]

theorem pair_lt_bound {n u v : ℕ} (h : u < v) (hv : v < n) : pairIdx u v < n.choose 2 := by
  rw [pair_lt_eq h]
  exact (Nat.add_lt_add_left h _).trans_le
    (choose_add_one v ▸ Nat.choose_le_choose 2 hv)

theorem pair_inj {u v x y : ℕ} (h : u < v) (h' : x < y) (e : pairIdx u v = pairIdx x y) :
    u = x ∧ v = y := by
  rw [pair_lt_eq h,pair_lt_eq h'] at e
  have hv : v = y := by
    rcases lt_trichotomy v y with h₁|h₁|h₁
    · have h₂ := Nat.choose_le_choose 2 h₁
      rw [choose_add_one] at h₂
      omega
    · exact h₁
    · have h₂ := Nat.choose_le_choose 2 h₁
      rw [choose_add_one] at h₂
      omega
  exact ⟨by rw [hv] at e; omega,hv⟩

noncomputable def wheelMask (n : ℕ) : ℕ := by
  classical
  exact maskOf (n.choose 2) (fun t => decide (∃ a b : Fin n,
    a.val < b.val ∧ pairIdx a.val b.val = t ∧ Wheel n a.val b.val))

theorem adj_flip (m u v : ℕ) : adj m u v = adj m v u := by
  by_cases h : u = v
  · subst v
    rfl
  · have h₁ : (u != v) = true := bne_iff_ne.mpr h
    have h₂ : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [adj,pairIdx,h₁,h₂,min_comm u v,max_comm u v]

theorem adj_sorted {n u v : ℕ} (h : u < v) (hv : v < n) :
    adj (wheelMask n) u v = true ↔ Wheel n u v := by
  classical
  have hne : (u != v) = true := by simp [ne_of_lt h]
  unfold adj wheelMask
  rw [maskBit]
  simp only [pair_lt_bound h hv, hne, decide_true, Bool.true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,hab,hpair,hW⟩
    obtain ⟨ha,hb⟩ := pair_inj hab h hpair
    simpa [ha,hb] using hW
  · intro hw
    exact ⟨⟨u,h.trans hv⟩,⟨v,hv⟩,h,rfl,hw⟩

theorem adj_wheel {n u v : ℕ} (hn : 4 ≤ n) (hu : u < n) (hv : v < n) :
    adj (wheelMask n) u v = true ↔ Wheel n u v := by
  rcases lt_trichotomy u v with h|rfl|h
  · exact adj_sorted h hv
  · have h : ¬ Wheel n u u := by unfold Wheel; omega
    simp [adj,h]
  · rw [adj_flip]
    exact (adj_sorted h hu).trans (wheel_symm n v u)

def packColor : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 3 * packColor n (fun j => f (j+1))

theorem pack_lt {n : ℕ} (f : ℕ → ℕ) (h : ∀ j < n, f j < 3) : packColor n f < 3^n := by
  induction n generalizing f with
  | zero => simp [packColor]
  | succ n ih =>
    have ht := ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega))
    have h0 := h 0 (by omega)
    simp only [packColor,pow_succ]
    omega

theorem pack_dig {n : ℕ} (f : ℕ → ℕ) (hf : ∀ j < n, f j < 3) {i : ℕ} (hi : i < n) :
    dig 3 (packColor n f) (i+1) = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have hf0 := hf 0 (by omega)
    cases i with
    | zero => simp [dig,packColor,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf0]
    | succ j =>
      have hg := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega)) (by omega : j < n)
      simp only [dig, Nat.add_sub_cancel, packColor, pow_succ, Nat.succ_eq_add_one] at *
      rw [Nat.mul_comm (3^j) 3, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0<3), Nat.div_eq_of_lt hf0, Nat.zero_add]
      exact hg

def paint (u : ℕ) : ℕ := if u=0 then 2 else u % 2

theorem paint_proper {n : ℕ} (hn : 4 ≤ n) (ho : n % 2 = 1) {u v : ℕ} (hw : Wheel n u v) :
    paint u ≠ paint v := by
  unfold Wheel at hw
  rcases hw with ⟨hu,hv⟩ | ⟨hv,hu⟩ | ⟨hu,hv,h⟩
  · rw [paint,paint,ite_eq_left hu,ite_eq_right (by omega : v ≠ 0)]
    omega
  · rw [paint,paint,ite_eq_left hv,ite_eq_right (by omega : u ≠ 0)]
    omega
  · simp only [paint,ite_eq_right (by omega : u ≠ 0),ite_eq_right (by omega : v ≠ 0)]
    rcases h with h|h|⟨h,h'⟩|⟨h,h'⟩ <;> omega

theorem wheel_odd {n : ℕ} (hn : 4 ≤ n) (ho : n % 2 = 1) :
    threeCol n (wheelMask n) = true := by
  have hsize (i : ℕ) (_ : i < n) : paint i < 3 := by unfold paint; split <;> omega
  apply List.any_eq_true.mpr
  refine ⟨packColor n paint,List.mem_range.mpr (pack_lt paint hsize),?_⟩
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  have hu' := List.mem_range.mp hu
  have hv' := List.mem_range.mp hv
  rw [pack_dig paint hsize hu',pack_dig paint hsize hv']
  cases h : adj (wheelMask n) u v
  · simp
  · have he := paint_proper hn ho ((adj_wheel hn hu' hv').mp h)
    simp [h,he]

theorem wheel_even {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0) :
    threeCol n (wheelMask n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
  let f (u : ℕ) := dig 3 c (u+1)
  have bound (u : ℕ) : f u < 3 := Nat.mod_lt _ (by decide)
  have proper {u v : ℕ} (hu : u < n) (hv : v < n) (hW : Wheel n u v) : f u ≠ f v := by
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hc u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
    have hA := (adj_wheel hn hu hv).mpr hW
    intro h
    change dig 3 c (u+1) = dig 3 c (v+1) at h
    simp [hA,h] at hp
  have avoid (u : ℕ) (hu : 0 < u) (hU : u < n) : f u ≠ f 0 :=
    proper hU (by omega) (Or.inr (Or.inl ⟨rfl,hu⟩))
  have next (u : ℕ) (hu : 0 < u) (hU : u+1 < n) : f u ≠ f (u+1) :=
    proper (by omega) hU (Or.inr (Or.inr ⟨hu,by omega,Or.inl rfl⟩))
  have repeat2 (u : ℕ) (hu : 0 < u) (hU : u+2 < n) : f u = f (u+2) := by
    have h₀ := bound 0
    have h₁ := bound u
    have h₂ := bound (u+1)
    have h₃ := bound (u+2)
    have h₄ := avoid u hu (by omega)
    have h₅ := avoid (u+1) (by omega) (by omega)
    have h₆ := avoid (u+2) (by omega) hU
    have h₇ := next u hu (by omega)
    have h₈ := next (u+1) (by omega) hU
    change f (u+1) ≠ f (u+2) at h₈
    omega
  have same (j : ℕ) (hj : 2*j+1 < n) : f (2*j+1) = f 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hp := repeat2 (2*j+1) (by omega) (by omega)
      have eq : 2*(j+1)+1 = (2*j+1)+2 := by omega
      rw [eq, ← hp]
      exact ih (by omega)
  have hlast : n-1 = 2*(n/2-1)+1 := by omega
  have hSame : f (n-1) = f 1 := by rw [hlast]; exact same _ (by omega)
  exact (proper (u := 1) (v := n-1) (by omega) (by omega)
    (Or.inr (Or.inr ⟨by omega,by omega,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩))) hSame.symm


theorem atom_seen {n m r k s t a b : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) (hz : Z n m r k s t)
    (ha : 1 ≤ a) (har : a ≤ r) (hb : 1 ≤ b) (hbr : b ≤ r) :
    ((dig n s a = dig n s b ↔ dig m t a = dig m t b) ∧
     (dig n s a < dig n s b ↔ dig m t a < dig m t b)) ∧
    adj (wheelMask n) (dig n s a) (dig n s b) = adj (wheelMask m) (dig m t a) (dig m t b) := by
  let ia : Fin (r+2) := ⟨a,by omega⟩
  let ib : Fin (r+2) := ⟨b,by omega⟩
  let z : Fin (r+2) := ⟨0,by omega⟩
  let l : Fin (r+2) := ⟨r+1,by omega⟩
  have ea (N q : ℕ) : coord N r q ia = dig N q a := by
    simp [coord,ia, show a ≠ 0 by omega, show a ≠ r+1 by omega]
  have eb (N q : ℕ) : coord N r q ib = dig N q b := by
    simp [coord,ib, show b ≠ 0 by omega, show b ≠ r+1 by omega]
  have ez (N q : ℕ) : coord N r q z = 0 := by simp [coord,z]
  have el (N q : ℕ) : coord N r q l = N-1 := by simp [coord,l,show r+1 ≠ 0 by omega]
  have hab := hz.2.2 ia ib
  have hcap : 2 ≤ 2^(k+1) := by
    rw [pow_succ]
    have h : 0 < (2 : ℕ)^k := by positivity
    omega
  have h₁ := gap_le (by omega : 0 < 2^(k+1)) hab
  have h₂ := gap_le (by omega : 0 < 2^(k+1)) (gap_swap hab)
  simp only [ea,eb] at h₁ h₂
  refine ⟨⟨by omega,by omega⟩,?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [adj_wheel (u := dig n s a) (v := dig n s b) hn (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
    adj_wheel (u := dig m t a) (v := dig m t b) hm (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  exact wheel_visible hcap
    (by simpa only [ez,ea] using hz.2.2 z ia)
    (by simpa only [ez,eb] using hz.2.2 z ib)
    (by simpa only [el,ea] using hz.2.2 ia l)
    (by simpa only [el,eb] using hz.2.2 ib l)
    (by simpa only [ea,eb] using hab)

theorem eval_round {n m r : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) (rules : List Rule)
    (hwf : WellFormed r true rules = true) (noprev : ∀ i : ℕ, Rule.prev i ∉ rules)
    (u v : List ℕ) :
    List.Forall₂ (Rel (n^r) (m^r) (Z n m r rules.length))
      (round n r (wheelMask n) rules u) (round m r (wheelMask m) rules v) := by
  let R (k : ℕ) := Rel (n^r) (m^r) (Z n m r k)
  have rg (k s t : ℕ) (h : Z n m r k s t) : s < n^r ∧ t < m^r := ⟨h.1,h.2.1⟩
  have lo {j k p q : ℕ} (h : j ≤ k) (h' : R j p q) : R k p q :=
    ⟨fun s t hz => h'.1 s t (Zdown h hz), h'.2⟩
  let X (c : List ℕ) (g : Rule) := c ++ [evalRule n r (wheelMask n) u c g]
  let Y (c : List ℕ) (g : Rule) := c ++ [evalRule m r (wheelMask m) v c g]
  have go (rs : List Rule) (j : ℕ) (a b : List ℕ)
      (wf : wfAux r rules.length true j rs = true) (prev : ∀ i : ℕ, Rule.prev i ∉ rs) (h : List.Forall₂ (R j) a b) :
      List.Forall₂ (R (j+rs.length)) (rs.foldl X a) (rs.foldl Y b) := by
    induction rs generalizing j a b with
    | nil => simpa using h
    | cons g gs ih =>
      rw [wfAux.eq_def, Bool.and_eq_true] at wf
      have wg := wf.1
      have hnew : R (j+1) (evalRule n r (wheelMask n) u a g) (evalRule m r (wheelMask m) v b g) := by
        cases g with
        | E p q =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at wg
          apply maskRel (rg (j+1))
          intro s t hz
          exact (atom_seen hn hm hz wg.1.1 wg.1.2 wg.2.1 wg.2.2).2
        | eq p q =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at wg
          apply maskRel (rg (j+1))
          intro s t hz
          apply Bool.eq_iff_iff.mpr
          simpa using (atom_seen hn hm hz wg.1.1 wg.1.2 wg.2.1 wg.2.2).1.1
        | lt p q =>
          simp only [Bool.true_and,Bool.and_eq_true,decide_eq_true_eq] at wg
          apply maskRel (rg (j+1))
          intro s t hz
          apply Bool.eq_iff_iff.mpr
          simpa using (atom_seen hn hm hz wg.1.1 wg.1.2 wg.2.1 wg.2.2).1.2
        | and p q => exact lo (Nat.le_succ _) (interRel (readRel h p) (readRel h q))
        | or p q => exact lo (Nat.le_succ _) (unionRel (readRel h p) (readRel h q))
        | not p => exact lo (Nat.le_succ _) (negRel (rg j) (readRel h p))
        | prev p => exact False.elim (prev p (by simp))
        | ex p i =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at wg
          apply maskRel (rg (j+1))
          intro s t hz
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true,List.mem_range]
          constructor
          · rintro ⟨x,hx,ht⟩
            obtain ⟨y,hy,hz'⟩ := forth (by omega : 0 < n) (by omega : 0 < m) hz wg.1.1 wg.1.2 hx
            exact ⟨y,hy,((readRel h i).1 _ _ hz').symm.trans ht⟩
          · rintro ⟨y,hy,ht⟩
            obtain ⟨x,hx,hz'⟩ := forth (by omega : 0 < m) (by omega : 0 < n) (Zflip hz) wg.1.1 wg.1.2 hy
            exact ⟨x,hx,((readRel h i).1 _ _ (Zflip hz')).trans ht⟩
      have he : List.Forall₂ (R (j+1)) a b := h.imp (fun _ _ hh => lo (Nat.le_succ j) hh)
      have hh := ih (j+1) (X a g) (Y b g) wf.2 (fun i hi => prev i (by simp [hi]))
        (List.rel_append he (.cons hnew .nil))
      simpa only [List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
  simpa only [R,X,Y,PEqualNP.UniformTemplate.round,Nat.zero_add] using
    go rules 0 [] [] (Bool.and_eq_true_iff.mp hwf).2 noprev .nil

theorem iter_round (n r m : ℕ) (rules : List Rule) (k : ℕ) (h : 0 < k) (s : List ℕ) :
    ∃ p, iter n r m rules k s = round n r m rules p := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨s,rfl⟩
    | succ k =>
      exact ih (by omega) (round n r m rules s)

theorem answer_same {n m r : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (rules : List Rule) (h : WellFormed r true rules = true)
    (hp : ∀ i : ℕ, Rule.prev i ∉ rules)
    (bn : 2^(rules.length+r+1) ≤ n-1) (bm : 2^(rules.length+r+1) ≤ m-1) :
    answer n r (wheelMask n) rules = answer m r (wheelMask m) rules := by
  have hlen : 0 < rules.length := by
    cases rules with
    | nil => simp [WellFormed] at h
    | cons _ _ => simp
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  obtain ⟨p,hp'⟩ := iter_round n r (wheelMask n) rules (rules.length*n^r)
    (Nat.mul_pos hlen (pow_pos hn' _)) (rules.map fun _ => 0)
  obtain ⟨q,hq'⟩ := iter_round m r (wheelMask m) rules (rules.length*m^r)
    (Nat.mul_pos hlen (pow_pos hm' _)) (rules.map fun _ => 0)
  have bits := readRel (eval_round hn hm rules h hp p q) rules.length
  apply Bool.eq_iff_iff.mpr
  simp only [answer,hp',hq',beq_iff_eq]
  rw [full bits.2.1,full bits.2.2]
  have seed := initialZ (r := r) (k := rules.length+r) bn bm
  have left := total_left hn' hm' seed
  have right := total_left hm' hn' (Zflip seed)
  constructor
  · intro h t ht
    obtain ⟨s,hz⟩ := right t ht
    exact (bits.1 s t (Zflip hz)).symm.trans (h s hz.2.1)
  · intro h s hs
    obtain ⟨t,hz⟩ := left s hs
    exact (bits.1 s t hz).trans (h t hz.2.1)


end PEqualNP.Outside.L_lib_25595_aux


theorem PEqualNP.Outside.L_lib_25595 :
    ∀ (r : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r true rules = true →
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∉ rules) →
  ∃ n m : ℕ, 1 ≤ n ∧
    PEqualNP.UniformTemplate.answer n r m rules ≠ PEqualNP.UniformTemplate.threeCol n m := by
  intro r rules h hp
  let k : ℕ := 2^(rules.length+r+1)+4
  let n : ℕ := 2*k+1
  let m : ℕ := n+1
  have hk : 4 ≤ k := Nat.le_add_left _ _
  have hn : 4 ≤ n := by change 4 ≤ 2*k+1; omega
  have hm : 4 ≤ m := by change 4 ≤ n+1; omega
  have bk : 2^(rules.length+r+1) ≤ k := Nat.le_add_right _ _
  have bn : 2^(rules.length+r+1) ≤ n-1 := by change _ ≤ (2*k+1)-1; omega
  have bm : 2^(rules.length+r+1) ≤ m-1 := by change _ ≤ (n+1)-1; omega
  have ho := L_lib_25595_aux.wheel_odd hn (by change (2*k+1)%2 = 1; omega : n % 2 = 1)
  have he := L_lib_25595_aux.wheel_even hm (by change (2*k+1+1)%2 = 0; omega : m % 2 = 0)
  have hs := L_lib_25595_aux.answer_same hn hm rules h hp bn bm
  by_cases hx : PEqualNP.UniformTemplate.answer n r (L_lib_25595_aux.wheelMask n) rules =
      PEqualNP.UniformTemplate.threeCol n (L_lib_25595_aux.wheelMask n)
  · refine ⟨m,L_lib_25595_aux.wheelMask m,by omega,?_⟩
    rw [← hs,hx,ho,he]
    decide
  · exact ⟨n,L_lib_25595_aux.wheelMask n,by omega,hx⟩
