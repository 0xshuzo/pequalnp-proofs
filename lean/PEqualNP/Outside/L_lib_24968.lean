import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24968_aux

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

theorem main :
    ∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
  PEqualNP.UniformTemplate.WellFormed r false rules = true →
  1 ≤ n → 1 ≤ n' →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∃ s t : ℕ, Z s t) →
  ∀ k : ℕ, (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n ^ r) - 1 ↔
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r m' rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n' ^ r) - 1) := by
  intro r n n' m m' rules Z wf hn hn' ran atoms forth back seed k
  let R := Rel (n^r) (n'^r) Z
  have oneRound (p q : List Nat) (prev : List.Forall₂ R p q) :
      List.Forall₂ R (round n r m rules p) (round n' r m' rules q) := by
    have go (rs : List Rule) (j : Nat) (x y : List Nat)
        (well : wfAux r rules.length false j rs = true) (cur : List.Forall₂ R x y) :
        List.Forall₂ R (rs.foldl (fun c w => c ++ [evalRule n r m p c w]) x)
          (rs.foldl (fun c w => c ++ [evalRule n' r m' q c w]) y) := by
      induction rs generalizing j x y with
      | nil => exact cur
      | cons g gs ih =>
        rw [wfAux.eq_def, Bool.and_eq_true] at well
        have vg := well.1
        have hxy : R (evalRule n r m p x g) (evalRule n' r m' q y g) := by
          cases g with
          | E a b =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at vg
            apply maskRel ran
            intro s t h
            exact (atoms s t h a b vg.1.1 vg.1.2 vg.2.1 vg.2.2).2
          | eq a b =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at vg
            apply maskRel ran
            intro s t h
            apply Bool.eq_iff_iff.mpr
            simpa using (atoms s t h a b vg.1.1 vg.1.2 vg.2.1 vg.2.2).1
          | lt a b => simp at vg
          | and a b => exact interRel (readRel cur a) (readRel cur b)
          | or a b => exact unionRel (readRel cur a) (readRel cur b)
          | not a => exact negRel ran (readRel cur a)
          | prev a => exact readRel prev a
          | ex a i =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at vg
            apply maskRel ran
            intro s t h
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, List.mem_range]
            constructor
            · rintro ⟨v,hv,hb⟩
              obtain ⟨w,hw,rel⟩ := forth s t h a v vg.1.1 vg.1.2 hv
              exact ⟨w,hw,((readRel cur i).1 _ _ rel).symm.trans hb⟩
            · rintro ⟨w,hw,hb⟩
              obtain ⟨v,hv,rel⟩ := back s t h a w vg.1.1 vg.1.2 hw
              exact ⟨v,hv,((readRel cur i).1 _ _ rel).trans hb⟩
        exact ih (j+1) _ _ well.2 (List.rel_append cur (.cons hxy .nil))
    exact go rules 0 [] [] (Bool.and_eq_true_iff.mp wf).2 .nil
  have allRounds (l : Nat) (p q : List Nat) (h : List.Forall₂ R p q) :
      List.Forall₂ R (iter n r m rules l p) (iter n' r m' rules l q) := by
    induction l generalizing p q with
    | zero => exact h
    | succ l ih => exact ih _ _ (oneRound p q h)
  have init (rs : List Rule) : List.Forall₂ R (rs.map fun _ => 0) (rs.map fun _ => 0) := by
    induction rs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (zeroRel _ _ _) ih
  have hl := leftTotal hn ran forth seed
  have hr : ∀ t < n'^r, ∃ s, Z s t :=
    leftTotal (Z := fun t s => Z s t) hn' (fun t s h => (ran s t h).symm)
      (fun t s h a w ha har hw => back s t h a w ha har hw)
      (by obtain ⟨s,t,h⟩ := seed; exact ⟨t,s,h⟩)
  have bit := readRel (allRounds k _ _ (init rules)) rules.length
  change Rel (n^r) (n'^r) Z _ _ at bit
  rw [full bit.2.1, full bit.2.2]
  constructor
  · intro h t ht
    obtain ⟨s,hs⟩ := hr t ht
    exact (bit.1 s t hs).symm.trans (h s (ran s t hs).1)
  · intro h s hs
    obtain ⟨t,ht⟩ := hl s hs
    exact (bit.1 s t ht).trans (h t (ran s t ht).2)

end PEqualNP.Outside.L_lib_24968_aux

theorem PEqualNP.Outside.L_lib_24968 :
    ∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
  PEqualNP.UniformTemplate.WellFormed r false rules = true →
  1 ≤ n → 1 ≤ n' →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∃ s t : ℕ, Z s t) →
  ∀ k : ℕ, (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n ^ r) - 1 ↔
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r m' rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n' ^ r) - 1) := by
  exact PEqualNP.Outside.L_lib_24968_aux.main
