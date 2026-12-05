import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_25038_aux

open PEqualNP.UniformTemplate

theorem singletonBit (i t : ℕ) :
    Nat.testBit (1 <<< i) t = true ↔ t = i := by
  have hone (j : ℕ) : Nat.testBit 1 j = decide (j = 0) := by
    cases j with
    | zero => rfl
    | succ j =>
      have hpow : 1 < (2 : ℕ) ^ (j + 1) := by
        have hp : 0 < (2 : ℕ) ^ j := by positivity
        rw [pow_succ]
        omega
      have hb : Nat.testBit 1 (j + 1) = false :=
        Nat.testBit_eq_false_of_lt hpow
      rw [hb]
      simp
  rw [Nat.testBit_shiftLeft, hone]
  by_cases h : i ≤ t
  · by_cases e : t = i
    · subst t
      simp
    · have hd : t - i ≠ 0 := by omega
      simp [*]
  · have e : t ≠ i := by omega
    simp [*]

theorem maskFoldBit (p : ℕ → Bool) (xs : List ℕ) (acc t : ℕ) :
    Nat.testBit (xs.foldl (fun w i => if p i then w ||| (1 <<< i) else w) acc) t =
        true ↔
      Nat.testBit acc t = true ∨ (t ∈ xs ∧ p t = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p i = true
    · have hstep : (if p i then acc ||| (1 <<< i) else acc) =
          acc ||| (1 <<< i) := by simp [h]
      rw [hstep, Nat.testBit_or, Bool.or_eq_true, singletonBit]
      by_cases e : t = i
      · subst t
        simp [*]
      · simp [*]
    · have hstep : (if p i then acc ||| (1 <<< i) else acc) = acc := by
        simp [h]
      rw [hstep]
      by_cases e : t = i
      · subst t
        simp [*]
      · simp [*]

theorem maskBitAt {N t : ℕ} {p : ℕ → Bool} (ht : t < N) :
    Nat.testBit (maskOf N p) t = true ↔ p t = true := by
  unfold maskOf
  rw [maskFoldBit]
  simp [ht]

theorem landBit (a b t : ℕ) :
    Nat.testBit (Nat.land a b) t = true ↔
      Nat.testBit a t = true ∧ Nat.testBit b t = true := by
  change Nat.testBit (a &&& b) t = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

theorem digOne (n t : ℕ) : dig n t 1 = t % n := by
  norm_num [dig]

theorem digTwo (n t : ℕ) : dig n t 2 = (t / n) % n := by
  norm_num [dig]

theorem coordinates {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    dig n t 1 < n ∧ dig n t 2 < n ∧
      t = dig n t 2 * n + dig n t 1 := by
  have hdiv : t / n < n :=
    (Nat.div_lt_iff_lt_mul hn).2 (by rwa [pow_two] at ht)
  rw [digOne, digTwo, Nat.mod_eq_of_lt hdiv]
  refine ⟨Nat.mod_lt _ hn, hdiv, ?_⟩
  have h := Nat.mod_add_div t n
  rw [Nat.mul_comm n (t / n)] at h
  omega

theorem encodedCoordinates {n u v : ℕ} (hn : 0 < n) (hu : u < n) (hv : v < n) :
    v * n + u < n ^ 2 ∧ dig n (v * n + u) 1 = u ∧ dig n (v * n + u) 2 = v := by
  have hlow : v * n ≤ v * n + u := by omega
  have hhigh : v * n + u < (v + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : (v * n + u) / n = v := by
    have hlo := (Nat.le_div_iff_mul_le hn).2 hlow
    have hhi := (Nat.div_lt_iff_lt_mul hn).2 hhigh
    omega
  have hrem := Nat.mod_add_div (v * n + u) n
  rw [hdiv, Nat.mul_comm n v] at hrem
  have hmod : (v * n + u) % n = u := by omega
  have hle : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two]
    exact lt_of_lt_of_le hhigh hle
  · rw [digOne, hmod]
  · rw [digTwo, hdiv, Nat.mod_eq_of_lt hv]

theorem replaceOne {n t v : ℕ} (hn : 0 < n) (ht : t < n ^ 2) (hv : v < n) :
    setDig n t 1 v < n ^ 2 ∧
      dig n (setDig n t 1 v) 1 = v ∧
      dig n (setDig n t 1 v) 2 = dig n t 2 := by
  obtain ⟨_, h₂, htuple⟩ := coordinates hn ht
  have hform : setDig n t 1 v = t - dig n t 1 + v := by
    norm_num [setDig]
  have hset : setDig n t 1 v = dig n t 2 * n + v := by
    rw [hform]
    omega
  rw [hset]
  exact encodedCoordinates hn hv h₂

theorem replaceTwo {n t v : ℕ} (hn : 0 < n) (ht : t < n ^ 2) (hv : v < n) :
    setDig n t 2 v < n ^ 2 ∧
      dig n (setDig n t 2 v) 1 = dig n t 1 ∧
      dig n (setDig n t 2 v) 2 = v := by
  obtain ⟨h₁, _, htuple⟩ := coordinates hn ht
  have hform : setDig n t 2 v = t - dig n t 2 * n + v * n := by
    norm_num [setDig]
  have hset : setDig n t 2 v = v * n + dig n t 1 := by
    rw [hform]
    omega
  rw [hset]
  exact encodedCoordinates hn h₁ hv

theorem adjSwap (m u v : ℕ) : adj m u v = adj m v u := by
  have hb : (u != v) = (v != u) := by
    change (!(u == v)) = (!(v == u))
    by_cases h : u = v
    · subst v
      rfl
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  have hp : pairIdx u v = pairIdx v u := by
    unfold pairIdx
    rw [min_comm u v, max_comm u v]
  unfold adj
  rw [hb, hp]

def rules : List Rule :=
  [.eq 2 2, .lt 2 1, .E 1 2, .and 2 3, .and 1 4, .ex 2 5,
    .lt 1 2, .and 3 7, .and 6 8, .ex 1 9]

def firstRel (n : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => dig n t 2 == dig n t 2

def descendingRel (n : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => decide (dig n t 2 < dig n t 1)

def edgeRel (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => adj m (dig n t 1) (dig n t 2)

def smallerEdgeRel (n m : ℕ) : ℕ :=
  Nat.land (firstRel n) (Nat.land (descendingRel n) (edgeRel n m))

def earlierNeighborRel (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v =>
    Nat.testBit (smallerEdgeRel n m) (setDig n t 2 v)

def ascendingRel (n : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => decide (dig n t 1 < dig n t 2)

def candidateRel (n m : ℕ) : ℕ :=
  Nat.land (earlierNeighborRel n m) (Nat.land (edgeRel n m) (ascendingRel n))

def resultRel (n m : ℕ) : ℕ :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v =>
    Nat.testBit (candidateRel n m) (setDig n t 1 v)

theorem smallerEdgeBit {n m t : ℕ} (ht : t < n ^ 2) :
    Nat.testBit (smallerEdgeRel n m) t = true ↔
      dig n t 2 < dig n t 1 ∧ adj m (dig n t 1) (dig n t 2) = true := by
  unfold smallerEdgeRel
  rw [landBit, landBit]
  unfold firstRel descendingRel edgeRel
  rw [maskBitAt ht, maskBitAt ht, maskBitAt ht]
  simp

theorem earlierNeighborBit {n m t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    Nat.testBit (earlierNeighborRel n m) t = true ↔
      ∃ b : ℕ, b < dig n t 1 ∧ adj m (dig n t 1) b = true := by
  unfold earlierNeighborRel
  rw [maskBitAt ht, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hbit⟩
    obtain ⟨hq, h₁, h₂⟩ := replaceTwo hn ht (List.mem_range.mp hb)
    have h := (smallerEdgeBit hq).mp hbit
    rw [h₁, h₂] at h
    exact ⟨b, h⟩
  · rintro ⟨b, hb, hedge⟩
    have hbn : b < n := lt_trans hb (coordinates hn ht).1
    obtain ⟨hq, h₁, h₂⟩ := replaceTwo hn ht hbn
    refine ⟨b, List.mem_range.mpr hbn, (smallerEdgeBit hq).mpr ?_⟩
    rw [h₁, h₂]
    exact ⟨hb, hedge⟩

theorem candidateBit {n m t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    Nat.testBit (candidateRel n m) t = true ↔
      (∃ b : ℕ, b < dig n t 1 ∧ adj m (dig n t 1) b = true) ∧
        adj m (dig n t 1) (dig n t 2) = true ∧ dig n t 1 < dig n t 2 := by
  unfold candidateRel
  rw [landBit, landBit, earlierNeighborBit hn ht]
  unfold edgeRel ascendingRel
  rw [maskBitAt ht, maskBitAt ht]
  simp

theorem resultBit {n m t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    Nat.testBit (resultRel n m) t = true ↔
      ∃ a b : ℕ, b < a ∧ a < dig n t 2 ∧
        adj m (dig n t 2) a = true ∧ adj m a b = true := by
  unfold resultRel
  rw [maskBitAt ht, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hbit⟩
    obtain ⟨hq, h₁, h₂⟩ := replaceOne hn ht (List.mem_range.mp ha)
    have h := (candidateBit hn hq).mp hbit
    rw [h₁, h₂] at h
    obtain ⟨⟨b, hba, hab⟩, hax, hlt⟩ := h
    exact ⟨a, b, hba, hlt, (adjSwap m a (dig n t 2)).symm.trans hax, hab⟩
  · rintro ⟨a, b, hba, hlt, hxa, hab⟩
    have han : a < n := lt_trans hlt (coordinates hn ht).2.1
    obtain ⟨hq, h₁, h₂⟩ := replaceOne hn ht han
    refine ⟨a, List.mem_range.mpr han, (candidateBit hn hq).mpr ?_⟩
    rw [h₁, h₂]
    exact ⟨⟨b, hba, hab⟩, (adjSwap m a (dig n t 2)).trans hxa, hlt⟩

set_option maxHeartbeats 800000 in
theorem roundLast (n m : ℕ) (prv : List ℕ) :
    getRel (PEqualNP.UniformTemplate.round n 2 m rules prv) 10 = resultRel n m := by
  rfl

theorem iterLast (n m j : ℕ) (prv : List ℕ) :
    getRel (iter n 2 m rules (j + 1) prv) 10 = resultRel n m := by
  induction j generalizing prv with
  | zero =>
    exact roundLast n m prv
  | succ j ih =>
    exact ih (PEqualNP.UniformTemplate.round n 2 m rules prv)

end PEqualNP.Outside.L_lib_25038_aux

theorem PEqualNP.Outside.L_lib_25038 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 2 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.and 1 4, PEqualNP.UniformTemplate.Rule.ex 2 5, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.and 6 8, PEqualNP.UniformTemplate.Rule.ex 1 9]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 10) t = true ↔
      ∃ a b : ℕ, b < a ∧ a < (PEqualNP.UniformTemplate.dig n t 2) ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) a = true ∧ PEqualNP.UniformTemplate.adj m a b = true)) := by
  intro n m k hn hk T s t ht
  let rules := PEqualNP.Outside.L_lib_25038_aux.rules
  change Nat.testBit
    (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 2 m rules k (rules.map fun _ => 0)) 10) t =
        true ↔ _
  have hk' : k - 1 + 1 = k := by omega
  have hlast := PEqualNP.Outside.L_lib_25038_aux.iterLast n m (k - 1)
    (rules.map fun _ => 0)
  rw [hk'] at hlast
  rw [hlast]
  exact PEqualNP.Outside.L_lib_25038_aux.resultBit (by omega) ht
