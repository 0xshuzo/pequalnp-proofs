import Mathlib
namespace DisjointTriangleColor
def dig (n c pos : Nat) := (c / n^(pos-1)) % n
def pairIdx (u v : Nat) := max u v * (max u v - 1) / 2 + min u v
def adj (m u v : Nat) := (u != v) && m.testBit (pairIdx u v)
def threeCol (n m : Nat) := (List.range (3^n)).any fun code =>
  (List.range n).all fun i => (List.range n).all fun j =>
    !(adj m i j && dig 3 code (i+1) == dig 3 code (j+1))

private def word (c i : ℕ) := c / 3 ^ i % 3

private theorem encode : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i < 3) →
    ∃ c < 3^n, ∀ i < n, word c i = f i := by
  intro n
  induction n with
  | zero =>
    intro f h
    exact ⟨0,by simp,by omega⟩
  | succ n ih =>
    intro f h
    obtain ⟨c,hc,digits⟩ := ih (fun i => f (i+1)) (fun i => h (i+1))
    have low := h 0
    refine ⟨f 0 + 3*c,?_,?_⟩
    · rw [pow_succ]; omega
    · intro i hi
      cases i with
      | zero => simp [word,Nat.add_mod,Nat.mod_eq_of_lt low]
      | succ i =>
        unfold word
        rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt low,zero_add]
        exact digits i (by omega)

private theorem veto (a : Bool) (x y : ℕ) :
    (!(a && (x == y))) = true ↔ (a = true → x ≠ y) := by
  cases a <;> simp

private theorem decode (n m : ℕ) : threeCol n m = true ↔
    ∃ c < 3^n, ∀ u < n, ∀ v < n, adj m u v = true → word c u ≠ word c v := by
  simp only [threeCol,List.any_eq_true,List.mem_range,List.all_eq_true,veto,dig,word,Nat.add_sub_cancel]

private theorem sem (n m : ℕ) : threeCol n m = true ↔
    ∃ f : ℕ → ℕ, (∀ i, f i < 3) ∧ (∀ u < n, ∀ v < n, adj m u v = true → f u ≠ f v) := by
  rw [decode]
  constructor
  · rintro ⟨c,_,proper⟩
    exact ⟨word c,fun i => Nat.mod_lt _ (by decide),proper⟩
  · rintro ⟨f,range,proper⟩
    obtain ⟨c,hc,rep⟩ := encode n f range
    exact ⟨c,hc,fun u hu v hv e => by rw [rep u hu,rep v hv]; exact proper u hu v hv e⟩

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private theorem tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : edgeIdx i1 j1 = edgeIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  unfold edgeIdx at heq
  by_cases hj : j1 = j2
  · subst hj; exact ⟨by omega, rfl⟩
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j1 + 1) * j1 / 2 ≤ j2 * (j2 - 1) / 2 := by
        have := tri_mono (a := j1 + 1) (b := j2) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega
    · have hle : (j2 + 1) * j2 / 2 ≤ j1 * (j1 - 1) / 2 := by
        have := tri_mono (a := j2 + 1) (b := j1) (by omega)
        simpa using this
      rw [tri_succ] at hle
      omega

private theorem idx {u v : ℕ} (h : u ≤ v) : pairIdx u v = edgeIdx u v := by
  simp [pairIdx,edgeIdx,min_eq_left h,max_eq_right h]

private def enlarged (n m : ℕ) := m ||| (1 <<< pairIdx n (n+1)) |||
    (1 <<< pairIdx (n+1) (n+2)) ||| (1 <<< pairIdx n (n+2))

private theorem bits (n m u v : ℕ) : (enlarged n m).testBit (pairIdx u v) = true ↔
    m.testBit (pairIdx u v) = true ∨ pairIdx u v = pairIdx n (n+1) ∨
      pairIdx u v = pairIdx (n+1) (n+2) ∨ pairIdx u v = pairIdx n (n+2) := by
  simp only [enlarged,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq]
  grind

private def extColor (n : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < n then f i else (i-n)%3

private theorem extension_proper {n m : ℕ} (hm : m < 2 ^ (n*(n-1)/2))
    (f : ℕ → ℕ) (proper : ∀ u < n, ∀ v < n, adj m u v = true → f u ≠ f v)
    {u v : ℕ} (h : u<v) (edge : adj (enlarged n m) u v = true) :
    extColor n f u ≠ extColor n f v := by
  have both : (u != v) = true ∧ (enlarged n m).testBit (pairIdx u v) = true := by
    simpa only [adj,Bool.and_eq_true] using edge
  have b := both.2
  rcases (bits n m u v).mp b with orig | e | e | e
  · have hv : v<n := by
      by_contra hv
      have lower := tri_mono (a:=n) (b:=v) (by omega)
      have bound : n*(n-1)/2 ≤ pairIdx u v := by rw [idx h.le]; unfold edgeIdx; omega
      have no := Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) bound))
      simp [orig] at no
    have hu : u<n := by omega
    have old : adj m u v = true := by simp [adj,orig,ne_of_lt h]
    simpa [extColor,hu,hv] using proper u hu v hv old
  · rw [idx h.le,idx (show n ≤ n+1 by omega)] at e
    obtain ⟨rfl,rfl⟩ := edgeIdx_inj h (by omega) e
    simp [extColor]
  · rw [idx h.le,idx (show n+1 ≤ n+2 by omega)] at e
    obtain ⟨rfl,rfl⟩ := edgeIdx_inj h (by omega) e
    simp [extColor]
  · rw [idx h.le,idx (show n ≤ n+2 by omega)] at e
    obtain ⟨rfl,rfl⟩ := edgeIdx_inj h (by omega) e
    simp [extColor]

theorem equivalent (n m : ℕ) (hm : m < 2^(n*(n-1)/2)) :
    threeCol (n+3) (enlarged n m) = threeCol n m := by
  have boolEq (a b : Bool) : (a = true ↔ b = true) → a = b := by
    cases a <;> cases b <;> simp
  apply boolEq
  rw [sem,sem]
  constructor
  · rintro ⟨f,lo,good⟩
    refine ⟨f,lo,?_⟩
    intro u hu v hv edge
    have parts : (u != v) = true ∧ m.testBit (pairIdx u v) = true := by
      simpa only [adj,Bool.and_eq_true] using edge
    apply good u (by omega) v (by omega)
    simpa only [adj,Bool.and_eq_true] using And.intro parts.1 ((bits n m u v).mpr (Or.inl parts.2))
  · rintro ⟨f,lo,good⟩
    refine ⟨extColor n f,?_,?_⟩
    · intro i; unfold extColor; split
      · exact lo _
      · exact Nat.mod_lt _ (by decide)
    · intro u hu v hv edge
      rcases lt_trichotomy u v with uv | rfl | vu
      · exact extension_proper hm f good uv edge
      · simp [adj] at edge
      · refine Ne.symm (extension_proper hm f good vu ?_)
        simpa [adj,pairIdx,min_eq_left vu.le,min_eq_right vu.le,max_eq_left vu.le,
          max_eq_right vu.le,ne_of_lt vu,Ne.symm (ne_of_lt vu)] using edge

end DisjointTriangleColor
