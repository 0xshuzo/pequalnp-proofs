import Mathlib
namespace EncodedGraphColor
def dig (n c pos : Nat) := (c / n^(pos-1)) % n
def pairIdx (u v : Nat) := max u v * (max u v - 1) / 2 + min u v
def adj (m u v : Nat) := (u != v) && m.testBit (pairIdx u v)

def colorable (q n m : Nat) : Bool := (List.range (q ^ n)).any fun c =>
  (List.range n).all fun u => (List.range n).all fun v =>
    !(adj m u v && dig q c (u+1) == dig q c (v+1))

private def word (q c i : ℕ) := c / q ^ i % q

private theorem encode {q : ℕ} (hq : 0 < q) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i < q) →
    ∃ c < q^n, ∀ i < n, word q c i = f i := by
  intro n
  induction n with
  | zero =>
    intro f h
    exact ⟨0, by simp, by omega⟩
  | succ n ih =>
    intro f h
    obtain ⟨c,hc,digits⟩ := ih (fun i => f (i+1)) (fun i => h (i+1))
    have low := h 0
    refine ⟨f 0 + q*c,?_,?_⟩
    · calc f 0 + q*c < q + q*c := Nat.add_lt_add_right low _
           _ = (c+1)*q := by ring
           _ ≤ q^n*q := Nat.mul_le_mul_right q (by omega)
           _ = _ := (pow_succ q n).symm
    · intro i hi
      cases i with
      | zero => simp [word,Nat.add_mod,Nat.mod_eq_of_lt low]
      | succ i =>
        unfold word
        rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt low,zero_add]
        exact digits i (by omega)

private theorem veto (a : Bool) (x y : ℕ) :
    (!(a && (x == y))) = true ↔ (a = true → x ≠ y) := by
  cases a <;> simp

private theorem decode (q n m : ℕ) : colorable q n m = true ↔
    ∃ c < q^n, ∀ u < n, ∀ v < n, adj m u v = true → word q c u ≠ word q c v := by
  simp only [colorable,List.any_eq_true,List.mem_range,List.all_eq_true,veto,dig,word,Nat.add_sub_cancel]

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

private theorem idx_lt_of_lt {i j n : ℕ} (h : i < j) (hn : j < n) :
    edgeIdx i j < n*(n-1)/2 := by
  have h₁ : edgeIdx i j < (j+1)*j/2 := by rw [tri_succ]; unfold edgeIdx; omega
  have h₂ := tri_mono (a:=j+1) (b:=n) (by omega)
  exact h₁.trans_le (by simpa using h₂)

def fullMask (n : Nat) := 2^(n*(n-1)/2) - 1

private theorem fullEdge {u v n : Nat} (hu : u < n) (hv : v < n) (h : u ≠ v) :
    adj (fullMask n) u v = true := by
  have bound : pairIdx u v < n*(n-1)/2 := by
    rcases lt_or_gt_of_ne h with lt | gt
    · simpa [pairIdx,edgeIdx,min_eq_left lt.le,max_eq_right lt.le] using idx_lt_of_lt lt hv
    · simpa [pairIdx,edgeIdx,min_eq_right gt.le,max_eq_left gt.le] using idx_lt_of_lt gt hu
  simp [adj,fullMask,Nat.testBit_two_pow_sub_one,bound,h]

private lemma eqDecide (a : Bool) (p : Prop) [Decidable p] (h : a = true ↔ p) : a = decide p := by
  cases a <;> by_cases hp : p <;> simp_all

theorem fullMask_colorable (q n : ℕ) : colorable q n (fullMask n) = decide (n ≤ q) := by
  cases q with
  | zero => cases n <;> simp [colorable]
  | succ k =>
    have pos : 0 < k+1 := by omega
    apply eqDecide
    rw [decode]
    constructor
    · rintro ⟨c,_,proper⟩
      let h (i : Fin n) : Fin (k+1) := ⟨word (k+1) c i.val, Nat.mod_lt _ pos⟩
      have inj : Function.Injective h := by
        intro i j same
        apply Fin.ext
        by_contra ne
        exact proper i.val i.isLt j.val j.isLt (fullEdge i.isLt j.isLt ne) (congrArg Fin.val same)
      simpa using Fintype.card_le_of_injective h inj
    · intro bound
      obtain ⟨c,hc,recovers⟩ := encode pos n (fun i => i%(k+1)) (fun i => Nat.mod_lt _ pos)
      refine ⟨c,hc,?_⟩
      intro u hu v hv edge
      rw [recovers u hu,recovers v hv,Nat.mod_eq_of_lt (hu.trans_le bound),
        Nat.mod_eq_of_lt (hv.trans_le bound)]
      intro he
      subst v
      simp [adj] at edge

theorem emptyMask_colorable (q n : ℕ) : colorable q n 0 = decide (n = 0 ∨ 0 < q) := by
  cases q with
  | zero => cases n <;> simp [colorable]
  | succ k =>
    rw [show decide (n = 0 ∨ 0 < k+1) = true by simp]
    apply (decode _ _ _).mpr
    exact ⟨0,pow_pos (by omega) _,fun u _ v _ edge => by simp [adj] at edge⟩

end EncodedGraphColor
