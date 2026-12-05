import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25460

private theorem toggle_add (x i : ℕ) (h : x.testBit i = false) :
    x ^^^ 2^i = x + 2^i := by
  induction i generalizing x with
  | zero =>
    simp only [pow_zero]
    apply Nat.xor_one_of_even
    rw [Nat.even_iff, Nat.mod_two_eq_zero_iff_testBit_zero]
    exact h
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    have hdiv : (x ^^^ 2^(i+1)) / 2 = x / 2 + 2^i := by
      rw [Nat.xor_div_two, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), ih _ h]
    have hmod := Nat.xor_mod_two_eq (m := x) (n := 2^(i+1))
    rw [pow_succ] at *
    omega

private def valid (N i x : ℕ) := x < 2^N ∧ x.testBit i = false ∧ x.testBit (i+1) = false

private theorem tog_valid {N i x p : ℕ} (hx : valid N i x) (hp : p<N)
    (hn : p ≠ i) (hn' : p ≠ i+1) : valid N i (x ^^^ 2^p) := by
  exact ⟨Nat.xor_lt_two_pow hx.1 (Nat.pow_lt_pow_right (by decide) hp),
    by simp [hn, hx.2.1],
    by simp [hn', hx.2.2]⟩

private def minor (N i : ℕ) (G : ℕ → ℂ) (A B : ℕ) :=
  ∀ g h, valid N i g → valid N i h →
    G (g ^^^ A) * G (h ^^^ B) = G (h ^^^ A) * G (g ^^^ B)

private def signAt (D p : ℕ) : ℂ := (-1 : ℂ)^(((Finset.range p).filter (fun q => D.testBit q = true)).card)

private theorem transfer (N i : ℕ) (G : ℕ → ℂ) (hi : i+1<N)
    (mg : ∀ x y, x < 2^N → y < 2^N → ∑ p ∈ Finset.range N,
      (if (x ^^^ y).testBit p = true then signAt (x ^^^ y) p * G (x ^^^ 2^p) * G (y ^^^ 2^p) else 0) = 0)
    (A B : ℕ) (hA : A < 2^N) (hB : B < 2^N) (mask : A ^^^ B = 2^i ^^^ 2^(i+1))
    (hm : minor N i G A B) :
    minor N i G (A ^^^ 2^i) (B ^^^ 2^i) := by
  intro g h hg hh
  let D := (g ^^^ h) ^^^ (A ^^^ B)
  have D1 : (g ^^^ A) ^^^ (h ^^^ B) = D := by unfold D; ac_rfl
  have D2 : (g ^^^ B) ^^^ (h ^^^ A) = D := by unfold D; ac_rfl
  have di : D.testBit i = true := by simp [D, mask, hg.2.1, hh.2.1]
  have dj : D.testBit (i+1) = true := by simp [D, mask, hg.2.2, hh.2.2]
  have sj : signAt D (i+1) = -signAt D i := by
    simp [signAt, Finset.range_add_one, Finset.filter_insert, di, Finset.card_insert_of_notMem,
      pow_succ]
  have sn : signAt D i ≠ 0 := by simp [signAt]
  have e1 := mg (g ^^^ A) (h ^^^ B) (Nat.xor_lt_two_pow hg.1 hA) (Nat.xor_lt_two_pow hh.1 hB)
  have e2 := mg (g ^^^ B) (h ^^^ A) (Nat.xor_lt_two_pow hg.1 hB) (Nat.xor_lt_two_pow hh.1 hA)
  rw [D1] at e1
  rw [D2] at e2
  let V := fun p => G ((g ^^^ A) ^^^ 2^p) * G ((h ^^^ B) ^^^ 2^p) -
                      G ((g ^^^ B) ^^^ 2^p) * G ((h ^^^ A) ^^^ 2^p)
  have eqsum : ∑ p ∈ Finset.range N, (if D.testBit p = true then signAt D p * V p else 0) = 0 := by
    have ee := congrArg₂ (fun a b : ℂ => a-b) e1 e2
    rw [← Finset.sum_sub_distrib, sub_self] at ee
    refine Eq.trans ?_ ee
    apply Finset.sum_congr rfl
    intro p _
    by_cases ep : D.testBit p = true <;> simp [ep, V]; ring
  have sw (x y z : ℕ) : (x ^^^ y) ^^^ z = (x ^^^ z) ^^^ y := by ac_rfl
  have off (p) (hp : p<N) (ni : p ≠ i) (nj : p ≠ i+1) : V p = 0 := by
    unfold V
    rw [sw g A, sw h B, sw g B, sw h A]
    rw [hm _ _ (tog_valid hg hp ni nj) (tog_valid hh hp ni nj), mul_comm]
    exact sub_self _
  have ab : A ^^^ 2^(i+1) = B ^^^ 2^i := by
    apply Nat.eq_of_testBit_eq
    intro p
    have e := congrArg (fun z : ℕ => z.testBit p) mask
    simp only [Nat.testBit_xor] at *
    exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ d) = (b ^^ c) by decide) _ _ _ _ e
  have ba : B ^^^ 2^(i+1) = A ^^^ 2^i := by
    apply Nat.eq_of_testBit_eq
    intro p
    have e := congrArg (fun z : ℕ => z.testBit p) mask
    simp only [Nat.testBit_xor] at *
    exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (b ^^ d) = (a ^^ c) by decide) _ _ _ _ e
  have flip : V (i+1) = -V i := by simp only [V, Nat.xor_assoc, ab, ba]; ring
  have parts : ∀ p ∈ Finset.range N, (if D.testBit p = true then signAt D p * V p else 0) =
      (if p = i then signAt D i * V i else 0) + (if p = i+1 then signAt D i * V i else 0) := by
    intro p hp
    by_cases pi : p = i
    · subst p; simp [di]
    by_cases pj : p = i+1
    · subst p; simp [dj, sj, flip]
    simp [pi, pj, off p (Finset.mem_range.mp hp) pi pj]
  rw [Finset.sum_congr rfl parts, Finset.sum_add_distrib] at eqsum
  simp [hi, show i<N by omega] at eqsum
  have vz : V i = 0 := by
    exact eqsum.resolve_left sn
  simpa only [V, Nat.xor_assoc, sub_eq_zero, mul_comm] using vz

private theorem main : ∀ (N : ℕ) (G : ℕ → ℂ),
  (∀ x y : ℕ, x < 2 ^ N → y < 2 ^ N →
     (Finset.range N).sum (fun p =>
        if Nat.testBit (x ^^^ y) p = true then
          (-1 : ℂ) ^ (((Finset.range p).filter (fun q => Nat.testBit (x ^^^ y) q = true)).card)
            * G (x ^^^ (2 ^ p)) * G (y ^^^ (2 ^ p))
        else 0) = 0) →
  ∀ i : ℕ, i + 1 < N →
    ((∀ g h : ℕ, g < 2 ^ N → h < 2 ^ N →
        Nat.testBit g i = false → Nat.testBit g (i + 1) = false →
        Nat.testBit h i = false → Nat.testBit h (i + 1) = false →
        G (g + 2 ^ i) * G (h + 2 ^ (i + 1)) = G (h + 2 ^ i) * G (g + 2 ^ (i + 1)))
     ↔
     (∀ g h : ℕ, g < 2 ^ N → h < 2 ^ N →
        Nat.testBit g i = false → Nat.testBit g (i + 1) = false →
        Nat.testBit h i = false → Nat.testBit h (i + 1) = false →
        G g * G (h + 2 ^ i + 2 ^ (i + 1)) = G h * G (g + 2 ^ i + 2 ^ (i + 1)))) := by
  intro N G mg i hi
  let I := 2^i
  let J := 2^(i+1)
  have bi : I < 2^N := Nat.pow_lt_pow_right (by decide) (by omega)
  have bj : J < 2^N := Nat.pow_lt_pow_right (by decide) hi
  have addi {g} (hg : valid N i g) : g ^^^ I = g+2^i := toggle_add _ _ hg.2.1
  have addj {g} (hg : valid N i g) : g ^^^ J = g+2^(i+1) := toggle_add _ _ hg.2.2
  have addb {g} (hg : valid N i g) : g ^^^ (I ^^^ J) = g+2^i+2^(i+1) := by
    rw [← Nat.xor_assoc, toggle_add (g ^^^ I) (i+1) (by simp [I, hg.2.2]), addi hg]
  constructor
  · intro hm g h bg bh gi gj hi' hj
    have minor0 : minor N i G I J := by
      intro g h hg hh
      simpa only [addi hg, addi hh, addj hg, addj hh] using hm g h hg.1 hh.1 hg.2.1 hg.2.2 hh.2.1 hh.2.2
    have hg : valid N i g := ⟨bg,gi,gj⟩
    have hh : valid N i h := ⟨bh,hi',hj⟩
    have r := transfer N i G hi mg I J bi bj rfl minor0 g h hg hh
    change G (g ^^^ (I ^^^ I)) * G (h ^^^ (J ^^^ I)) = G (h ^^^ (I ^^^ I)) * G (g ^^^ (J ^^^ I)) at r
    simpa only [Nat.xor_self, Nat.xor_zero, Nat.xor_comm J I, addb hg, addb hh] using r
  · intro hm g h bg bh gi gj hi' hj
    have minor0 : minor N i G 0 (I ^^^ J) := by
      intro g h hg hh
      simpa only [Nat.xor_zero, addb hg, addb hh] using hm g h hg.1 hh.1 hg.2.1 hg.2.2 hh.2.1 hh.2.2
    have hg : valid N i g := ⟨bg,gi,gj⟩
    have hh : valid N i h := ⟨bh,hi',hj⟩
    have r := transfer N i G hi mg 0 (I ^^^ J) (Nat.two_pow_pos _) (Nat.xor_lt_two_pow bi bj)
      (by simp [I,J]) minor0 g h hg hh
    change G (g ^^^ (0 ^^^ I)) * G (h ^^^ ((I ^^^ J) ^^^ I)) = G (h ^^^ (0 ^^^ I)) * G (g ^^^ ((I ^^^ J) ^^^ I)) at r
    have ca : (I ^^^ J) ^^^ I = J := by rw [Nat.xor_comm I J, Nat.xor_xor_cancel_right]
    simpa only [ca, Nat.zero_xor, addi hg, addi hh, addj hg, addj hh] using r

end PEqualNP.Outside.L_lib_25460

theorem PEqualNP.Outside.L_lib_25460 : ∀ (N : ℕ) (G : ℕ → ℂ),
  (∀ x y : ℕ, x < 2 ^ N → y < 2 ^ N →
     (Finset.range N).sum (fun p =>
        if Nat.testBit (x ^^^ y) p = true then
          (-1 : ℂ) ^ (((Finset.range p).filter (fun q => Nat.testBit (x ^^^ y) q = true)).card)
            * G (x ^^^ (2 ^ p)) * G (y ^^^ (2 ^ p))
        else 0) = 0) →
  ∀ i : ℕ, i + 1 < N →
    ((∀ g h : ℕ, g < 2 ^ N → h < 2 ^ N →
        Nat.testBit g i = false → Nat.testBit g (i + 1) = false →
        Nat.testBit h i = false → Nat.testBit h (i + 1) = false →
        G (g + 2 ^ i) * G (h + 2 ^ (i + 1)) = G (h + 2 ^ i) * G (g + 2 ^ (i + 1)))
     ↔
     (∀ g h : ℕ, g < 2 ^ N → h < 2 ^ N →
        Nat.testBit g i = false → Nat.testBit g (i + 1) = false →
        Nat.testBit h i = false → Nat.testBit h (i + 1) = false →
        G g * G (h + 2 ^ i + 2 ^ (i + 1)) = G h * G (g + 2 ^ i + 2 ^ (i + 1)))) := PEqualNP.Outside.L_lib_25460.main
