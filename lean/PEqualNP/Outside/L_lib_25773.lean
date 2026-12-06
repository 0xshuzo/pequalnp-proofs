import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25773_aux

def litval (A : ℕ → Bool) (c : ℕ) : Bool := A (c / 2) != (c % 2 == 1)
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem localParity (x y : Bool) (s t : ℕ) (hs : s < 2) (ht : t < 2) :
    (((if (x != (s == 1)) = (y != (t == 1)) then 1 else 0) : ℕ) : ZMod 2) =
      (((if s = t then 1 else 0) : ℕ) : ZMod 2) + bit x + bit y := by
  interval_cases s <;> interval_cases t <;> cases x <;> cases y <;> decide

theorem rotateSum (m : ℕ) (f : ℕ → ZMod 2) :
    (∑ t ∈ Finset.range m, f ((t + 1) % m)) = ∑ t ∈ Finset.range m, f t := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ]
    have eq : (∑ t ∈ Finset.range m, f ((t + 1) % (m + 1))) =
        ∑ t ∈ Finset.range m, f (t + 1) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp ht; omega)]
    rw [eq, Nat.mod_self]
    exact (Finset.sum_range_succ' f m).symm

theorem closedParity (m : ℕ) (A : ℕ → Bool) (l r : ℕ → ℕ)
    (loop : ∀ t, t < m → r t / 2 = l ((t + 1) % m) / 2) :
    (∑ t ∈ Finset.range m, (if litval A (l t) = litval A (r t) then (1 : ℕ) else 0)) % 2 =
    (∑ t ∈ Finset.range m, (if l t % 2 = r t % 2 then (1 : ℕ) else 0)) % 2 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  simp only [Nat.cast_sum]
  have ends : (∑ t ∈ Finset.range m, bit (A (r t / 2))) =
      ∑ t ∈ Finset.range m, bit (A (l t / 2)) := by
    rw [← rotateSum m (fun t => bit (A (l t / 2)))]
    exact Finset.sum_congr rfl (fun t ht => by rw [loop t (Finset.mem_range.mp ht)])
  calc
    _ = ∑ t ∈ Finset.range m,
        ((((if l t % 2 = r t % 2 then 1 else 0) : ℕ) : ZMod 2) +
          bit (A (l t / 2)) + bit (A (r t / 2))) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      exact localParity _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ends, add_assoc, ← two_mul,
        show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
theorem uniquePair : ∀ (f : Fin 3 → Bool) (x y u v p q : Fin 3),
    x ≠ y → u ≠ v → f x = f y → f u = f v → f p ≠ f q →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by decide +kernel

theorem equalMeansThree {N i j : ℕ} {f : ℕ → Bool} (hn : N ≤ 3)
    (hi : i < N) (hj : j < N) (hij : i ≠ j) (he : f i = f j)
    (hne : ∃ p, p < N ∧ ∃ q, q < N ∧ f p ≠ f q) : N = 3 := by
  by_contra hn'
  have cov (t : ℕ) (ht : t < N) : t = i ∨ t = j := by omega
  obtain ⟨p, hp, q, hq, hh⟩ := hne
  rcases cov p hp with rfl | rfl <;> rcases cov q hq with rfl | rfl <;> simp_all

theorem noModel (N M : ℕ) (len : ℕ → ℕ) (code : ℕ → ℕ → ℕ)
    (wl : ℕ → ℕ) (k i j : ℕ → ℕ → ℕ)
    (hW : ∀ a, a < M → ∀ t, t < wl a →
      k a t < N ∧ len (k a t) ≤ 3 ∧ i a t < len (k a t) ∧ j a t < len (k a t) ∧ i a t ≠ j a t ∧
      code (k a t) (j a t) / 2 = code (k a ((t+1) % wl a)) (i a ((t+1) % wl a)) / 2)
    (hOdd : ∀ a, a < M → (∑ t ∈ Finset.range (wl a),
        (if code (k a t) (i a t) % 2 = code (k a t) (j a t) % 2 then (1 : ℕ) else 0)) % 2 = 1)
    (hDis : ∀ a, a < M → ∀ b, b < M → a ≠ b → ∀ t, t < wl a → ∀ s, s < wl b →
      ¬ (k a t = k b s ∧ ((i a t = i b s ∧ j a t = j b s) ∨ (i a t = j b s ∧ j a t = i b s))))
    (hSize : (∑ c ∈ Finset.range N, if len c = 3 then (1 : ℕ) else 0) < M) :
    ¬ ∃ B : ℕ → Bool, ∀ c, c < N → ∃ p, p < len c ∧ ∃ q, q < len c ∧
      litval B (code c p) ≠ litval B (code c q) := by
  classical
  rintro ⟨B, hB⟩
  have witness (a : Fin M) : ∃ t, t < wl a ∧
      litval B (code (k a t) (i a t)) = litval B (code (k a t) (j a t)) := by
    by_contra! h
    have count := closedParity (wl a) B (fun t => code (k a t) (i a t))
      (fun t => code (k a t) (j a t)) (fun t ht => (hW a a.isLt t ht).2.2.2.2.2)
    have hz : (∑ t ∈ Finset.range (wl a),
        if litval B (code (k a t) (i a t)) = litval B (code (k a t) (j a t)) then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero (fun t ht => if_neg (h t (Finset.mem_range.mp ht)))
    rw [hz, hOdd a a.isLt] at count
    exact (by decide : (0 : ℕ) % 2 ≠ 1) count
  choose t ht eq using witness
  let S := (Finset.range N).filter (fun c => len c = 3)
  have hData (a : Fin M) := hW a a.isLt (t a) (ht a)
  have hLen (a : Fin M) : len (k a (t a)) = 3 :=
    equalMeansThree (hData a).2.1 (hData a).2.2.1 (hData a).2.2.2.1
      (hData a).2.2.2.2.1 (eq a) (hB _ (hData a).1)
  let dest (a : Fin M) : S := ⟨k a (t a), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hData a).1, hLen a⟩⟩
  have inj : Function.Injective dest := by
    intro a b hab
    by_contra hne
    have hc : k a (t a) = k b (t b) := congrArg Subtype.val hab
    have h1 : i a (t a) < 3 := by simpa only [hLen a] using (hData a).2.2.1
    have h2 : j a (t a) < 3 := by simpa only [hLen a] using (hData a).2.2.2.1
    have h3 : i b (t b) < 3 := by simpa only [hLen b] using (hData b).2.2.1
    have h4 : j b (t b) < 3 := by simpa only [hLen b] using (hData b).2.2.2.1
    obtain ⟨p,hp,q,hq,hpq⟩ := hB _ (hData a).1
    rw [hLen a] at hp hq
    have r := uniquePair (fun x => litval B (code (k a (t a)) x))
      ⟨i a (t a),h1⟩ ⟨j a (t a),h2⟩ ⟨i b (t b),h3⟩ ⟨j b (t b),h4⟩ ⟨p,hp⟩ ⟨q,hq⟩
      (fun he => (hData a).2.2.2.2.1 (congrArg Fin.val he))
      (fun he => (hData b).2.2.2.2.1 (congrArg Fin.val he))
      (eq a) (by simpa only [hc] using eq b) hpq
    apply hDis a a.isLt b b.isLt (fun he => hne (Fin.ext he)) (t a) (ht a) (t b) (ht b)
    refine ⟨hc, r.imp ?_ ?_⟩
    · rintro ⟨h,h'⟩
      exact ⟨congrArg Fin.val h, congrArg Fin.val h'⟩
    · rintro ⟨h,h'⟩
      exact ⟨congrArg Fin.val h, congrArg Fin.val h'⟩
  have hLe : M ≤ S.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective dest inj
  have hCard : S.card = ∑ c ∈ Finset.range N, if len c = 3 then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_filter _ _
  omega

end PEqualNP.Outside.L_lib_25773_aux


theorem PEqualNP.Outside.L_lib_25773 :
    ∀ (Cl : List (List ℕ)) (A : ℕ → Bool) (w : List (List ℕ)) (W : List (List (List ℕ))),
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let ck : ℕ → ℕ := fun t => (w.getD t []).getD 0 0
  let ci : ℕ → ℕ := fun t => (w.getD t []).getD 1 0
  let cj : ℕ → ℕ := fun t => (w.getD t []).getD 2 0
  let wl : ℕ → ℕ := fun a => (W.getD a []).length
  let wk : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 0 0
  let wi : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 1 0
  let wj : ℕ → ℕ → ℕ := fun a t => ((W.getD a []).getD t []).getD 2 0
  ((∀ t : ℕ, t < w.length →
      lit (ck t) (cj t) / 2 = lit (ck ((t + 1) % w.length)) (ci ((t + 1) % w.length)) / 2) →
   (∑ t ∈ Finset.range w.length,
      (if (A (lit (ck t) (ci t) / 2) != (lit (ck t) (ci t) % 2 == 1)) =
          (A (lit (ck t) (cj t) / 2) != (lit (ck t) (cj t) % 2 == 1)) then (1 : ℕ) else 0)) % 2 =
   (∑ t ∈ Finset.range w.length,
      (if lit (ck t) (ci t) % 2 = lit (ck t) (cj t) % 2 then (1 : ℕ) else 0)) % 2) ∧
  ((∀ a : ℕ, a < W.length → ∀ t : ℕ, t < wl a →
      (wk a t < Cl.length ∧ len (wk a t) ≤ 3 ∧ wi a t < len (wk a t) ∧ wj a t < len (wk a t) ∧ wi a t ≠ wj a t ∧
       lit (wk a t) (wj a t) / 2 = lit (wk a ((t + 1) % wl a)) (wi a ((t + 1) % wl a)) / 2)) →
   (∀ a : ℕ, a < W.length →
      (∑ t ∈ Finset.range (wl a),
         (if lit (wk a t) (wi a t) % 2 = lit (wk a t) (wj a t) % 2 then (1 : ℕ) else 0)) % 2 = 1) →
   (∀ a : ℕ, a < W.length → ∀ b : ℕ, b < W.length → a ≠ b → ∀ t : ℕ, t < wl a → ∀ s : ℕ, s < wl b →
      ¬ (wk a t = wk b s ∧ ((wi a t = wi b s ∧ wj a t = wj b s) ∨ (wi a t = wj b s ∧ wj a t = wi b s)))) →
   (∑ c ∈ Finset.range Cl.length, (if len c = 3 then (1 : ℕ) else 0)) < W.length →
   ¬ ∃ B : ℕ → Bool, ∀ c : ℕ, c < Cl.length → ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
       (B (lit c p / 2) != (lit c p % 2 == 1)) ≠ (B (lit c q / 2) != (lit c q % 2 == 1))) := by
  intro Cl A w W
  dsimp only
  let lit (c p : ℕ) := (Cl.getD c []).getD p 0
  let corner (v : List (List ℕ)) (t i : ℕ) := (v.getD t []).getD i 0
  constructor
  · exact PEqualNP.Outside.L_lib_25773_aux.closedParity w.length A
      (fun t => lit (corner w t 0) (corner w t 1))
      (fun t => lit (corner w t 0) (corner w t 2))
  · exact PEqualNP.Outside.L_lib_25773_aux.noModel Cl.length W.length
      (fun c => (Cl.getD c []).length) lit (fun a => (W.getD a []).length)
      (fun a t => corner (W.getD a []) t 0)
      (fun a t => corner (W.getD a []) t 1)
      (fun a t => corner (W.getD a []) t 2)
