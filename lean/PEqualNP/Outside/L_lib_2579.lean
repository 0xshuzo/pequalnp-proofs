import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2579_aux

def stepZ (a z : Fin 3) : ℤ := if (a.val + 1) % 3 = z.val then (1 : ℤ) else -1

def walkZ (c : ℕ → Fin 3) (l : ℕ) : ℤ := ∑ i ∈ Finset.range l, stepZ (c i) (c (i + 1))

lemma step_mod (a z : Fin 3) (h : a ≠ z) : (stepZ a z - ((z.val : ℤ) - a.val)) % 3 = 0 := by
  unfold stepZ
  have : a.val ≠ z.val := fun e => h (Fin.ext e)
  have ha := a.isLt; have hz := z.isLt
  split_ifs with hs <;> omega

lemma step_pm (a z : Fin 3) : stepZ a z = 1 ∨ stepZ a z = -1 := by
  unfold stepZ; split_ifs <;> simp

lemma walk_succ (c : ℕ → Fin 3) (l : ℕ) : walkZ c (l + 1) = walkZ c l + stepZ (c l) (c (l + 1)) := by
  simp [walkZ, Finset.sum_range_succ]

lemma walk_facts (c : ℕ → Fin 3) (l : ℕ) (hp : ∀ i < l, c i ≠ c (i + 1)) :
    (walkZ c l - (((c l).val : ℤ) - (c 0).val)) % 3 = 0 ∧ (walkZ c l - l) % 2 = 0 ∧
      -(l : ℤ) ≤ walkZ c l ∧ walkZ c l ≤ l := by
  induction l with
  | zero => simp [walkZ]
  | succ l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun i hi => hp i (by omega))
    rw [walk_succ]
    have m := step_mod _ _ (hp l (by omega))
    rcases step_pm (c l) (c (l + 1)) with e | e <;> rw [e] at m ⊢ <;> push_cast <;> omega

/-- P rising steps, then falling ones: colour (2 min i P + 2 i) mod 3 -/
def cons (P : ℕ) (i : ℕ) : Fin 3 := ⟨(2 * min i P + 2 * i) % 3, Nat.mod_lt _ (by norm_num)⟩

lemma cons_step (P i : ℕ) : stepZ (cons P i) (cons P (i + 1)) = if i < P then 1 else -1 := by
  unfold stepZ cons
  simp only
  by_cases h : i < P
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

lemma cons_ne (P i : ℕ) : cons P i ≠ cons P (i + 1) := by
  intro e
  have := congrArg Fin.val e
  simp only [cons] at this
  omega

lemma cons_walk (P l : ℕ) (hP : P ≤ l) : walkZ (cons P) l = 2 * (P : ℤ) - l := by
  induction l with
  | zero => simp [walkZ]; omega
  | succ l ih =>
    rw [walk_succ, cons_step]
    by_cases h : l < P
    · rw [if_pos h]
      by_cases hP' : P ≤ l
      · omega
      · have : P = l + 1 := by omega
        subst this
        have key : walkZ (cons (l + 1)) l = l := by
          clear ih hP hP' h
          induction l with
          | zero => simp [walkZ]
          | succ k ihk =>
            rw [walk_succ, cons_step, if_pos (by omega)]
            have : walkZ (cons (k + 1 + 1)) k = walkZ (cons (k + 1)) k := by
              unfold walkZ
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mem_range] at hi
              rw [cons_step, cons_step, if_pos (by omega), if_pos (by omega)]
            rw [this, ihk]; push_cast; ring
        rw [key]; push_cast; ring
    · rw [if_neg h, ih (by omega)]; push_cast; ring

lemma cons_zero (P : ℕ) : cons P 0 = 0 := by
  apply Fin.ext; simp [cons]

lemma cons_end (P l : ℕ) (hP : P ≤ l) (h : (2 * P + 2 * l) % 3 = 0) : cons P l = 0 := by
  apply Fin.ext; simp only [cons, Fin.val_zero, min_eq_right hP]; omega

end PEqualNP.Outside.L_lib_2579_aux

open PEqualNP.Outside.L_lib_2579_aux in
theorem PEqualNP.Outside.L_lib_2579 :
  ∀ n t : Nat, ∀ release : Fin n → Fin n → Bool,
    let b := 6*t+2
    let step := fun (a z : Fin 3) => if (a.val+1) % 3 = z.val then (1 : Int) else -1
    let walk := fun (c : Nat → Fin 3) (l : Nat) => ∑ i ∈ Finset.range l, step (c i) (c (i+1))
    let proper := fun (c : Nat → Fin 3) (l : Nat) => ∀ i < l, c i ≠ c (i+1)
    let allowed := fun (u v : Fin n) (w : Int) =>
      w.natAbs = t+1 ∨ w.natAbs = t+2 ∨ (w = 0 ∧ release u v = true)
    let represents := fun (c : Fin n → Fin 3) => ∃ (s : Fin n → Nat → Fin 3)
      (a : Fin n → Fin n → Nat → Fin 3),
      (∀ u, s u 0 = 0 ∧ s u 6 = 0 ∧ proper (s u) 6 ∧ walk (s u) 6 = 6*((c u).val : Int)-6) ∧
      ∀ u v, u.val < v.val → a u v 0 = s u 6 ∧ a u v b = s v 6 ∧ proper (a u v) b ∧
        ∃ w : Int, allowed u v w ∧ walk (s u) 6 + walk (a u v) b - walk (s v) 6 = 6*w
    (∀ c : Fin n → Fin 3, represents c ↔
      ∀ u v, u.val < v.val → release u v = true ∨ c u ≠ c v) ∧
    ((∃ (s : Fin n → Nat → Fin 3) (a : Fin n → Fin n → Nat → Fin 3),
      (∀ u, s u 0 = 0 ∧ s u 6 = 0 ∧ proper (s u) 6) ∧
      ∀ u v, u.val < v.val → a u v 0 = s u 6 ∧ a u v b = s v 6 ∧ proper (a u v) b ∧
        ∃ w : Int, allowed u v w ∧ walk (s u) 6 + walk (a u v) b - walk (s v) 6 = 6*w) ↔
      ∃ c : Fin n → Fin 3, ∀ u v, u.val < v.val → release u v = true ∨ c u ≠ c v) := by
  intro n t release b step walk proper allowed represents
  have hwalk : ∀ c l, walk c l = walkZ c l := fun _ _ => rfl
  -- a proper 0-to-0 spoke of six steps rises by -6, 0 or 6
  have F1 : ∀ c : ℕ → Fin 3, c 0 = 0 → c 6 = 0 → proper c 6 →
      walk c 6 = -6 ∨ walk c 6 = 0 ∨ walk c 6 = 6 := by
    intro c h0 h6 hp
    obtain ⟨m3, m2, lo, hi⟩ := walk_facts c 6 hp
    rw [h0, h6] at m3
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at m3
    rw [hwalk]
    omega
  -- a proper 0-to-0 path of b steps rises by 6 m with |m| ≤ t
  have F2 : ∀ c : ℕ → Fin 3, c 0 = 0 → c b = 0 → proper c b →
      ∃ m : ℤ, walk c b = 6 * m ∧ -(t : ℤ) ≤ m ∧ m ≤ t := by
    intro c h0 hb hp
    obtain ⟨m3, m2, lo, hi⟩ := walk_facts c b hp
    rw [h0, hb] at m3
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at m3
    refine ⟨walkZ c b / 6, ?_, ?_, ?_⟩ <;> simp only [hwalk, b] at * <;> push_cast at * <;> omega
  have spoke : ∀ k : Fin 3, ∃ c : ℕ → Fin 3, c 0 = 0 ∧ c 6 = 0 ∧ proper c 6 ∧
      walk c 6 = 6 * ((k.val : ℕ) : ℤ) - 6 := by
    intro k
    have hk := k.isLt
    refine ⟨cons (3 * k.val), cons_zero _, cons_end _ _ (by omega) (by omega),
      fun i _ => cons_ne _ i, ?_⟩
    rw [hwalk, cons_walk _ _ (by omega)]
    push_cast; ring
  have path : ∀ m : ℤ, -(t : ℤ) ≤ m → m ≤ t → ∃ c : ℕ → Fin 3, c 0 = 0 ∧ c b = 0 ∧ proper c b ∧
      walk c b = 6 * m := by
    intro m h1 h2
    obtain ⟨P, hP⟩ : ∃ P : ℕ, (P : ℤ) = 3 * t + 1 + 3 * m := ⟨(3 * t + 1 + 3 * m).toNat, by omega⟩
    have hPb : P ≤ b := by simp only [b]; omega
    refine ⟨cons P, cons_zero _, cons_end _ _ hPb (by simp only [b]; omega), fun i _ => cons_ne _ i, ?_⟩
    rw [hwalk, cons_walk _ _ hPb]
    simp only [b]; push_cast; omega
  have absE : ∀ (w : ℤ) (k : ℕ), w.natAbs = k ↔ (w = k ∨ w = -(k : ℤ)) := by
    intro w k; omega
  have claim1 : ∀ c : Fin n → Fin 3, represents c ↔
      ∀ u v : Fin n, u.val < v.val → release u v = true ∨ c u ≠ c v := by
    intro c
    constructor
    · rintro ⟨s, a, hs, ha⟩ u v huv
      obtain ⟨h0, h1, h2, w, hw, hsum⟩ := ha u v huv
      obtain ⟨su0, su6, -, swu⟩ := hs u
      obtain ⟨-, sv6, -, swv⟩ := hs v
      obtain ⟨m, hm, hm1, hm2⟩ := F2 (a u v) (by rw [h0, su6]) (by rw [h1, sv6]) h2
      by_contra hc
      push_neg at hc
      obtain ⟨hrel, hcv⟩ := hc
      rw [swu, swv, hm, hcv] at hsum
      have hwm : w = m := by omega
      rcases hw with hw | hw | hw
      · rw [absE] at hw; omega
      · rw [absE] at hw; omega
      · rw [hw.2] at hrel; exact absurd rfl hrel
    · intro hc
      have hsp : ∀ u : Fin n, ∃ cs : ℕ → Fin 3, cs 0 = 0 ∧ cs 6 = 0 ∧ proper cs 6 ∧
          walk cs 6 = 6 * (((c u).val : ℕ) : ℤ) - 6 := fun u => spoke (c u)
      choose s hs using hsp
      let M : Fin n → Fin n → ℤ := fun u v =>
        if c u = c v then 0 else if (c v).val < (c u).val then t else -(t : ℤ)
      have hpa : ∀ u v : Fin n, ∃ cp : ℕ → Fin 3, cp 0 = 0 ∧ cp b = 0 ∧ proper cp b ∧
          walk cp b = 6 * M u v := by
        intro u v
        apply path
        · simp only [M]; split_ifs <;> omega
        · simp only [M]; split_ifs <;> omega
      choose a ha using hpa
      refine ⟨s, a, fun u => hs u, fun u v huv => ?_⟩
      obtain ⟨a0, ab, ap, aw⟩ := ha u v
      refine ⟨by rw [a0, (hs u).2.1], by rw [ab, (hs v).2.1], ap,
        (((c u).val : ℕ) : ℤ) - (((c v).val : ℕ) : ℤ) + M u v, ?_, ?_⟩
      · have hu := (c u).isLt
        have hv := (c v).isLt
        by_cases e : c u = c v
        · have hrel : release u v = true := by
            rcases hc u v huv with h | h
            · exact h
            · exact absurd e h
          right; right
          refine ⟨?_, hrel⟩
          simp only [M, if_pos e, e]; ring
        · have e' : (c u).val ≠ (c v).val := fun h => e (Fin.ext h)
          simp only [M, if_neg e]
          by_cases lt : (c v).val < (c u).val
          · rw [if_pos lt]
            rcases (show (c u).val - (c v).val = 1 ∨ (c u).val - (c v).val = 2 by omega) with d | d
            · left; rw [absE]; left; push_cast; omega
            · right; left; rw [absE]; left; push_cast; omega
          · rw [if_neg lt]
            rcases (show (c v).val - (c u).val = 1 ∨ (c v).val - (c u).val = 2 by omega) with d | d
            · left; rw [absE]; right; push_cast; omega
            · right; left; rw [absE]; right; push_cast; omega
      · rw [(hs u).2.2.2, (hs v).2.2.2, aw]; ring
  refine ⟨claim1, ?_⟩
  constructor
  · rintro ⟨s, a, hs, ha⟩
    let c : Fin n → Fin 3 := fun u =>
      if walk (s u) 6 = -6 then 0 else if walk (s u) 6 = 0 then 1 else 2
    refine ⟨c, (claim1 c).1 ⟨s, a, fun u => ⟨(hs u).1, (hs u).2.1, (hs u).2.2, ?_⟩, ha⟩⟩
    rcases F1 (s u) (hs u).1 (hs u).2.1 (hs u).2.2 with e | e | e <;>
      simp only [c, e] <;> norm_num
  · rintro ⟨c, hc⟩
    obtain ⟨s, a, hs, ha⟩ := (claim1 c).2 hc
    exact ⟨s, a, fun u => ⟨(hs u).1, (hs u).2.1, (hs u).2.2.1⟩, ha⟩
