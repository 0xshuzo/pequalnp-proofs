import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25360_aux

open PEqualNP.UniformTemplate

theorem dig_decomp (n t a : ℕ) :
    t = t % n ^ (a - 1) + n ^ (a - 1) * (dig n t a + n * (t / (n ^ (a - 1) * n))) := by
  unfold dig
  have h1 := Nat.mod_add_div t (n ^ (a - 1))
  have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
  rw [Nat.div_div_eq_div_mul] at h2
  rw [h2]; exact h1.symm

theorem setDig_eq (n t a v : ℕ) :
    setDig n t a v = t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / (n ^ (a - 1) * n))) := by
  have hd := dig_decomp n t a
  unfold setDig
  generalize t % n ^ (a - 1) = lo at hd ⊢
  generalize t / (n ^ (a - 1) * n) = hi at hd ⊢
  generalize dig n t a = d at hd ⊢
  generalize n ^ (a - 1) = p at hd ⊢
  have e1 : p * (d + n * hi) = d * p + p * (n * hi) := by ring
  have e2 : p * (v + n * hi) = v * p + p * (n * hi) := by ring
  rw [e2]; rw [e1] at hd; omega

theorem dig_split_self (n a lo v hi : ℕ) (hn : 1 ≤ n) (hlo : lo < n ^ (a - 1)) (hv : v < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) a = v := by
  unfold dig
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hv]

theorem dig_split_ne (n a b lo v v' hi : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a)
    (hlo : lo < n ^ (a - 1)) (hv : v < n) (hv' : v' < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) b = dig n (lo + n ^ (a - 1) * (v' + n * hi)) b := by
  unfold dig
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have ep : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hp : 0 < n ^ (b - 1) := pow_pos hn _
    have e : ∀ w, lo + n ^ (a - 1) * (w + n * hi) = lo + n ^ (b - 1) * (n * (n ^ (a - 1 - b) * (w + n * hi))) := by
      intro w; rw [ep]; ring
    rw [e v, e v', Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left]
  · have ep : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - 1 - a) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have key : ∀ w, w < n → (lo + n ^ (a - 1) * (w + n * hi)) / (n ^ (a - 1) * n) = hi := by
      intro w hw
      have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos (pow_pos hn _) hn
      have e : lo + n ^ (a - 1) * (w + n * hi) = (lo + n ^ (a - 1) * w) + (n ^ (a - 1) * n) * hi := by ring
      rw [e, Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt, zero_add]
      calc lo + n ^ (a - 1) * w < n ^ (a - 1) + n ^ (a - 1) * w := by omega
        _ = n ^ (a - 1) * (w + 1) := by ring
        _ ≤ n ^ (a - 1) * n := Nat.mul_le_mul_left _ hw
    rw [ep, ← Nat.div_div_eq_div_mul, key v hv, ← Nat.div_div_eq_div_mul, key v' hv']

theorem dig_setDig_self (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t a v) a = v := by
  rw [setDig_eq n t a v]
  exact dig_split_self n a _ v _ hn (Nat.mod_lt _ (pow_pos hn _)) hv

theorem dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

theorem dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rw [setDig_eq n t a v]
  conv_rhs => rw [dig_decomp n t a]
  exact dig_split_ne n a b _ v _ _ hn ha hb hab (Nat.mod_lt _ (pow_pos hn _)) hv (dig_lt n t a hn)

theorem setDig_lt (n t a v r : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) (ht : t < n ^ r) :
    setDig n t a v < n ^ r := by
  rw [setDig_eq n t a v]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hr : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos hp hn
  have hhi : t / (n ^ (a - 1) * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul hpn]; rw [hr] at ht; simpa [Nat.mul_comm] using ht
  have hmod := Nat.mod_lt t hp
  generalize t / (n ^ (a - 1) * n) = hi at hhi ⊢
  generalize t % n ^ (a - 1) = lo at hmod ⊢
  rw [hr]
  generalize n ^ (a - 1) = p at hp hpn hmod ⊢
  calc lo + p * (v + n * hi) < p + p * (v + n * hi) := by omega
    _ = p * (v + 1) + p * n * hi := by ring
    _ ≤ p * n + p * n * hi := by
      have : p * (v + 1) ≤ p * n := Nat.mul_le_mul_left p hv
      omega
    _ = p * n * (hi + 1) := by ring
    _ ≤ p * n * n ^ (r - a) := Nat.mul_le_mul_left _ hhi


theorem upd (n r a v w s t : ℕ) (f : ℕ → ℕ) (B : ℕ → Prop) (hn : 1 ≤ n) (ha : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) (hw : w < n) (hs : s < n ^ r) (ht : t < n ^ r) (hfw : f w = v) (hBv : ¬ B v)
    (hold : ∀ b, 1 ≤ b → b ≤ r → b ≠ a → f (dig n t b) = dig n s b ∧ ¬ B (dig n s b)) :
    setDig n s a v < n ^ r ∧ setDig n t a w < n ^ r ∧
      ∀ b, 1 ≤ b → b ≤ r → f (dig n (setDig n t a w) b) = dig n (setDig n s a v) b ∧
        ¬ B (dig n (setDig n s a v) b) := by
  refine ⟨setDig_lt n s a v r hn ha har hv hs, setDig_lt n t a w r hn ha har hw ht, ?_⟩
  intro b hb hbr
  by_cases hba : b = a
  · subst hba
    rw [dig_setDig_self n t b w hn hw, dig_setDig_self n s b v hn hv]
    exact ⟨hfw, hBv⟩
  · rw [dig_setDig_ne n t a b w hn ha hb hba hw, dig_setDig_ne n s a b v hn ha hb hba hv]
    exact hold b hb hbr hba

theorem main :
  ∀ (r n m m' : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop), 1 ≤ r → 1 ≤ n →
    (∀ f B, P f B → (∀ q : ℕ, q < n → f q < n) ∧ (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧ (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q')) →
    (∀ f B, P f B → ∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ f B, P f B → ∀ S : Finset ℕ, S.card + 1 ≤ r → (∀ p ∈ S, p < n ∧ ¬ B p) →
      ∃ f' B', P f' B' ∧ (∀ p ∈ S, ¬ B' p) ∧ (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → f q ∈ S → f' q = f q) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q))) →
    (∃ f B, P f B ∧ ∃ p : ℕ, p < n ∧ ¬ B p) →
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
         PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  intro r n m m' P hr hn hbij hiso hext hne
  have ext : ∀ s t f B, P f B → (∀ b, 1 ≤ b → b ≤ r → f (dig n t b) = dig n s b ∧ ¬ B (dig n s b)) →
      ∀ a, 1 ≤ a → a ≤ r → ∃ f' B', P f' B' ∧
        (∀ b, 1 ≤ b → b ≤ r → b ≠ a → f' (dig n t b) = dig n s b ∧ ¬ B' (dig n s b)) ∧
        (∀ p, p < n → B p → ¬ B' p) ∧ (∀ q, q < n → B (f q) → B (f' q)) := by
    intro s t f B hP hf a ha har
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = ((Finset.Icc 1 r).erase a).image (fun b => dig n s b) := ⟨_, rfl⟩
    have hcard : S.card + 1 ≤ r := by
      have h1 : S.card ≤ ((Finset.Icc 1 r).erase a).card := by rw [hS]; exact Finset.card_image_le
      have h2 : ((Finset.Icc 1 r).erase a).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨ha, har⟩), Nat.card_Icc]; omega
      omega
    have hSp : ∀ p ∈ S, p < n ∧ ¬ B p := by
      intro p hp
      rw [hS, Finset.mem_image] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      rw [Finset.mem_erase, Finset.mem_Icc] at hb
      exact ⟨dig_lt n s b hn, (hf b hb.2.1 hb.2.2).2⟩
    obtain ⟨f', B', hP', hS', hBB, hagree, hBf⟩ := hext f B hP S hcard hSp
    refine ⟨f', B', hP', ?_, hBB, hBf⟩
    intro b hb hbr hba
    have hmem : dig n s b ∈ S := by
      rw [hS, Finset.mem_image]
      exact ⟨b, by rw [Finset.mem_erase, Finset.mem_Icc]; exact ⟨hba, hb, hbr⟩, rfl⟩
    have hfb := (hf b hb hbr).1
    refine ⟨?_, hS' _ hmem⟩
    rw [hagree _ (dig_lt n t b hn) (by rw [hfb]; exact hmem), hfb]
  refine ⟨fun s t => s < n ^ r ∧ t < n ^ r ∧ ∃ f B, P f B ∧ ∀ a, 1 ≤ a → a ≤ r →
      f (dig n t a) = dig n s a ∧ ¬ B (dig n s a), ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t ⟨hs, ht, -⟩
    exact ⟨hs, ht⟩
  · rintro s t ⟨hs, ht, f, B, hP, hf⟩ a b ha har hb hbr
    obtain ⟨fa, Ba⟩ := hf a ha har
    obtain ⟨fb, Bb⟩ := hf b hb hbr
    have hinj := (hbij f B hP).2.2
    refine ⟨?_, ?_⟩
    · rw [← fa, ← fb]
      exact ⟨fun h => hinj _ _ (dig_lt n t a hn) (dig_lt n t b hn) h, fun h => by rw [h]⟩
    · have Ba' : ¬ B (f (dig n t a)) := by rw [fa]; exact Ba
      have Bb' : ¬ B (f (dig n t b)) := by rw [fb]; exact Bb
      rw [← fa, ← fb]
      exact hiso f B hP _ _ (dig_lt n t a hn) (dig_lt n t b hn) Ba' Bb'
  · rintro s t ⟨hs, ht, f, B, hP, hf⟩ a v ha har hv
    obtain ⟨hmap, hsurj, hinj⟩ := hbij f B hP
    by_cases hBv : B v
    · obtain ⟨f', B', hP', hold, hBB, -⟩ := ext s t f B hP hf a ha har
      obtain ⟨-, hsurj', -⟩ := hbij f' B' hP'
      obtain ⟨w, hw, hfw⟩ := hsurj' v hv
      obtain ⟨h1, h2, h3⟩ := upd n r a v w s t f' B' hn ha har hv hw hs ht hfw (hBB v hv hBv) hold
      exact ⟨w, hw, h1, h2, f', B', hP', h3⟩
    · obtain ⟨w, hw, hfw⟩ := hsurj v hv
      obtain ⟨h1, h2, h3⟩ := upd n r a v w s t f B hn ha har hv hw hs ht hfw hBv
        (fun b hb hbr _ => hf b hb hbr)
      exact ⟨w, hw, h1, h2, f, B, hP, h3⟩
  · rintro s t ⟨hs, ht, f, B, hP, hf⟩ a w ha har hw
    obtain ⟨hmap, hsurj, hinj⟩ := hbij f B hP
    by_cases hBw : B (f w)
    · obtain ⟨f', B', hP', hold, hBB, hBf⟩ := ext s t f B hP hf a ha har
      obtain ⟨hmap', -, -⟩ := hbij f' B' hP'
      obtain ⟨h1, h2, h3⟩ := upd n r a (f' w) w s t f' B' hn ha har (hmap' w hw) hw hs ht rfl
        (hBB _ (hmap' w hw) (hBf w hw hBw)) hold
      exact ⟨f' w, hmap' w hw, h1, h2, f', B', hP', h3⟩
    · obtain ⟨h1, h2, h3⟩ := upd n r a (f w) w s t f B hn ha har (hmap w hw) hw hs ht rfl hBw
        (fun b hb hbr _ => hf b hb hbr)
      exact ⟨f w, hmap w hw, h1, h2, f, B, hP, h3⟩
  · obtain ⟨f, B, hP, p, hp, hBp⟩ := hne
    obtain ⟨hmap, hsurj, hinj⟩ := hbij f B hP
    obtain ⟨q, hq, hfq⟩ := hsurj p hp
    have key : ∀ k, k ≤ r → ∃ s t, s < n ^ r ∧ t < n ^ r ∧
        ∀ b, 1 ≤ b → b ≤ k → dig n s b = p ∧ dig n t b = q := by
      intro k
      induction k with
      | zero => intro _; exact ⟨0, 0, pow_pos hn r, pow_pos hn r, fun b hb hbk => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨s, t, hs, ht, hst⟩ := ih (by omega)
        refine ⟨setDig n s (k + 1) p, setDig n t (k + 1) q, setDig_lt n s (k + 1) p r hn (by omega) hk hp hs,
          setDig_lt n t (k + 1) q r hn (by omega) hk hq ht, ?_⟩
        intro b hb hbk
        by_cases hbe : b = k + 1
        · subst hbe
          exact ⟨dig_setDig_self n s _ p hn hp, dig_setDig_self n t _ q hn hq⟩
        · rw [dig_setDig_ne n s (k + 1) b p hn (by omega) hb hbe hp,
            dig_setDig_ne n t (k + 1) b q hn (by omega) hb hbe hq]
          exact hst b hb (by omega)
    obtain ⟨s, t, hs, ht, hst⟩ := key r le_rfl
    refine ⟨s, t, hs, ht, f, B, hP, fun b hb hbr => ?_⟩
    obtain ⟨h1, h2⟩ := hst b hb hbr
    rw [h1, h2]
    exact ⟨hfq, hBp⟩

end PEqualNP.Outside.L_lib_25360_aux

theorem PEqualNP.Outside.L_lib_25360 :
  ∀ (r n m m' : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop), 1 ≤ r → 1 ≤ n →
    (∀ f B, P f B → (∀ q : ℕ, q < n → f q < n) ∧ (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧ (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q')) →
    (∀ f B, P f B → ∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ f B, P f B → ∀ S : Finset ℕ, S.card + 1 ≤ r → (∀ p ∈ S, p < n ∧ ¬ B p) →
      ∃ f' B', P f' B' ∧ (∀ p ∈ S, ¬ B' p) ∧ (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → f q ∈ S → f' q = f q) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q))) →
    (∃ f B, P f B ∧ ∃ p : ℕ, p < n ∧ ¬ B p) →
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
         PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  exact PEqualNP.Outside.L_lib_25360_aux.main
