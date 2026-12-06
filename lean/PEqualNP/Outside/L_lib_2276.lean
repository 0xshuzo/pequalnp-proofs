import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2276_aux

private def permit (d a b : Bool) : Prop :=
  @ite Prop (d = true) (Classical.propDecidable _) (b = false ∨ a = true) (a = false ∨ b = true)

private theorem propIte (p a b : Prop) [Decidable p] :
    (if p then a else b) ↔ (p → a) ∧ (¬p → b) := by
  by_cases h : p <;> simp [h]

private theorem self_permit (d a : Bool) : permit d a a := by
  cases d <;> cases a <;> simp [permit]

private theorem left_pin (d a : Bool) : (permit d a false ∧ permit d a true) ↔ a = d := by
  cases d <;> cases a <;> simp [permit]

private theorem right_pin (d a : Bool) : (permit d false a ∧ permit d true a) ↔ a = !d := by
  cases d <;> cases a <;> simp [permit]

private theorem both_edges {d a b A B : Bool}
    (ha : a ≠ A) (hb : b ≠ B) (h : permit d a b) (H : permit d A B) :
    a = b ∧ A = B := by
  cases d <;> cases a <;> cases b <;> cases A <;> cases B <;> simp [permit] at ha hb h H ⊢

private theorem bool_choice (a b : Bool) : a = b ∨ a = !b := by
  cases a <;> cases b <;> simp

private theorem interval_eq (l j : Nat) : Finset.Ico l j.succ = Finset.Icc l j := by
  ext i
  simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]

private theorem sumSplit (f : Nat → Nat) {l j n : Nat} (hl : l ≤ j) (hj : j < n) :
    (∑ i ∈ Finset.range n, f i) =
      (∑ i ∈ Finset.range l, f i) + (∑ i ∈ Finset.Icc l j, f i) +
        ∑ i ∈ Finset.Ico (j+1) n, f i := by
  rw [← Finset.sum_range_add_sum_Ico f (Nat.succ_le_of_lt hj),
    ← Finset.sum_range_add_sum_Ico f (Nat.le_succ_of_le hl), interval_eq]

private theorem split_pair (n t : Nat) (up : Nat → Bool) (c : Nat → Bool → Nat)
    (x y : Nat → Bool)
    (hx : (∀ i, i+1 < n → permit (up i) (x i) (x (i+1))) ∧
      (∑ i ∈ Finset.range n, c i (x i)) ≤ t)
    (hy : (∀ i, i+1 < n → permit (up i) (y i) (y (i+1))) ∧
      (∑ i ∈ Finset.range n, c i (y i)) ≤ t)
    (hne : ∃ i < n, x i ≠ y i) :
    ∃ l j, l ≤ j ∧ j < n ∧ (∀ i ∈ Finset.Icc l j, x i ≠ y i) ∧
      ∃ a b : Nat → Bool,
      ((∀ i, i+1 < n → permit (up i) (a i) (a (i+1))) ∧ (∑ i ∈ Finset.range n, c i (a i)) ≤ t) ∧
      ((∀ i, i+1 < n → permit (up i) (b i) (b (i+1))) ∧ (∑ i ∈ Finset.range n, c i (b i)) ≤ t) ∧
      ∀ i < n, if l ≤ i ∧ i ≤ j then a i = false ∧ b i = true else a i = b i := by
  classical
  let l := Nat.find hne
  have hl : l < n ∧ x l ≠ y l := Nat.find_spec hne
  have hp (i : Nat) (hi : i < l) : x i = y i := by
    by_contra h
    exact Nat.find_min hne hi ⟨hi.trans hl.1, h⟩
  have ex : ∃ h, l < h ∧ (h = n ∨ (h < n ∧ x h = y h)) := ⟨n, hl.1, Or.inl rfl⟩
  let h := Nat.find ex
  have hh : l < h ∧ (h = n ∨ (h < n ∧ x h = y h)) := Nat.find_spec ex
  have hhn : h ≤ n := hh.2.elim (fun he => he.le) (fun he => he.1.le)
  have last (i : Nat) (hi : l ≤ i) (hih : i < h) : x i ≠ y i := by
    by_cases he : i = l
    · simpa [he] using hl.2
    intro hEq
    exact Nat.find_min ex hih ⟨by omega, Or.inr ⟨by omega, hEq⟩⟩
  let j := h - 1
  have hj : j + 1 = h := by dsimp [j]; omega
  have hlj : l ≤ j := by omega
  have hjn : j < n := by omega
  let inside (i : Nat) := l ≤ i ∧ i ≤ j
  have hbits (i : Nat) (hi : inside i) : x i = x l ∧ y i = y l := by
    induction i with
    | zero =>
      have he : l = 0 := Nat.eq_zero_of_le_zero hi.1
      simp [he]
    | succ i ih =>
      by_cases he : i+1 = l
      · simp [he]
      have hli : l ≤ i := by have := hi.1; omega
      have hij : i+1 ≤ j := hi.2
      have hs := both_edges (last i hli (by omega)) (last (i+1) hi.1 (by omega))
        (hx.1 i (by omega)) (hy.1 i (by omega))
      exact ⟨hs.1.symm.trans (ih ⟨hli, by omega⟩).1, hs.2.symm.trans (ih ⟨hli, by omega⟩).2⟩
  let join (a b : Nat → Bool) (i : Nat) := if inside i then b i else a i
  have valid (a b : Nat → Bool)
      (ha : ∀ i, i+1 < n → permit (up i) (a i) (a (i+1)))
      (hb : ∀ i, i+1 < n → permit (up i) (b i) (b (i+1)))
      (hleft : ∀ i < l, a i = b i) (hright : h < n → a h = b h) :
      ∀ i, i+1 < n → permit (up i) (join a b i) (join a b (i+1)) := by
    intro i hi
    have ha' := ha i hi
    have hb' := hb i hi
    by_cases h1 : inside i <;> by_cases h2 : inside (i+1)
    · simpa [join, h1, h2] using hb'
    · have hh' : i+1 = h := by
        have h3 := h1.1
        have h4 := h1.2
        change ¬(l ≤ i+1 ∧ i+1 ≤ j) at h2
        omega
      have hs : a (i+1) = b (i+1) := by rw [hh']; exact hright (hh' ▸ hi)
      simpa [join, h1, h2, hs] using hb'
    · have hil : i < l := by
        have h3 := h2.2
        change ¬(l ≤ i ∧ i ≤ j) at h1
        omega
      simpa [join, h1, h2, hleft i hil] using hb'
    · simpa [join, h1, h2] using ha'
  have hr' (hh' : h < n) : x h = y h := hh.2.elim (fun he => by omega) And.right
  have hcost : (∑ i ∈ Finset.range n, c i (join x y i)) +
      (∑ i ∈ Finset.range n, c i (join y x i)) =
      (∑ i ∈ Finset.range n, c i (x i)) + (∑ i ∈ Finset.range n, c i (y i)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : inside i <;> simp [join, hi, Nat.add_comm]
  have hbudget := hx.2
  have hbudget' := hy.2
  have hgood : (∑ i ∈ Finset.range n, c i (join x y i)) ≤ t ∨
      (∑ i ∈ Finset.range n, c i (join y x i)) ≤ t := by omega
  refine ⟨l, j, hlj, hjn, fun i hi => ?_, ?_⟩
  · obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
    exact last i hi1 (by omega)
  · have final (a b : Nat → Bool)
        (ha : (∀ i, i+1 < n → permit (up i) (a i) (a (i+1))) ∧ (∑ i ∈ Finset.range n, c i (a i)) ≤ t)
        (hb : (∀ i, i+1 < n → permit (up i) (b i) (b (i+1))) ∧ (∑ i ∈ Finset.range n, c i (b i)) ≤ t)
        (hab : ∀ i < n, (inside i → a i ≠ b i ∧ a i = a l) ∧ (¬ inside i → a i = b i)) :
        ∃ A B : Nat → Bool,
        ((∀ i, i+1 < n → permit (up i) (A i) (A (i+1))) ∧ (∑ i ∈ Finset.range n, c i (A i)) ≤ t) ∧
        ((∀ i, i+1 < n → permit (up i) (B i) (B (i+1))) ∧ (∑ i ∈ Finset.range n, c i (B i)) ≤ t) ∧
        ∀ i < n, if l ≤ i ∧ i ≤ j then A i = false ∧ B i = true else A i = B i := by
      cases hA : a l with
      | false =>
        refine ⟨a, b, ha, hb, fun i hi => ?_⟩
        by_cases hs : inside i
        · have ⟨hd, he⟩ := (hab i hi).1 hs
          have hfalse := he.trans hA
          have htrue : b i = true := by cases hB : b i <;> simp_all
          simpa [inside, hs] using (And.intro hfalse htrue)
        · simpa [inside, hs] using (hab i hi).2 hs
      | true =>
        refine ⟨b, a, hb, ha, fun i hi => ?_⟩
        by_cases hs : inside i
        · have ⟨hd, he⟩ := (hab i hi).1 hs
          have htrue := he.trans hA
          have hfalse : b i = false := by cases hB : b i <;> simp_all
          simpa [inside, hs] using (And.intro hfalse htrue)
        · simpa [inside, hs] using ((hab i hi).2 hs).symm
    rcases hgood with hx' | hy'
    · refine final x (join x y) hx ⟨valid x y hx.1 hy.1 hp hr', hx'⟩ fun i hi => ⟨?_, ?_⟩
      · intro hs
        have hd := last i hs.1 (by have := hs.2; omega)
        exact ⟨by simpa [join, hs] using hd, (hbits i hs).1⟩
      · intro hs
        simp [join, hs]
    · refine final y (join y x) hy ⟨valid y x hy.1 hx.1 (fun i hi => (hp i hi).symm)
        (fun hi => (hr' hi).symm), hy'⟩ fun i hi => ⟨?_, ?_⟩
      · intro hs
        have hd := last i hs.1 (by have := hs.2; omega)
        exact ⟨by simpa [join, hs] using Ne.symm hd, (hbits i hs).2⟩
      · intro hs
        simp [join, hs]

private def packing (T : Nat → Nat → Nat) (t : Nat) (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | j+1 => max (packing T t j) ((Finset.range (j+1)).sup fun l =>
      if h : l < j+1 then if T l j ≤ t then packing T t l + 1 else 0 else 0)
termination_by i

private theorem pack_step (T : Nat → Nat → Nat) (t j : Nat) :
    packing T t (j+1) = max (packing T t j)
      ((Finset.range (j+1)).sup fun l => if T l j ≤ t then packing T t l+1 else 0) := by
  rw [packing]
  congr 1
  exact Finset.sup_congr rfl fun l hl => by simp [Finset.mem_range.mp hl]

private theorem fin_sum (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n, f i.val) = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]; simp [ih]

private theorem bank_pack (T : Nat → Nat → Nat) (t n b r : Nat) (hr : 0 < r) :
    (∃ w : Nat → Nat, (∑ i ∈ Finset.range n, w i) ≤ b ∧
       ∀ l j, l ≤ j → j < n → T l j ≤ t → r ≤ ∑ i ∈ Finset.Icc l j, w i) ↔
    r * packing T t n ≤ b := by
  let p := packing T t
  have h0 : p 0 = 0 := by simp [p, packing]
  have hp (j : Nat) := pack_step T t j
  have hmono : Monotone p := monotone_nat_of_le_succ fun j => by
    change packing T t j ≤ packing T t (j+1)
    rw [hp]
    exact le_max_left _ _
  constructor
  · rintro ⟨w, hw, hW⟩
    suffices hh : ∀ j ≤ n, r * p j ≤ ∑ i ∈ Finset.range j, w i from (hh n le_rfl).trans hw
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      cases j with
      | zero => simp [h0]
      | succ j =>
        rw [show p (j+1) = _ from hp j, mul_max]
        apply max_le
        · rw [Finset.sum_range_succ]
          exact (ih j (by omega) (by omega)).trans (Nat.le_add_right _ _)
        · rw [Nat.mul_comm r, ← Nat.le_div_iff_mul_le hr]
          apply Finset.sup_le_iff.mpr
          intro l hl
          by_cases ht : T l j ≤ t
          · have hlj : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
            have hℓ := ih l (by omega) (by omega)
            have hg := hW l j hlj (by omega) ht
            rw [ite_eq_left ht, Nat.le_div_iff_mul_le hr, Nat.add_mul, Nat.one_mul,
              Nat.mul_comm _ r, ← Finset.sum_range_add_sum_Ico w (Nat.le_succ_of_le hlj),
              interval_eq]
            exact Nat.add_le_add hℓ hg
          · simp [ht]
  · intro hb
    let w (i : Nat) := r * (p (i+1) - p i)
    have telescope (j : Nat) : (∑ i ∈ Finset.range j, w i) = r * p j := by
      induction j with
      | zero => simp [h0]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, ← Nat.mul_add]
        congr 1
        exact Nat.add_sub_of_le (hmono (Nat.le_succ j))
    refine ⟨w, (telescope n).trans_le hb, ?_⟩
    intro l j hlj _ ht
    have hs : p l+1 ≤ p (j+1) := by
      rw [show p (j+1) = _ from hp j]
      exact (Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hlj))
        (by simp [ht, p])).trans (le_max_right _ _)
    have he := Finset.sum_range_add_sum_Ico w (Nat.le_succ_of_le hlj)
    rw [telescope, telescope, interval_eq] at he
    change r * p l + (∑ i ∈ Finset.Icc l j, w i) = r * p (j+1) at he
    have hh := Nat.mul_le_mul_left r hs
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

end PEqualNP.Outside.L_lib_2276_aux

theorem PEqualNP.Outside.L_lib_2276 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 0 < n → ∀ (up : Nat → Bool) (c : Nat → Bool → Nat),
  let allowed := fun (d a b : Bool) =>
    if d then b = false ∨ a = true else a = false ∨ b = true
  let ok := fun (t : Nat) (x : Nat → Bool) =>
    (∀ i, i+1 < n → allowed (up i) (x i) (x (i+1))) ∧
    (∑ i ∈ Finset.range n, c i (x i)) ≤ t
  ∃ L R : Nat → Bool → Nat,
    (∀ b, L 0 b = c 0 b ∧ R (n-1) b = c (n-1) b) ∧
    (∀ i, i+1 < n → ∀ b, L (i+1) b = c (i+1) b +
      (if allowed (up i) (!b) b then min (L i b) (L i (!b)) else L i b)) ∧
    (∀ i, i+1 < n → ∀ a, R i a = c i a +
      (if allowed (up i) a (!a) then min (R (i+1) a) (R (i+1) (!a)) else R (i+1) a)) ∧
    let T := fun (l j : Nat) =>
      (if l = 0 then 0 else L (l-1) (up (l-1))) +
      (if j+1 = n then 0 else R (j+1) (!(up j))) +
      max (∑ i ∈ Finset.Icc l j, c i false) (∑ i ∈ Finset.Icc l j, c i true)
    ∀ t : Nat,
      (∀ l j, l ≤ j → j < n → (T l j ≤ t ↔ ∃ x y : Nat → Bool,
        ok t x ∧ ok t y ∧ ∀ i, i < n →
          (if l ≤ i ∧ i ≤ j then x i = false ∧ y i = true else x i = y i))) ∧
      ∃ pack : Nat → Nat, pack 0 = 0 ∧
        (∀ j, j < n → pack (j+1) = max (pack j)
          ((Finset.range (j+1)).sup (fun l => if T l j ≤ t then pack l + 1 else 0))) ∧
        ∀ b r : Nat, 0 < r →
          ((∃ w : Fin n → Nat, (∑ i, w i) ≤ b ∧
            ∀ x y : Nat → Bool, ok t x → ok t y → (∃ i < n, x i ≠ y i) →
            r ≤ (∑ i : Fin n, if x i.val ≠ y i.val then w i else 0)) ↔ r * pack n ≤ b) := by
  classical
  intro n hn up c allowed ok
  let LC (i : Nat) (b : Bool) (x : Nat → Bool) :=
    x i = b ∧ ∀ j < i, allowed (up j) (x j) (x (j+1))
  let RC (i : Nat) (b : Bool) (x : Nat → Bool) :=
    x i = b ∧ ∀ j, i ≤ j → j+1 < n → allowed (up j) (x j) (x (j+1))
  let lp (i : Nat) (x : Nat → Bool) := ∑ j ∈ Finset.range (i+1), c j (x j)
  let rp (i : Nat) (x : Nat → Bool) := ∑ j ∈ Finset.Ico i n, c j (x j)
  have LEx (i : Nat) (b : Bool) : ∃ s, ∃ x, LC i b x ∧ lp i x = s :=
    ⟨_, fun _ => b, ⟨rfl, fun j _ => L_lib_2276_aux.self_permit (up j) b⟩, rfl⟩
  have REx (i : Nat) (b : Bool) : ∃ s, ∃ x, RC i b x ∧ rp i x = s :=
    ⟨_, fun _ => b, ⟨rfl, fun j _ _ => L_lib_2276_aux.self_permit (up j) b⟩, rfl⟩
  let L (i : Nat) (b : Bool) := Nat.find (LEx i b)
  let R (i : Nat) (b : Bool) := Nat.find (REx i b)
  have hL (i : Nat) (b : Bool) : ∃ x, LC i b x ∧ lp i x = L i b := Nat.find_spec (LEx i b)
  have hR (i : Nat) (b : Bool) : ∃ x, RC i b x ∧ rp i x = R i b := Nat.find_spec (REx i b)
  have Llo (i : Nat) (b : Bool) (x : Nat → Bool) (h : LC i b x) : L i b ≤ lp i x :=
    Nat.find_min' (LEx i b) ⟨x, h, rfl⟩
  have Rlo (i : Nat) (b : Bool) (x : Nat → Bool) (h : RC i b x) : R i b ≤ rp i x :=
    Nat.find_min' (REx i b) ⟨x, h, rfl⟩
  have addL (i : Nat) (b : Nat → Bool) : lp (i+1) b = lp i b + c (i+1) (b (i+1)) := by
    exact Finset.sum_range_succ _ _
  have addR (i : Nat) (x : Nat → Bool) (hi : i < n) :
      rp i x = c i (x i) + rp (i+1) x := by
    dsimp [rp]
    rw [← Finset.insert_Ico_succ_left_eq_Ico hi, Finset.sum_insert (by simp)]
    rfl
  refine ⟨L, R, ?_, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨x,hx,hxc⟩ := hL 0 b
    obtain ⟨y,hy,hyc⟩ := hR (n-1) b
    have hn' : n - 1 + 1 = n := by omega
    exact ⟨by simpa [lp, hx.1] using hxc.symm, by
      rw [← hyc, addR _ y (by omega), hn', hy.1]
      simp [rp]⟩
  · intro i hi b
    let D := if allowed (up i) (!b) b then min (L i b) (L i (!b)) else L i b
    change L (i+1) b = c (i+1) b + _
    have hD : D = @ite Nat (allowed (up i) (!b) b) (Classical.propDecidable _)
        (min (L i b) (L i (!b))) (L i b) := by
      by_cases h : allowed (up i) (!b) b <;> simp [D, h]
    rw [← hD]
    apply le_antisymm
    · have choose : ∃ a : Bool, allowed (up i) a b ∧ L i a = D := by
        by_cases h : allowed (up i) (!b) b
        · by_cases hh : L i b ≤ L i (!b)
          · exact ⟨b, L_lib_2276_aux.self_permit _ _, by simp [D, h, min_eq_left hh]⟩
          · exact ⟨!b, h, by simp [D, h, min_eq_right (le_of_not_ge hh)]⟩
        · exact ⟨b, L_lib_2276_aux.self_permit _ _, by simp [D, h]⟩
      obtain ⟨a, hab, ha⟩ := choose
      obtain ⟨x,hx,hxc⟩ := hL i a
      let y (j : Nat) := if j ≤ i then x j else b
      have hyi : y (i+1) = b := by simp [y]
      have hy : LC (i+1) b y := ⟨hyi, fun j hj => by
        by_cases he : j = i
        · subst j
          simpa [y, hx.1] using hab
        · have hh : j+1 ≤ i := by omega
          simpa [y, hh, show j ≤ i by omega] using hx.2 j (by omega)⟩
      have heq : lp i y = lp i x := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [y, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
      have hh := Llo (i+1) b y hy
      rw [addL, heq, hxc, ha, hyi] at hh
      simpa [Nat.add_comm] using hh
    · obtain ⟨x,hx,hxc⟩ := hL (i+1) b
      have hmin : D ≤ L i (x i) := by
        rcases L_lib_2276_aux.bool_choice (x i) b with h | h
        · rw [h]
          by_cases h' : allowed (up i) (!b) b <;> simp [D, h']
        · have h' := hx.2 i (Nat.lt_succ_self i)
          rw [h, hx.1] at h'
          rw [h]
          simp [D, h']
      have hh := Llo i (x i) x ⟨rfl, fun j hj => hx.2 j (by omega)⟩
      rw [← hxc, addL, hx.1, Nat.add_comm]
      exact Nat.add_le_add_right (hmin.trans hh) _
  · intro i hi a
    let D := if allowed (up i) a (!a) then min (R (i+1) a) (R (i+1) (!a)) else R (i+1) a
    change R i a = c i a + _
    have hD : D = @ite Nat (allowed (up i) a (!a)) (Classical.propDecidable _)
        (min (R (i+1) a) (R (i+1) (!a))) (R (i+1) a) := by
      by_cases h : allowed (up i) a (!a) <;> simp [D, h]
    rw [← hD]
    apply le_antisymm
    · have choose : ∃ b : Bool, allowed (up i) a b ∧ R (i+1) b = D := by
        by_cases h : allowed (up i) a (!a)
        · by_cases hh : R (i+1) a ≤ R (i+1) (!a)
          · exact ⟨a, L_lib_2276_aux.self_permit _ _, by simp [D, h, min_eq_left hh]⟩
          · exact ⟨!a, h, by simp [D, h, min_eq_right (le_of_not_ge hh)]⟩
        · exact ⟨a, L_lib_2276_aux.self_permit _ _, by simp [D, h]⟩
      obtain ⟨b, hab, hb⟩ := choose
      obtain ⟨x,hx,hxc⟩ := hR (i+1) b
      let y (j : Nat) := if i < j then x j else a
      have hyi : y i = a := by simp [y]
      have hy : RC i a y := ⟨hyi, fun j hj hj' => by
        by_cases he : j = i
        · subst j
          simpa [y, hx.1] using hab
        · have hh : i+1 ≤ j := by omega
          simpa [y, show i < j by omega, show i < j+1 by omega] using hx.2 j hh hj'⟩
      have heq : rp (i+1) y = rp (i+1) x := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [y, show i < j from (Finset.mem_Ico.mp hj).1]
      have hh := Rlo i a y hy
      rw [addR i y (by omega), hyi, heq, hxc, hb] at hh
      exact hh
    · obtain ⟨x,hx,hxc⟩ := hR i a
      have hmin : D ≤ R (i+1) (x (i+1)) := by
        rcases L_lib_2276_aux.bool_choice (x (i+1)) a with h | h
        · rw [h]
          by_cases h' : allowed (up i) a (!a) <;> simp [D, h']
        · have h' := hx.2 i le_rfl hi
          rw [h, hx.1] at h'
          rw [h]
          simp [D, h']
      have hh := Rlo (i+1) (x (i+1)) x ⟨rfl, fun j hj => hx.2 j (by omega)⟩
      rw [← hxc, addR _ x (by omega), hx.1]
      exact Nat.add_le_add_left (hmin.trans hh) _
  intro T t
  have interval (l j : Nat) (hl : l ≤ j) (hj : j < n) :
      T l j ≤ t ↔ ∃ x y : Nat → Bool, ok t x ∧ ok t y ∧ ∀ i, i < n →
        (if l ≤ i ∧ i ≤ j then x i = false ∧ y i = true else x i = y i) := by
    let Ll := if l = 0 then 0 else L (l-1) (up (l-1))
    let Rr := if j+1 = n then 0 else R (j+1) (!(up j))
    let M (a : Bool) := ∑ i ∈ Finset.Icc l j, c i a
    have hT : T l j = Ll + Rr + max (M false) (M true) := by
      unfold T
      congr 1 <;> congr 1 <;> (first | rfl | split <;> simp_all [Ll,Rr])
    constructor
    · intro hb
      rw [hT] at hb
      obtain ⟨xl,hlx,hlc⟩ := hL (l-1) (up (l-1))
      obtain ⟨xr,hrx,hrc⟩ := hR (j+1) (!(up j))
      let x (b : Bool) (i : Nat) := if i < l then xl i else if i ≤ j then b else xr i
      have fits (a : Bool) : ok t (x a) := by
        constructor
        · intro i hi
          by_cases hil : i < l
          · by_cases hi' : i+1 < l
            · simpa [x,hil,hi'] using hlx.2 i (by omega)
            · have he : i = l-1 := by omega
              have hd : xl i = up i := by rw [he]; exact hlx.1
              have hpin := (L_lib_2276_aux.left_pin (up i) (xl i)).mpr hd
              have hj' : i+1 ≤ j := by omega
              cases a
              · simpa [x,hil,hi',hj', allowed, L_lib_2276_aux.permit] using hpin.1
              · simpa [x,hil,hi',hj', allowed, L_lib_2276_aux.permit] using hpin.2
          · have hil' : ¬ i+1 < l := by omega
            by_cases hij : i ≤ j
            · by_cases hij' : i+1 ≤ j
              · simp [x,hil,hil',hij,hij', allowed, L_lib_2276_aux.permit]
              · have he : i = j := by omega
                subst i
                have hpin := (L_lib_2276_aux.right_pin (up j) (xr (j+1))).mpr hrx.1
                cases a
                · simpa [x,hil,hil',hij', allowed, L_lib_2276_aux.permit] using hpin.1
                · simpa [x,hil,hil',hij', allowed, L_lib_2276_aux.permit] using hpin.2
            · have hij' : ¬ i+1 ≤ j := by omega
              simpa [x,hil,hil',hij,hij'] using hrx.2 i (by omega) hi
        · have H1 : (∑ i ∈ Finset.range l, c i (x a i)) = Ll := by
            by_cases h : l = 0
            · simp [h, Ll]
            · have hh : l-1+1 = l := by omega
              change (∑ i ∈ Finset.range (l-1+1), c i (xl i)) = _ at hlc
              rw [hh] at hlc
              rw [show Ll = L (l-1) (up (l-1)) by simp [Ll,h], ← hlc]
              exact Finset.sum_congr rfl fun i hi => by simp [x, Finset.mem_range.mp hi]
          have H2 : (∑ i ∈ Finset.Icc l j, c i (x a i)) = M a := by
            exact Finset.sum_congr rfl fun i hi => by
              obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
              simp [x, Nat.not_lt.mpr hi1, hi2]
          have H3 : (∑ i ∈ Finset.Ico (j+1) n, c i (x a i)) = Rr := by
            by_cases h : j+1 = n
            · simp [Rr,h]
            · rw [show Rr = R (j+1) (!(up j)) by simp [Rr,h], ← hrc]
              exact Finset.sum_congr rfl fun i hi => by
                have := (Finset.mem_Ico.mp hi).1
                simp [x, show ¬ i < l by omega, show ¬ i ≤ j by omega]
          have hM : M a ≤ max (M false) (M true) := by cases a; exact le_max_left _ _; exact le_max_right _ _
          change (∑ i ∈ Finset.range n, c i (x a i)) ≤ t
          rw [L_lib_2276_aux.sumSplit (fun i => c i (x a i)) hl hj, H1,H2,H3]
          omega
      refine ⟨x false, x true, fits false, fits true, fun i _ => ?_⟩
      by_cases hi : i < l
      · simp [x,hi,Nat.not_le.mpr hi]
      · by_cases hi' : i ≤ j <;> simp [x,hi,hi',Nat.le_of_not_gt hi]
    · rintro ⟨x,y,hx,hy,hxy⟩
      have inrange (i : Nat) (hi : l ≤ i ∧ i ≤ j) : x i = false ∧ y i = true := by
        simpa [hi] using hxy i (hi.2.trans_lt hj)
      have outside (i : Nat) (hi : i < n) (h : ¬(l ≤ i ∧ i ≤ j)) : x i = y i := by
        simpa [h] using hxy i hi
      have lef (hh : l ≠ 0) : x (l-1) = up (l-1) ∧ y (l-1) = up (l-1) := by
        have he : l-1+1 = l := by omega
        have hp := hx.1 (l-1) (by omega)
        have hq := hy.1 (l-1) (by omega)
        have hs := outside (l-1) (by omega) (by omega)
        rw [he, (inrange l ⟨le_rfl,hl⟩).1] at hp
        rw [he, (inrange l ⟨le_rfl,hl⟩).2, ← hs] at hq
        have hd := (L_lib_2276_aux.left_pin _ _).mp ⟨hp,hq⟩
        exact ⟨hd, hs.symm.trans hd⟩
      have rig (hh : j+1 ≠ n) : x (j+1) = !(up j) ∧ y (j+1) = !(up j) := by
        have hp := hx.1 j (by omega)
        have hq := hy.1 j (by omega)
        have hs := outside (j+1) (by omega) (by omega)
        rw [(inrange j ⟨hl,le_rfl⟩).1] at hp
        rw [(inrange j ⟨hl,le_rfl⟩).2, ← hs] at hq
        have hd := (L_lib_2276_aux.right_pin _ _).mp ⟨hp,hq⟩
        exact ⟨hd, hs.symm.trans hd⟩
      have charge (z : Nat → Bool) (hz : ok t z) (a : Bool)
          (hL' : l ≠ 0 → z (l-1) = up (l-1)) (hR' : j+1 ≠ n → z (j+1) = !(up j))
          (hM : ∀ i ∈ Finset.Icc l j, z i = a) : Ll + Rr + M a ≤ t := by
        have h1 : Ll ≤ ∑ i ∈ Finset.range l, c i (z i) := by
          by_cases hlz : l = 0
          · simp [Ll,hlz]
          · have h := Llo (l-1) (up (l-1)) z ⟨hL' hlz, fun i hi => hz.1 i (by omega)⟩
            change _ ≤ ∑ i ∈ Finset.range (l-1+1), c i (z i) at h
            rw [show l-1+1 = l by omega] at h
            simpa [Ll,hlz] using h
        have h2 : Rr ≤ ∑ i ∈ Finset.Ico (j+1) n, c i (z i) := by
          by_cases h : j+1 = n
          · simp [Rr,h]
          · simpa [Rr,h] using Rlo (j+1) (!(up j)) z ⟨hR' h, fun i _ hi => hz.1 i hi⟩
        have h3 : (∑ i ∈ Finset.Icc l j, c i (z i)) = M a := by
          exact Finset.sum_congr rfl fun i hi => by rw [hM i hi]
        have hh := hz.2
        rw [L_lib_2276_aux.sumSplit (fun i => c i (z i)) hl hj, h3] at hh
        omega
      have h1 := charge x hx false (fun h => (lef h).1) (fun h => (rig h).1)
        (fun i hi => (inrange i (Finset.mem_Icc.mp hi)).1)
      have h2 := charge y hy true (fun h => (lef h).2) (fun h => (rig h).2)
        (fun i hi => (inrange i (Finset.mem_Icc.mp hi)).2)
      rw [hT]
      omega
  refine ⟨?_, L_lib_2276_aux.packing T t, by simp [L_lib_2276_aux.packing], ?_, ?_⟩
  · simpa only [L_lib_2276_aux.propIte] using interval
  · intro j _
    rw [L_lib_2276_aux.pack_step]
    congr 1
    exact Finset.sup_congr rfl fun l _ => by by_cases h : T l j ≤ t <;> simp [h]
  · intro b r hr
    rw [← L_lib_2276_aux.bank_pack T t n b r hr]
    constructor
    · rintro ⟨w,hw,hbank⟩
      let W (i : Nat) := if hi : i < n then w ⟨i,hi⟩ else 0
      have hw' : (∑ i : Fin n, W i.val) = ∑ i : Fin n, w i := by simp [W]
      refine ⟨W, ?_, fun l j hlj hj ht => ?_⟩
      · rw [← L_lib_2276_aux.fin_sum, hw']
        exact hw
      · obtain ⟨x,y,hx,hy,hxy⟩ := (interval l j hlj hj).mp ht
        have hd (i : Nat) (hi : i < n) : x i ≠ y i ↔ l ≤ i ∧ i ≤ j := by
          by_cases h : l ≤ i ∧ i ≤ j
          · obtain ⟨hf,ht⟩ := by simpa [h] using hxy i hi
            simp [hf,ht,h]
          · have he : x i = y i := by simpa [h] using hxy i hi
            simp [he,h]
        have hc := hbank x y hx hy ⟨l, hlj.trans_lt hj, (hd l (hlj.trans_lt hj)).mpr ⟨le_rfl,hlj⟩⟩
        have he : (∑ i : Fin n, @ite Nat (x i.val ≠ y i.val) (Classical.propDecidable _) (w i) 0) =
            ∑ i ∈ Finset.Icc l j, W i := by
          rw [show Finset.Icc l j = (Finset.range n).filter (fun i => l ≤ i ∧ i ≤ j) by
            ext i; simp [Finset.mem_range]; omega, Finset.sum_filter, ← L_lib_2276_aux.fin_sum]
          exact Finset.sum_congr rfl fun i _ => by
            by_cases h : l ≤ i.val ∧ i.val ≤ j
            · simp [W, h, (hd i.val i.isLt).mpr h]
            · have hn' : ¬(x i.val ≠ y i.val) := fun h' => h ((hd i.val i.isLt).mp h')
              simp [W, h, not_not.mp hn']
        exact he ▸ hc
    · rintro ⟨w,hw,hbank⟩
      refine ⟨fun i => w i.val, by simpa [L_lib_2276_aux.fin_sum] using hw, ?_⟩
      intro x y hx hy hd
      obtain ⟨l,j,hlj,hjn,hsub,a,c',ha,hc,hac⟩ := L_lib_2276_aux.split_pair n t up c x y hx hy hd
      have ht := (interval l j hlj hjn).mpr ⟨a,c',ha,hc,hac⟩
      apply (hbank l j hlj hjn ht).trans
      rw [L_lib_2276_aux.fin_sum n (fun i => @ite Nat (x i ≠ y i) (Classical.propDecidable _) (w i) 0)]
      calc
        _ = ∑ i ∈ Finset.Icc l j, @ite Nat (x i ≠ y i) (Classical.propDecidable _) (w i) 0 :=
          Finset.sum_congr rfl (fun i hi => by simp [hsub i hi])
        _ ≤ ∑ i ∈ Finset.range n, @ite Nat (x i ≠ y i) (Classical.propDecidable _) (w i) 0 := by
          apply Finset.sum_le_sum_of_subset
          intro i hi
          exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hi).2.trans_lt hjn)
