import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace PEqualNP.Outside.L_lib_2529

private def tied (z : Fin 3 → ℤ) : Prop :=
  min (z 0) (z 1) ≤ z 2 ∧ min (z 0) (z 2) ≤ z 1 ∧ min (z 1) (z 2) ≤ z 0

private def ray (x y : ℤ) : Prop :=
  (x = 0 ∧ 0 ≤ y) ∨ (y = 0 ∧ 0 ≤ x) ∨ (x = y ∧ x ≤ 0)

private theorem tied_ray (z : Fin 3 → ℤ) : tied z ↔ ray (z 1 - z 0) (z 2 - z 0) := by
  unfold tied ray
  omega

set_option maxHeartbeats 2500000 in
private theorem four_points (x y a b c d : ℤ) (_ha : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0)
    (h₀ : ray x y) (h₁ : ray (x+a) (y+b)) (h₂ : ray (x+c) (y+d))
    (h₃ : ray (x+a+c) (y+b+d)) :
    (x = 0 ∧ 0 ≤ y ∧ a = 0) ∨ (y = 0 ∧ 0 ≤ x ∧ b = 0) ∨ (x = y ∧ x ≤ 0 ∧ a = b) := by
  rcases h₀ with h₀ | h₀ | h₀ <;> rcases h₁ with h₁ | h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ | h₂ <;> rcases h₃ with h₃ | h₃ | h₃ <;> omega

private theorem cases_three (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 :=
  (by decide +kernel : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) a

private noncomputable def bad {n : ℕ} (d : Fin 3 → Fin n → ℤ) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j => ∃ a b : Fin 3, d a j ≠ d b j)

private theorem mem_bad {n : ℕ} (d : Fin 3 → Fin n → ℤ) (i : Fin n) :
    i ∈ bad d ↔ ∃ a b : Fin 3, d a i ≠ d b i := by simp [bad]

private theorem safe {n : ℕ} (d : Fin 3 → Fin n → ℤ) (i : Fin n) (h : i ∉ bad d) :
    ∀ a b, d a i = d b i := by
  intro a b
  by_contra h'
  exact h ((mem_bad d i).mpr ⟨a, b, h'⟩)

private theorem bad_dir {n : ℕ} (d : Fin 3 → Fin n → ℤ) (i : Fin n) (h : i ∈ bad d) :
    d 1 i - d 0 i ≠ 0 ∨ d 2 i - d 0 i ≠ 0 := by
  obtain ⟨a,b,hab⟩ := (mem_bad d i).mp h
  by_contra! hc
  apply hab
  rcases cases_three a with rfl | rfl | rfl <;>
    rcases cases_three b with rfl | rfl | rfl <;> omega

private def scores {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (S : Finset (Fin n)) (a : Fin 3) : ℤ := u a + ∑ j ∈ S, d a j

private def flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then S.erase i else insert i S

private theorem flip_mem {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (h : j ≠ i) :
    j ∈ flip S i ↔ j ∈ S := by
  by_cases hi : i ∈ S <;> simp [flip,hi,h]

private theorem flip_score {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (S : Finset (Fin n)) (i : Fin n) (a : Fin 3) :
    scores u d (flip S i) a =
      scores u d S a + if i ∈ S then - d a i else d a i := by
  by_cases h : i ∈ S
  · simp only [flip, h, ite_true, scores]
    have hs := Finset.sum_erase_add S (d a) h
    omega
  · simp [flip, h, scores, Finset.sum_insert, add_left_comm, add_comm]

private theorem ray_at {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (h : ∀ S, tied (scores u d S)) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ bad d) (hj : j ∈ bad d) (S : Finset (Fin n)) :
    let z := scores u d S
    (z 0 = z 1 ∧ z 0 ≤ z 2 ∧ d 0 i = d 1 i) ∨
    (z 0 = z 2 ∧ z 0 ≤ z 1 ∧ d 0 i = d 2 i) ∨
    (z 1 = z 2 ∧ z 1 ≤ z 0 ∧ d 1 i = d 2 i) := by
  let a (r : Fin 3) := if i ∈ S then -d r i else d r i
  let b (r : Fin 3) := if j ∈ S then -d r j else d r j
  let x := scores u d S 1 - scores u d S 0
  let y := scores u d S 2 - scores u d S 0
  have hai : a 1 - a 0 ≠ 0 ∨ a 2 - a 0 ≠ 0 := by
    have hh := bad_dir d i hi
    by_cases hh' : i ∈ S <;> simp only [a, hh', ite_true, ite_false] <;> omega
  have hbj : b 1 - b 0 ≠ 0 ∨ b 2 - b 0 ≠ 0 := by
    have hh := bad_dir d j hj
    by_cases hh' : j ∈ S <;> simp only [b, hh', ite_true, ite_false] <;> omega
  have flu (r : Fin 3) : scores u d (flip (flip S i) j) r = scores u d S r + a r + b r := by
    rw [flip_score, flip_score, if_congr (flip_mem S i j hij.symm) rfl rfl]
  have h₁ : ray (x+(a 1-a 0)) (y+(a 2-a 0)) := by
    have h' := (tied_ray _).mp (h (flip S i))
    simp only [flip_score] at h'
    convert h' using 1 <;> dsimp only [x,y,a] <;> ring
  have h₂ : ray (x+(b 1-b 0)) (y+(b 2-b 0)) := by
    have h' := (tied_ray _).mp (h (flip S j))
    simp only [flip_score] at h'
    convert h' using 1 <;> dsimp only [x,y,b] <;> ring
  have h₃ : ray (x+(a 1-a 0)+(b 1-b 0)) (y+(a 2-a 0)+(b 2-b 0)) := by
    have h' := (tied_ray _).mp (h (flip (flip S i) j))
    simp only [flu] at h'
    convert h' using 1 <;> dsimp only [x,y] <;> ring
  have hf := four_points x y (a 1-a 0) (a 2-a 0) (b 1-b 0) (b 2-b 0) hai hbj
    ((tied_ray _).mp (h S)) h₁ h₂ h₃
  by_cases hS : i ∈ S <;> simp only [x,y,a,hS,ite_true,ite_false] at hf <;> dsimp only <;> omega

private theorem pair_global {n : ℕ} (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ)
    (h : ∀ S, tied (scores u d S)) {i j : Fin n} (hij : i ≠ j)
    (hi : i ∈ bad d) (hj : j ∈ bad d) :
    ∃ a b : Fin 3, a ≠ b ∧ ∀ S,
      scores u d S a = scores u d S b ∧ ∀ k, scores u d S a ≤ scores u d S k := by
  have hb := bad_dir d i hi
  by_cases h01 : d 0 i = d 1 i
  · refine ⟨0,1,by decide,fun S => ?_⟩
    have hS := ray_at u d h hij hi hj S
    dsimp only at hS
    have ht : scores u d S 0 = scores u d S 1 ∧ scores u d S 0 ≤ scores u d S 2 := by omega
    refine ⟨ht.1, fun k => ?_⟩
    rcases cases_three k with rfl | rfl | rfl <;> omega
  · by_cases h02 : d 0 i = d 2 i
    · refine ⟨0,2,by decide,fun S => ?_⟩
      have hS := ray_at u d h hij hi hj S
      dsimp only at hS
      have ht : scores u d S 0 = scores u d S 2 ∧ scores u d S 0 ≤ scores u d S 1 := by omega
      refine ⟨ht.1, fun k => ?_⟩
      rcases cases_three k with rfl | rfl | rfl <;> omega
    · refine ⟨1,2,by decide,fun S => ?_⟩
      have hS := ray_at u d h hij hi hj S
      dsimp only at hS
      have ht : scores u d S 1 = scores u d S 2 ∧ scores u d S 1 ≤ scores u d S 0 := by omega
      refine ⟨ht.1, fun k => ?_⟩
      rcases cases_three k with rfl | rfl | rfl <;> omega

private theorem min_score {n : ℕ} (c : Fin n → ℤ) (S : Finset (Fin n)) :
    (∑ j : Fin n, min 0 (c j)) ≤ ∑ j ∈ S, c j := by
  have he : (∑ j ∈ S, c j) = ∑ j : Fin n, if j ∈ S then c j else 0 := by simp
  rw [he]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

private theorem min_attained {n : ℕ} (c : Fin n → ℤ) :
    (∑ j ∈ Finset.univ.filter (fun j => c j < 0), c j) =
      ∑ j : Fin n, min 0 (c j) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : c j < 0
  · simp [hj, min_eq_right hj.le]
  · simp [hj, min_eq_left (le_of_not_gt hj)]

theorem main (n : ℕ) (u : Fin 3 → ℤ) (d : Fin 3 → Fin n → ℤ) :
    (∀ S : Finset (Fin n), tied (scores u d S)) ↔
    (∃ a b : Fin 3, a ≠ b ∧ u a = u b ∧ d a = d b ∧
      ∀ k : Fin 3, 0 ≤ u k - u a + ∑ j : Fin n, min 0 (d k j - d a j)) ∨
    ((bad d).card ≤ 1 ∧ tied u ∧ tied (scores u d Finset.univ)) := by
  constructor
  · intro h
    by_cases hbad : (bad d).card ≤ 1
    · have he : scores u d ∅ = u := by funext r; simp [scores]
      exact Or.inr ⟨hbad, he ▸ h ∅, h Finset.univ⟩
    obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hbad)
    obtain ⟨a,b,hab,hpair⟩ := pair_global u d h hij hi hj
    have hU : u a = u b := by simpa [scores] using (hpair ∅).1
    refine Or.inl ⟨a,b,hab,hU,?_,fun k => ?_⟩
    · funext j
      have h' := (hpair {j}).1
      simp [scores, hU] at h'
      exact h'
    · let S := Finset.univ.filter fun j => d k j - d a j < 0
      have h' := (hpair S).2 k
      rw [← min_attained (fun j => d k j - d a j), Finset.sum_sub_distrib]
      simp only [scores, S] at h'
      omega
  · rintro (⟨a,b,hab,hu,hd,hmin⟩ | ⟨hone,h0,hfull⟩) S
    · have he : scores u d S a = scores u d S b := by simp [scores,hu,hd]
      have hle (k : Fin 3) : scores u d S a ≤ scores u d S k := by
        have hp := min_score (fun j => d k j - d a j) S
        rw [Finset.sum_sub_distrib] at hp
        have ht := hmin k
        dsimp only [scores]
        omega
      have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      rcases cases_three a with rfl | rfl | rfl <;>
        rcases cases_three b with rfl | rfl | rfl <;> unfold tied <;> first | exact (hab rfl).elim | omega
    · by_cases hsub : bad d ⊆ S
      · let L := Finset.univ \ S
        have hsafe (i : Fin n) (hi : i ∈ L) : i ∉ bad d :=
          fun hn => (Finset.mem_sdiff.mp hi).2 (hsub hn)
        have he (a : Fin 3) : scores u d Finset.univ a =
            scores u d S a + ∑ i ∈ L, d 0 i := by
          have hh : (∑ i ∈ L, d a i) = ∑ i ∈ L, d 0 i :=
            Finset.sum_congr rfl fun i hi => safe d i (hsafe i hi) a 0
          have hsum := Finset.sum_sdiff (f := d a) S.subset_univ
          change (∑ i ∈ L, d a i) + (∑ i ∈ S, d a i) = ∑ i : Fin n, d a i at hsum
          dsimp only [scores]
          omega
        unfold tied at *
        rw [he 0, he 1, he 2] at hfull
        omega
      · have hsafe (i : Fin n) (hi : i ∈ S) : i ∉ bad d := by
          intro hib
          apply hsub
          intro j hjb
          have hji := Finset.card_le_one_iff.mp hone hjb hib
          simpa [hji] using hi
        have he (a : Fin 3) : scores u d S a = u a + ∑ i ∈ S, d 0 i := by
          exact congrArg (u a + ·) (Finset.sum_congr rfl fun i hi => safe d i (hsafe i hi) a 0)
        unfold tied at *
        rw [he 0, he 1, he 2]
        omega

open Finset

private def Q {n : ℕ} (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (i j : Fin n) :=
  f (insert i (insert j S)) - f (insert i S) - f (insert j S) + f S

private def Val {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Fin n → ℤ) (S : Finset (Fin n)) :=
  f S + ∑ i ∈ S, a i

private def marked {n : ℕ} (f : Finset (Fin n) → ℤ) (D : Finset (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (i j k : Fin n), i ∉ S → j ∉ S → k ∉ S →
      i ≠ j → j ≠ k → i ≠ k → Q f S i k < min (Q f S i j) (Q f S j k) →
      i ∈ D ∨ j ∈ D ∨ k ∈ D

private def optimal {n : ℕ} (f : Finset (Fin n) → ℤ) (D : Finset (Fin n)) : Prop :=
    ∀ (a : Fin n → ℤ) (P U : Finset (Fin n)) (r : ℕ) (path : ℕ → Finset (Fin n)),
      P ⊆ U → Disjoint (U \ P) D → path 0 = P →
      (∀ l < r, ∃ i ∈ U, i ∉ path l ∧ path (l+1) = insert i (path l) ∧
        ∀ j ∈ U, j ∉ path l → Val f a (insert i (path l)) ≤ Val f a (insert j (path l))) →
      ∀ l ≤ r, ∀ T : Finset (Fin n), P ⊆ T → T ⊆ U → T.card = P.card+l →
        Val f a (path l) ≤ Val f a T

private theorem q_symm {n : ℕ} (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (i j : Fin n) :
    Q f S i j = Q f S j i := by
  unfold Q
  rw [insert_comm i j S]
  ring

private theorem marginal {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Fin n → ℤ) (S : Finset (Fin n))
    (i j : Fin n) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    Val f a (insert i (insert j S)) - Val f a (insert j S) =
      Val f a (insert i S) - Val f a S + Q f S i j := by
  have hs : i ∉ insert j S := by simp [hij,hi]
  simp only [Val,Q,sum_insert hs,sum_insert hi,sum_insert hj]
  ring

private theorem exchange {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Fin n → ℤ)
    {P U D : Finset (Fin n)} (hM : marked f D) (hD : Disjoint (U \ P) D)
    {i : Fin n} (hi : i ∈ U) {T : Finset (Fin n)} (hT : T ⊆ U) (hit : i ∉ T)
    (S : Finset (Fin n)) :
    P ⊆ S → S ⊆ T → (T\S).Nonempty →
    (∀ k ∈ T\S, Val f a (insert i S) ≤ Val f a (insert k S)) →
    ∃ j ∈ T\S, Val f a (insert i (T.erase j)) ≤ Val f a T := by
  classical
  induction hN : (T\S).card using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    intro hPS hST hne hlocal
    obtain ⟨j,hj,hmin⟩ := exists_min_image (T\S) (Q f S i) hne
    obtain ⟨hjT,hjS⟩ := mem_sdiff.mp hj
    let S' := insert j S
    have hSS' : S ⊆ S' := subset_insert _ _
    have hS'T : S' ⊆ T := insert_subset hjT hST
    by_cases h : S' = T
    · refine ⟨j,hj,?_⟩
      have hh : T.erase j = S := by rw [← h]; exact erase_insert hjS
      rw [hh,← h]
      exact hlocal j hj
    · have hlt : (T\S').card < d := by
        rw [← hN]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk => ?_,?_⟩
        · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun he => (mem_sdiff.mp hk).2 (hSS' he)⟩
        · intro he
          have hh : j ∈ T\S' := he.symm ▸ hj
          exact (mem_sdiff.mp hh).2 (mem_insert_self _ _)
      have hne' : (T\S').Nonempty := by
        have hh : S'.card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'T,h⟩)
        obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hh
        exact ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
      have hlocal' (k : Fin n) (hk : k ∈ T\S') :
          Val f a (insert i S') ≤ Val f a (insert k S') := by
        obtain ⟨hkT,hkS'⟩ := mem_sdiff.mp hk
        have hkS : k ∉ S := fun e => hkS' (hSS' e)
        have hkj : k ≠ j := fun e => hkS' (e.symm ▸ mem_insert_self j S)
        have hij : i ≠ j := fun e => hit (e.symm ▸ hjT)
        have hki : k ≠ i := fun e => hit (e ▸ hkT)
        have hiS : i ∉ S := fun e => hit (hST e)
        have hmin' := hmin k (mem_sdiff.mpr ⟨hkT,hkS⟩)
        have hQ : Q f S i j ≤ Q f S k j := by
          by_contra! hq
          have hq' : Q f S k j < min (Q f S k i) (Q f S i j) :=
            lt_min ((hq.trans_le hmin').trans_eq (q_symm f S i k)) hq
          have noD (v : Fin n) (hv : v ∈ U) (hn : v ∉ S) : v ∉ D :=
            fun he => disjoint_left.mp hD (mem_sdiff.mpr ⟨hv,fun hh => hn (hPS hh)⟩) he
          exact (hM S k i j hkS hiS hjS hki hij hkj hq').elim
            (noD k (hT hkT) hkS) (fun e => e.elim (noD i hi hiS) (noD j (hT hjT) hjS))
        have di := marginal f a S i j hiS hjS hij
        have dk := marginal f a S k j hkS hjS hkj
        have hl := hlocal k (mem_sdiff.mpr ⟨hkT,hkS⟩)
        change Val f a (insert i (insert j S)) ≤ Val f a (insert k (insert j S))
        linarith
      obtain ⟨k,hk,hkopt⟩ := ih _ hlt S' rfl (hPS.trans hSS') hS'T hne' hlocal'
      exact ⟨k,mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun he => (mem_sdiff.mp hk).2 (hSS' he)⟩,hkopt⟩

private theorem enough {n : ℕ} {f : Finset (Fin n) → ℤ} {D : Finset (Fin n)}
    (hM : marked f D) : optimal f D := by
  intro a P U r path hU hD hzero hp l hl T hPT hTU hc
  have inv (j : ℕ) (hj : j ≤ r) :
      P ⊆ path j ∧ path j ⊆ U ∧ (path j).card = P.card+j := by
    induction j with
    | zero => simp [hzero,hU]
    | succ j ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
      obtain ⟨i,hi,hne,he,_⟩ := hp j (by omega)
      rw [he]
      exact ⟨h₁.trans (subset_insert _ _),insert_subset hi h₂,by rw [card_insert_of_notMem hne,h₃]; omega⟩
  have completions (j : ℕ) (hj : j ≤ l) :
      ∃ S : Finset (Fin n), path j ⊆ S ∧ S ⊆ U ∧ S.card = T.card ∧ Val f a S ≤ Val f a T := by
    induction j with
    | zero => exact ⟨T,hzero ▸ hPT,hTU,rfl,le_rfl⟩
    | succ j ih =>
      obtain ⟨S,hJS,hSU,hSC,hcost⟩ := ih (by omega)
      obtain ⟨i,hi,hni,he,hmin⟩ := hp j (by omega)
      by_cases hiS : i ∈ S
      · exact ⟨S,he ▸ insert_subset hiS hJS,hSU,hSC,hcost⟩
      have hsize : (path j).card < S.card := by
        rw [(inv j (by omega)).2.2, hSC, hc]
        omega
      obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card hsize
      obtain ⟨v,hv,hex⟩ := exchange f a hM hD hi hSU hiS (path j) (inv j (by omega)).1
        hJS ⟨u,mem_sdiff.mpr ⟨hu,hnu⟩⟩
        (fun k hk => hmin k (hSU (mem_sdiff.mp hk).1) (mem_sdiff.mp hk).2)
      obtain ⟨hvS,hvJ⟩ := mem_sdiff.mp hv
      refine ⟨insert i (S.erase v),?_,?_,?_,hex.trans hcost⟩
      · rw [he]
        apply insert_subset_insert
        intro z hz
        exact mem_erase.mpr ⟨fun e : z = v => hvJ (e ▸ hz),hJS hz⟩
      · exact insert_subset hi ((erase_subset _ _).trans hSU)
      · rw [card_insert_of_notMem (fun h => hiS (mem_of_mem_erase h)),
          card_erase_of_mem hvS,hSC]
        have hpos := card_pos.mpr ⟨_,hvS⟩
        omega
  obtain ⟨S,h₁,_,h₃,h₄⟩ := completions l le_rfl
  have h := eq_of_subset_of_card_le h₁ (by rw [h₃,hc,(inv l hl).2.2])
  rw [h]
  exact h₄

private theorem necessary {n : ℕ} {f : Finset (Fin n) → ℤ} {D : Finset (Fin n)}
    (good : optimal f D) : marked f D := by
  classical
  intro S i j k hi hj hk hij hjk hik hlt
  by_contra hn
  have hiD : i ∉ D := fun h => hn (Or.inl h)
  have hjD : j ∉ D := fun h => hn (Or.inr (Or.inl h))
  have hkD : k ∉ D := fun h => hn (Or.inr (Or.inr h))
  let U := insert i (insert j (insert k S))
  let a (u : Fin n) := f S - f (insert u S)
  have single (x : Fin n) (hx : x ∉ S) : Val f a (insert x S) = Val f a S := by
    simp only [Val, sum_insert hx, a]
    ring
  have two (x y : Fin n) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
      Val f a (insert x (insert y S)) = Val f a S + Q f S x y := by
    have h := marginal f a S x y hx hy hxy
    rw [single x hx,single y hy] at h
    linarith
  let v := if Q f S i j ≤ Q f S k j then i else k
  have hv : v = i ∨ v = k := by unfold v; split_ifs <;> simp
  have hvS : v ∉ S := by rcases hv with h | h <;> simp_all
  have hvj : v ≠ j := by rcases hv with h | h <;> simp_all [hjk.symm]
  let path (t : ℕ) := if t=0 then S else if t=1 then insert j S else insert v (insert j S)
  have path0 : path 0 = S := by simp [path]
  have path1 : path 1 = insert j S := by simp [path]
  have path2 : path 2 = insert v (insert j S) := by simp [path]
  have opt (x : Fin n) (hx : x ∈ U) (hxS : x ∉ S) : x = i ∨ x = j ∨ x = k := by
    simpa [U,hxS] using hx
  have hdisj : Disjoint (U\S) D := by
    apply disjoint_left.mpr
    intro x hx
    rcases opt x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 with rfl | rfl | rfl
    · exact hiD
    · exact hjD
    · exact hkD
  have greedy : ∀ t < 2, ∃ u ∈ U, u ∉ path t ∧ path (t+1) = insert u (path t) ∧
      ∀ x ∈ U, x ∉ path t → Val f a (insert u (path t)) ≤ Val f a (insert x (path t)) := by
    intro t ht
    interval_cases t
    · rw [path0,path1]
      exact ⟨j,by simp [U],hj,rfl,fun x _ hx => by rw [single j hj,single x hx]⟩
    · rw [path1,path2]
      refine ⟨v,?_,by simp [hvj,hvS],rfl,?_⟩
      · rcases hv with h | h <;> simp [U,h]
      · intro x hx hnx
        have hxs : x ∉ S := fun e => hnx (mem_insert_of_mem e)
        have hxj : x ≠ j := fun e => hnx (e.symm ▸ mem_insert_self _ _)
        rw [two v j hvS hj hvj, two x j hxs hj hxj]
        apply add_le_add_right
        rcases opt x hx hxs with rfl | rfl | rfl
        · unfold v
          split_ifs <;> omega
        · exact (hxj rfl).elim
        · unfold v
          split_ifs <;> omega
  let T := insert i (insert k S)
  have hT : T.card = S.card+2 := by
    rw [card_insert_of_notMem (by simp [hik,hi]),card_insert_of_notMem hk]
  have hSU : S ⊆ U := fun _ hx => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx))
  have hST : S ⊆ T := fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)
  have hTU : T ⊆ U := insert_subset (by simp [U]) (insert_subset (by simp [U]) hSU)
  have hh := good a S U 2 path hSU hdisj path0 greedy 2 le_rfl T hST hTU hT
  rw [path2,two v j hvS hj hvj,two i k hi hk hik] at hh
  have h₁ := hlt.trans_le (min_le_left _ _)
  have h₂ := hlt.trans_le (min_le_right _ _)
  rcases hv with h | h
  · rw [h] at hh
    linarith
  · rw [h,q_symm f S k j] at hh
    linarith

private def cubic {n : ℕ} (h : Finset (Fin n) → ℤ) (S : Finset (Fin n)) :=
  ∑ T ∈ S.powerset, if T.card ≤ 3 then h T else 0

private def interaction {n : ℕ} (h : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (i j : Fin n) :=
  h {i,j} + ∑ x ∈ S, h (insert x {i,j})

private theorem second {n : ℕ} (h : Finset (Fin n) → ℤ) (S : Finset (Fin n)) (i j : Fin n)
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    Q (cubic h) S i j = interaction h S i j := by
  let g (T : Finset (Fin n)) := if T.card ≤ 3 then h T else 0
  have e : Q (cubic h) S i j = ∑ T ∈ S.powerset, g (insert i (insert j T)) := by
    unfold Q cubic
    rw [sum_powerset_insert (show i ∉ insert j S by simp [hij,hi]),
      sum_powerset_insert hi, sum_powerset_insert hj, sum_powerset_insert hj]
    dsimp only [g]
    ring
  rw [e]
  clear e
  induction S using Finset.induction_on with
  | empty => simp [g,interaction,hij]
  | @insert x S hx ih =>
    have his : i ∉ S := fun ht => hi (mem_insert_of_mem ht)
    have hjs : j ∉ S := fun ht => hj (mem_insert_of_mem ht)
    have hix : i ≠ x := fun e => hi (e ▸ mem_insert_self _ _)
    have hjx : j ≠ x := fun e => hj (e ▸ mem_insert_self _ _)
    rw [sum_powerset_insert hx, ih his hjs]
    have single : (∑ T ∈ S.powerset, g (insert i (insert j (insert x T)))) =
        g (insert i (insert j (insert x ∅))) := by
      apply sum_eq_single ∅
      · intro T hT hn
        have sub := mem_powerset.mp hT
        have it : i ∉ T := fun m => his (sub m)
        have jt : j ∉ T := fun m => hjs (sub m)
        have xt : x ∉ T := fun m => hx (sub m)
        have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
        simp [g,card_insert_of_notMem, hij,hix,hjx,it,jt,xt,show ¬ T.card + 1 + 1 + 1 ≤ 3 by omega]
      · simp
    rw [single]
    simp [interaction,g,hij,hix,hjx,sum_insert,hx,insert_comm,add_left_comm,add_comm]
    congr 1
    ext z
    simp [or_comm]

private def edges {n : ℕ} (p : Fin 3 → Fin n) (r : Fin 3) : Finset (Fin n) :=
  if r = 0 then {p 0,p 1} else if r = 1 then {p 0,p 2} else {p 1,p 2}

private def coeff {n : ℕ} (h : Finset (Fin n) → ℤ) (p : Fin 3 → Fin n) (r : Fin 3) (j : Fin n) :=
  if j ∈ univ.image p then 0 else h (insert j (edges p r))

private theorem score_eq {n : ℕ} (h : Finset (Fin n) → ℤ) (p : Fin 3 → Fin n)
    (S : Finset (Fin n)) (r : Fin 3) :
    scores (fun r => h (edges p r)) (coeff h p) S r =
      h (edges p r) + ∑ j ∈ S \ univ.image p, h (insert j (edges p r)) := by
  simp only [scores,coeff,sdiff_eq_filter,sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ univ.image p <;> simp [hj]

private def triple {n : ℕ} (i j k : Fin n) : Fin 3 → Fin n := ![i,j,k]

private theorem triple_inj {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : Function.Injective (triple i j k) := by
  intro a b e
  fin_cases a <;> fin_cases b <;> simp_all [triple,Ne.symm hij,Ne.symm hjk,Ne.symm hik]

private theorem scores_q {n : ℕ} (h : Finset (Fin n) → ℤ) (p : Fin 3 → Fin n)
    (hp : Function.Injective p) (S : Finset (Fin n)) :
    let R := S \ univ.image p
    let z := scores (fun r => h (edges p r)) (coeff h p) S
    z 0 = Q (cubic h) R (p 0) (p 1) ∧ z 1 = Q (cubic h) R (p 0) (p 2) ∧
      z 2 = Q (cubic h) R (p 1) (p 2) := by
  dsimp only
  have fresh (r : Fin 3) : p r ∉ S \ univ.image p :=
    fun e => (mem_sdiff.mp e).2 (mem_image_of_mem _ (mem_univ r))
  rw [second _ _ _ _ (fresh 0) (fresh 1) (hp.ne (by decide)),
      second _ _ _ _ (fresh 0) (fresh 2) (hp.ne (by decide)),
      second _ _ _ _ (fresh 1) (fresh 2) (hp.ne (by decide))]
  rw [score_eq,score_eq,score_eq]
  simp [interaction,edges]

private theorem local_criterion {n : ℕ} (h : Finset (Fin n) → ℤ) :
    (∀ p : Fin 3 → Fin n, Function.Injective p → ∀ S,
      tied (scores (fun r => h (edges p r)) (coeff h p) S)) ↔ marked (cubic h) ∅ := by
  constructor
  · intro H S i j k hi hj hk hij hjk hik hlt
    let p := triple i j k
    have hp : Function.Injective p := triple_inj hij hjk hik
    have clean : S \ univ.image p = S := by
      apply Finset.sdiff_eq_self_iff_disjoint.mpr
      rw [disjoint_left]
      intro x hx hmem
      obtain ⟨r,_,rfl⟩ := mem_image.mp hmem
      rcases cases_three r with rfl | rfl | rfl
      · exact hi hx
      · exact hj hx
      · exact hk hx
    obtain ⟨e0,e1,e2⟩ := scores_q h p hp S
    have hh := (H p hp S).2.1
    rw [e0,e1,e2,clean] at hh
    exact (not_lt_of_ge hh hlt).elim
  · intro M p hp S
    let R := S \ univ.image p
    have fresh (r : Fin 3) : p r ∉ R :=
      fun e => (mem_sdiff.mp e).2 (mem_image_of_mem _ (mem_univ r))
    have bound (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
        min (Q (cubic h) R (p a) (p b)) (Q (cubic h) R (p b) (p c)) ≤
          Q (cubic h) R (p a) (p c) := by
      by_contra! hn
      simpa using M R _ _ _ (fresh a) (fresh b) (fresh c) (hp.ne hab) (hp.ne hbc) (hp.ne hac) hn
    obtain ⟨e0,e1,e2⟩ := scores_q h p hp S
    unfold tied
    rw [e0,e1,e2]
    have h0 := bound 1 0 2 (by decide) (by decide) (by decide)
    have h1 := bound 0 1 2 (by decide) (by decide) (by decide)
    have h2 := bound 0 2 1 (by decide) (by decide) (by decide)
    rw [q_symm _ _ (p 1) (p 0)] at h0
    rw [q_symm _ _ (p 2) (p 1)] at h2
    exact ⟨h0,h1,h2⟩

end PEqualNP.Outside.L_lib_2529

theorem PEqualNP.Outside.L_lib_2529 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let tied := fun z : Fin 3 → Int =>
    min (z 0) (z 1) ≤ z 2 ∧ min (z 0) (z 2) ≤ z 1 ∧ min (z 1) (z 2) ≤ z 0
  let test := fun (u : Fin 3 → Int) (d : Fin 3 → Fin n → Int) =>
    (∃ a b : Fin 3, a ≠ b ∧ u a = u b ∧ d a = d b ∧
      ∀ k : Fin 3, 0 ≤ u k - u a + ∑ j : Fin n, min 0 (d k j - d a j)) ∨
    ((Finset.univ.filter (fun j : Fin n => ∃ a b : Fin 3, d a j ≠ d b j)).card ≤ 1 ∧
      tied u ∧ tied (fun r => u r + ∑ j : Fin n, d r j))
  ∀ h : Finset (Fin n) → Int,
    let value := fun (a : Fin n → Int) (S : Finset (Fin n)) =>
      (∑ T ∈ S.powerset, if T.card ≤ 3 then h T else 0) + ∑ i ∈ S, a i
    let pair := fun (p : Fin 3 → Fin n) (r : Fin 3) =>
      if r = 0 then ({p 0, p 1} : Finset (Fin n))
      else if r = 1 then {p 0, p 2} else {p 1, p 2}
    (∀ p : Fin 3 → Fin n, Function.Injective p →
      test (fun r => h (pair p r)) (fun r j =>
        if j ∈ Finset.univ.image p then 0 else h (insert j (pair p r)))) ↔
    ∀ (a : Fin n → Int) (P U : Finset (Fin n)) (m : Nat) (S : Nat → Finset (Fin n)),
      P ⊆ U → S 0 = P →
      (∀ k < m, ∃ i ∈ U, i ∉ S k ∧ S (k+1) = insert i (S k) ∧
        ∀ j ∈ U, j ∉ S k → value a (insert i (S k)) ≤ value a (insert j (S k))) →
      ∀ k ≤ m, ∀ T : Finset (Fin n), P ⊆ T → T ⊆ U → T.card = P.card + k →
        value a (S k) ≤ value a T) := by
  open PEqualNP.Outside.L_lib_2529 in
  intro n t test h value pair
  have heq : (fun i j : Fin n => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  dsimp only [pair,value,test,t]
  rw [heq]
  have canon {α : Type} (P : Prop) [d : Decidable P] (x y : α) :
      @ite α P (Classical.propDecidable P) x y = @ite α P d x y := by
    rw [Subsingleton.elim (Classical.propDecidable P) d]
  have ce {α : Type} (i j : Fin 3) (x y : α) := canon (i = j) x y
  have cc {α : Type} (v : Nat) (x y : α) := canon (v ≤ 3) x y
  simp only [ce,cc,ite_true]
  constructor
  · intro H
    have M := (local_criterion h).mp (fun p hp =>
      (main n (fun r => h (edges p r)) (coeff h p)).mpr (by
        convert H p hp using 1 <;> congr!
        ext x
        simp [bad,coeff,edges]))
    intro a P U m S hPU hS hsteps
    exact enough M a P U m S hPU (by simp) hS hsteps
  · intro G p hp
    have M : marked (cubic h) ∅ := necessary (fun a P U m S hPU _ => G a P U m S hPU)
    convert (main n (fun r => h (edges p r)) (coeff h p)).mp ((local_criterion h).mpr M p hp)
      using 1 <;> congr!
    ext x
    simp [bad,coeff,edges]
