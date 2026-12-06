import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25780_aux

private abbrev N : Nat := 131072

private abbrev T := Set (Fin N × Fin N)

private def freeSet : Set T :=
  {u | (∃ a : Set (Fin N), u = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin N), u = {p | p.2 ∈ a})}

private def op (b : Bool) (x y : T) : T :=
  if b then x ∩ y else x ∪ y

private def step (A : Set T) (g : T × T × Bool) : Set T :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = op g.2.2 g.1 g.2.1}

private def rowBit (k : Nat) : T :=
  {p | (p.1.val / 2 ^ k) % 2 = 1}

private def rowBit0 (k : Nat) : T :=
  {p | (p.1.val / 2 ^ k) % 2 = 0}

private def colBit (k : Nat) : T :=
  {p | (p.2.val / 2 ^ k) % 2 = 1}

private lemma rowBit_free (k : Nat) : rowBit k ∈ freeSet :=
  Or.inl ⟨{x | (x.val / 2 ^ k) % 2 = 1}, rfl⟩

private lemma rowBit0_free (k : Nat) : rowBit0 k ∈ freeSet :=
  Or.inl ⟨{x | (x.val / 2 ^ k) % 2 = 0}, rfl⟩

private lemma colBit_free (k : Nat) : colBit k ∈ freeSet :=
  Or.inr ⟨{y | (y.val / 2 ^ k) % 2 = 1}, rfl⟩

private def eGate (i j : Nat) : T :=
  rowBit (4 * i + j) ∩ colBit (4 * i + j)

private def aGate (i : Nat) : T :=
  ((eGate i 0 ∪ eGate i 1) ∪ eGate i 2) ∪ eGate i 3

private def g1Gate : T :=
  ((aGate 0 ∩ aGate 1) ∩ aGate 2) ∩ aGate 3

private def g2Gate : T :=
  ((aGate 0 ∪ aGate 1) ∪ aGate 2) ∪ aGate 3

private def h0Gate : T :=
  g2Gate ∩ rowBit0 16

private def target : T :=
  h0Gate ∪ g1Gate

private def blockGates (i : Nat) : List (T × T × Bool) :=
  [(rowBit (4 * i + 0), colBit (4 * i + 0), true),
   (rowBit (4 * i + 1), colBit (4 * i + 1), true),
   (rowBit (4 * i + 2), colBit (4 * i + 2), true),
   (rowBit (4 * i + 3), colBit (4 * i + 3), true),
   (eGate i 0, eGate i 1, false),
   (eGate i 0 ∪ eGate i 1, eGate i 2, false),
   ((eGate i 0 ∪ eGate i 1) ∪ eGate i 2, eGate i 3, false)]

private def allGates : List (T × T × Bool) :=
  blockGates 0 ++ blockGates 1 ++ blockGates 2 ++ blockGates 3 ++
  [(aGate 0, aGate 1, true),
   (aGate 0 ∩ aGate 1, aGate 2, true),
   ((aGate 0 ∩ aGate 1) ∩ aGate 2, aGate 3, true),
   (aGate 0, aGate 1, false),
   (aGate 0 ∪ aGate 1, aGate 2, false),
   ((aGate 0 ∪ aGate 1) ∪ aGate 2, aGate 3, false),
   (g2Gate, rowBit0 16, true),
   (h0Gate, g1Gate, false)]

private lemma foldl_step_mono : ∀ (l : List (T × T × Bool)) (S : Set T), S ⊆ l.foldl step S
  | [], _ => fun _ h => h
  | g :: l, S => fun _ hu => foldl_step_mono l (step S g) (Or.inl hu)

private lemma step_new {S : Set T} {x y : T} {b : Bool} (hx : x ∈ S) (hy : y ∈ S) :
    op b x y ∈ step S (x, y, b) :=
  Or.inr ⟨hx, hy, rfl⟩

private lemma blockGates_sound (i : Nat) (S : Set T) (hf : freeSet ⊆ S) :
    aGate i ∈ (blockGates i).foldl step S := by
  dsimp only [blockGates, List.foldl]
  have hr0 : rowBit (4 * i + 0) ∈ S := hf (rowBit_free (4 * i + 0))
  have hc0 : colBit (4 * i + 0) ∈ S := hf (colBit_free (4 * i + 0))
  have he0 : eGate i 0 ∈ step S (rowBit (4 * i + 0), colBit (4 * i + 0), true) := step_new hr0 hc0
  set S1 := step S (rowBit (4 * i + 0), colBit (4 * i + 0), true)
  have hS1 : S ⊆ S1 := fun _ h => Or.inl h
  have he1 : eGate i 1 ∈ step S1 (rowBit (4 * i + 1), colBit (4 * i + 1), true) :=
    step_new (hS1 (hf (rowBit_free (4 * i + 1)))) (hS1 (hf (colBit_free (4 * i + 1))))
  set S2 := step S1 (rowBit (4 * i + 1), colBit (4 * i + 1), true)
  have hS2 : S1 ⊆ S2 := fun _ h => Or.inl h
  have he2 : eGate i 2 ∈ step S2 (rowBit (4 * i + 2), colBit (4 * i + 2), true) :=
    step_new (hS2 (hS1 (hf (rowBit_free (4 * i + 2))))) (hS2 (hS1 (hf (colBit_free (4 * i + 2)))))
  set S3 := step S2 (rowBit (4 * i + 2), colBit (4 * i + 2), true)
  have hS3 : S2 ⊆ S3 := fun _ h => Or.inl h
  have he3 : eGate i 3 ∈ step S3 (rowBit (4 * i + 3), colBit (4 * i + 3), true) :=
    step_new (hS3 (hS2 (hS1 (hf (rowBit_free (4 * i + 3)))))) (hS3 (hS2 (hS1 (hf (colBit_free (4 * i + 3))))))
  set S4 := step S3 (rowBit (4 * i + 3), colBit (4 * i + 3), true)
  have hS4 : S3 ⊆ S4 := fun _ h => Or.inl h
  have hu1 : eGate i 0 ∪ eGate i 1 ∈ step S4 (eGate i 0, eGate i 1, false) :=
    step_new (hS4 (hS3 (hS2 he0))) (hS4 (hS3 he1))
  set S5 := step S4 (eGate i 0, eGate i 1, false)
  have hS5 : S4 ⊆ S5 := fun _ h => Or.inl h
  have hu2 : (eGate i 0 ∪ eGate i 1) ∪ eGate i 2 ∈ step S5 (eGate i 0 ∪ eGate i 1, eGate i 2, false) :=
    step_new hu1 (hS5 (hS4 he2))
  set S6 := step S5 (eGate i 0 ∪ eGate i 1, eGate i 2, false)
  have hS6 : S5 ⊆ S6 := fun _ h => Or.inl h
  exact step_new hu2 (hS6 (hS5 he3))

private lemma target_in_dag : target ∈ allGates.foldl step freeSet := by
  unfold allGates
  rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
  set B0 := (blockGates 0).foldl step freeSet
  have h0f : freeSet ⊆ B0 := foldl_step_mono (blockGates 0) freeSet
  have ha0 : aGate 0 ∈ B0 := blockGates_sound 0 freeSet (fun _ h => h)
  set B1 := (blockGates 1).foldl step B0
  have h10 : B0 ⊆ B1 := foldl_step_mono (blockGates 1) B0
  have ha1 : aGate 1 ∈ B1 := blockGates_sound 1 B0 h0f
  set B2 := (blockGates 2).foldl step B1
  have h21 : B1 ⊆ B2 := foldl_step_mono (blockGates 2) B1
  have ha2 : aGate 2 ∈ B2 := blockGates_sound 2 B1 (fun _ h => h10 (h0f h))
  set B3 := (blockGates 3).foldl step B2
  have h32 : B2 ⊆ B3 := foldl_step_mono (blockGates 3) B2
  have ha3 : aGate 3 ∈ B3 := blockGates_sound 3 B2 (fun _ h => h21 (h10 (h0f h)))
  have h3f : freeSet ⊆ B3 := fun _ h => h32 (h21 (h10 (h0f h)))
  have hb0 : aGate 0 ∈ B3 := h32 (h21 (h10 ha0))
  have hb1 : aGate 1 ∈ B3 := h32 (h21 ha1)
  have hb2 : aGate 2 ∈ B3 := h32 ha2
  have hb3 : aGate 3 ∈ B3 := ha3
  dsimp only [List.foldl]
  have hi1 : aGate 0 ∩ aGate 1 ∈ step B3 (aGate 0, aGate 1, true) := step_new hb0 hb1
  set C1 := step B3 (aGate 0, aGate 1, true)
  have hC1 : B3 ⊆ C1 := fun _ h => Or.inl h
  have hi2 : (aGate 0 ∩ aGate 1) ∩ aGate 2 ∈ step C1 (aGate 0 ∩ aGate 1, aGate 2, true) :=
    step_new hi1 (hC1 hb2)
  set C2 := step C1 (aGate 0 ∩ aGate 1, aGate 2, true)
  have hC2 : C1 ⊆ C2 := fun _ h => Or.inl h
  have hg1 : g1Gate ∈ step C2 ((aGate 0 ∩ aGate 1) ∩ aGate 2, aGate 3, true) :=
    step_new hi2 (hC2 (hC1 hb3))
  set C3 := step C2 ((aGate 0 ∩ aGate 1) ∩ aGate 2, aGate 3, true)
  have hC3 : C2 ⊆ C3 := fun _ h => Or.inl h
  have hu1 : aGate 0 ∪ aGate 1 ∈ step C3 (aGate 0, aGate 1, false) :=
    step_new (hC3 (hC2 (hC1 hb0))) (hC3 (hC2 (hC1 hb1)))
  set C4 := step C3 (aGate 0, aGate 1, false)
  have hC4 : C3 ⊆ C4 := fun _ h => Or.inl h
  have hu2 : (aGate 0 ∪ aGate 1) ∪ aGate 2 ∈ step C4 (aGate 0 ∪ aGate 1, aGate 2, false) :=
    step_new hu1 (hC4 (hC3 (hC2 (hC1 hb2))))
  set C5 := step C4 (aGate 0 ∪ aGate 1, aGate 2, false)
  have hC5 : C4 ⊆ C5 := fun _ h => Or.inl h
  have hg2 : g2Gate ∈ step C5 ((aGate 0 ∪ aGate 1) ∪ aGate 2, aGate 3, false) :=
    step_new hu2 (hC5 (hC4 (hC3 (hC2 (hC1 hb3)))))
  set C6 := step C5 ((aGate 0 ∪ aGate 1) ∪ aGate 2, aGate 3, false)
  have hC6 : C5 ⊆ C6 := fun _ h => Or.inl h
  have hh0 : h0Gate ∈ step C6 (g2Gate, rowBit0 16, true) :=
    step_new hg2 (hC6 (hC5 (hC4 (hC3 (hC2 (hC1 (h3f (rowBit0_free 16))))))))
  set C7 := step C6 (g2Gate, rowBit0 16, true)
  have hC7 : C6 ⊆ C7 := fun _ h => Or.inl h
  exact step_new hh0 (hC7 (hC6 (hC5 (hC4 hg1))))

private def IsRect (R : T) : Prop :=
  ∃ (a b : Set (Fin N)), R = {p | p.1 ∈ a ∧ p.2 ∈ b}

private def HasCover (u : T) (m : Nat) : Prop :=
  ∃ rs : Fin m → T, (∀ i, IsRect (rs i)) ∧ (∀ i, rs i ⊆ u) ∧ (∀ p ∈ u, ∃ i, p ∈ rs i)

private lemma free_hasCover {u : T} (hu : u ∈ freeSet) :
    HasCover u 1 ∧ HasCover uᶜ 1 := by
  rcases hu with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · constructor
    · refine ⟨fun _ => {p | p.1 ∈ a}, ?_, ?_, ?_⟩
      · intro _; exact ⟨a, Set.univ, by ext p; simp⟩
      · intro _ p hp; exact hp
      · intro p hp; exact ⟨⟨0, by omega⟩, hp⟩
    · refine ⟨fun _ => {p | p.1 ∈ a}ᶜ, ?_, ?_, ?_⟩
      · intro _; exact ⟨aᶜ, Set.univ, by ext p; simp⟩
      · intro _ p hp; exact hp
      · intro p hp; exact ⟨⟨0, by omega⟩, hp⟩
  · constructor
    · refine ⟨fun _ => {p | p.2 ∈ b}, ?_, ?_, ?_⟩
      · intro _; exact ⟨Set.univ, b, by ext p; simp⟩
      · intro _ p hp; exact hp
      · intro p hp; exact ⟨⟨0, by omega⟩, hp⟩
    · refine ⟨fun _ => {p | p.2 ∈ b}ᶜ, ?_, ?_, ?_⟩
      · intro _; exact ⟨Set.univ, bᶜ, by ext p; simp⟩
      · intro _ p hp; exact hp
      · intro p hp; exact ⟨⟨0, by omega⟩, hp⟩

private lemma cover_union {x y : T} {m₁ m₂ : Nat}
    (hx : HasCover x m₁) (hy : HasCover y m₂) :
    HasCover (x ∪ y) (m₁ + m₂) := by
  obtain ⟨rx, hrx, hsx, hcx⟩ := hx
  obtain ⟨ry, hry, hsy, hcy⟩ := hy
  refine ⟨fun k => if h : k.val < m₁ then rx ⟨k.val, h⟩ else ry ⟨k.val - m₁, by omega⟩, ?_, ?_, ?_⟩
  · intro k
    by_cases h : k.val < m₁
    · simp [h]; exact hrx _
    · simp [h]; exact hry _
  · intro k p hp
    by_cases h : k.val < m₁
    · simp [h] at hp; exact Or.inl (hsx _ hp)
    · simp [h] at hp; exact Or.inr (hsy _ hp)
  · intro p hp
    rcases hp with hpx | hpy
    · obtain ⟨i, hi⟩ := hcx p hpx
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      simp [i.isLt]
      exact hi
    · obtain ⟨j, hj⟩ := hcy p hpy
      refine ⟨⟨m₁ + j.val, by omega⟩, ?_⟩
      have hnot : ¬ (m₁ + j.val < m₁) := by omega
      simp [hnot]
      exact hj

private lemma cover_inter {x y : T} {m₁ m₂ : Nat}
    (hx : HasCover x m₁) (hy : HasCover y m₂) :
    HasCover (x ∩ y) (m₁ * m₂) := by
  obtain ⟨rx, hrx, hsx, hcx⟩ := hx
  obtain ⟨ry, hry, hsy, hcy⟩ := hy
  by_cases hm2 : m₂ = 0
  · subst hm2
    refine ⟨fun k => False.elim (by have hk := k.isLt; simp at hk), ?_, ?_, ?_⟩
    · intro k; exact False.elim (by have hk := k.isLt; simp at hk)
    · intro k; exact False.elim (by have hk := k.isLt; simp at hk)
    · intro p hp
      obtain ⟨j, _⟩ := hcy p hp.2
      exact Fin.elim0 j
  · have hm2_pos : 0 < m₂ := by omega
    refine ⟨fun k => rx ⟨k.val / m₂, (Nat.div_lt_iff_lt_mul hm2_pos).mpr k.isLt⟩ ∩
                      ry ⟨k.val % m₂, Nat.mod_lt k.val hm2_pos⟩, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨a₁, b₁, h1⟩ := hrx ⟨k.val / m₂, (Nat.div_lt_iff_lt_mul hm2_pos).mpr k.isLt⟩
      obtain ⟨a₂, b₂, h2⟩ := hry ⟨k.val % m₂, Nat.mod_lt k.val hm2_pos⟩
      refine ⟨a₁ ∩ a₂, b₁ ∩ b₂, ?_⟩
      dsimp only
      rw [h1, h2]
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ => ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩,
             fun ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩ => ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩⟩
    · intro k p hp
      exact ⟨hsx _ hp.1, hsy _ hp.2⟩
    · intro p hp
      obtain ⟨i, hi⟩ := hcx p hp.1
      obtain ⟨j, hj⟩ := hcy p hp.2
      have hlt : i.val * m₂ + j.val < m₁ * m₂ := by
        calc i.val * m₂ + j.val < i.val * m₂ + m₂ := by omega
          _ = (i.val + 1) * m₂ := by rw [Nat.succ_mul]
          _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ i.isLt
      refine ⟨⟨i.val * m₂ + j.val, hlt⟩, ?_, ?_⟩
      · have hdiv : (⟨(i.val * m₂ + j.val) / m₂, (Nat.div_lt_iff_lt_mul hm2_pos).mpr hlt⟩ : Fin m₁) = i := by
          apply Fin.ext
          dsimp
          rw [Nat.mul_comm i.val m₂, Nat.mul_add_div hm2_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        rw [hdiv]
        exact hi
      · have hmod : (⟨(i.val * m₂ + j.val) % m₂, Nat.mod_lt _ hm2_pos⟩ : Fin m₂) = j := by
          apply Fin.ext
          dsimp
          rw [Nat.mul_comm i.val m₂, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        rw [hmod]
        exact hj

private lemma fooling_lb {u : T} {m K : Nat}
    (hcov : HasCover u m)
    (pts : Fin K → Fin N × Fin N)
    (hmem : ∀ i, pts i ∈ u)
    (hfool : ∀ i j : Fin K, i ≠ j →
      ((pts i).1, (pts j).2) ∉ u ∨ ((pts j).1, (pts i).2) ∉ u) :
    K ≤ m := by
  classical
  obtain ⟨rs, hrect, hsub, hcover⟩ := hcov
  let f : Fin K → Fin m := fun i => Classical.choose (hcover (pts i) (hmem i))
  have hf : ∀ i, pts i ∈ rs (f i) := fun i => Classical.choose_spec (hcover (pts i) (hmem i))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨a, b, hR⟩ := hrect (f i)
    have hpi : pts i ∈ {p | p.1 ∈ a ∧ p.2 ∈ b} := by
      have h := hf i; rw [hR] at h; exact h
    have hpj : pts j ∈ {p | p.1 ∈ a ∧ p.2 ∈ b} := by
      have h := hf j; rw [← hij, hR] at h; exact h
    have hc1 : ((pts i).1, (pts j).2) ∈ u := by
      apply hsub (f i)
      rw [hR]
      exact ⟨hpi.1, hpj.2⟩
    have hc2 : ((pts j).1, (pts i).2) ∈ u := by
      apply hsub (f i)
      rw [hR]
      exact ⟨hpj.1, hpi.2⟩
    rcases hfool i j hne with h1 | h2
    · exact h1 hc1
    · exact h2 hc2
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

private lemma exists_diff_bit : ∀ m a b : Nat, a < 2 ^ m → b < 2 ^ m → a ≠ b →
    ∃ k < m, (a / 2 ^ k) % 2 ≠ (b / 2 ^ k) % 2
  | 0, a, b, ha, hb, hne => by simp at ha hb; omega
  | m + 1, a, b, ha, hb, hne => by
    by_cases h0 : a % 2 = b % 2
    · have hne' : a / 2 ≠ b / 2 := by omega
      have ha' : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
      obtain ⟨k, hk, hdiff⟩ := exists_diff_bit m (a / 2) (b / 2) ha' hb' hne'
      refine ⟨k + 1, by omega, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact hdiff
    · exact ⟨0, by omega, by simpa using h0⟩

private lemma compl_bit16 (x k : Nat) (hx : x < 65536) (hk : k < 16) :
    ((65535 - x) / 2 ^ k) % 2 = 1 - (x / 2 ^ k) % 2 := by
  have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma shift16_bit (m k : Nat) (hk : k < 16) :
    ((65536 + m) / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by
  have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private def b4 (j : Nat) : Nat :=
  2 ^ (j % 4)

private lemma b4_le (j : Nat) : b4 j ≤ 8 := by
  unfold b4
  have h : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [h]

private def mask4 (idx : Nat) : Nat :=
  b4 idx + 16 * b4 (idx / 4) + 256 * b4 (idx / 16) + 4096 * b4 (idx / 64)

private lemma mask4_lt (idx : Nat) : mask4 idx < 65536 := by
  unfold mask4
  have h0 := b4_le idx
  have h1 := b4_le (idx / 4)
  have h2 := b4_le (idx / 16)
  have h3 := b4_le (idx / 64)
  omega

private lemma pow2_bit4 (a j : Nat) (ha : a < 4) (hj : j < 4) :
    (2 ^ a / 2 ^ j) % 2 = if j = a then 1 else 0 := by
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;> decide

private lemma nibble_bit (d0 d1 d2 d3 i j : Nat)
    (h0 : d0 < 16) (h1 : d1 < 16) (h2 : d2 < 16) (_h3 : d3 < 16)
    (hi : i < 4) (hj : j < 4) :
    ((d0 + 16 * d1 + 256 * d2 + 4096 * d3) / 2 ^ (4 * i + j)) % 2 =
      ((if i = 0 then d0 else if i = 1 then d1 else if i = 2 then d2 else d3) / 2 ^ j) % 2 := by
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;> simp <;> omega

private lemma mask4_bit (idx i j : Nat) (hi : i < 4) (hj : j < 4) :
    (mask4 idx / 2 ^ (4 * i + j)) % 2 = if j = (idx / 4 ^ i) % 4 then 1 else 0 := by
  unfold mask4
  have h0 : b4 idx < 16 := by have := b4_le idx; omega
  have h1 : b4 (idx / 4) < 16 := by have := b4_le (idx / 4); omega
  have h2 : b4 (idx / 16) < 16 := by have := b4_le (idx / 16); omega
  have h3 : b4 (idx / 64) < 16 := by have := b4_le (idx / 64); omega
  rw [nibble_bit _ _ _ _ i j h0 h1 h2 h3 hi hj]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · simp [b4]
    exact pow2_bit4 (idx % 4) j (by omega) hj
  · simp [b4]
    exact pow2_bit4 ((idx / 4) % 4) j (by omega) hj
  · simp [b4]
    exact pow2_bit4 ((idx / 16) % 4) j (by omega) hj
  · simp [b4]
    exact pow2_bit4 ((idx / 64) % 4) j (by omega) hj

private lemma mem_aGate_iff (i : Nat) (p : Fin N × Fin N) :
    p ∈ aGate i ↔ ∃ j < 4, (p.1.val / 2 ^ (4 * i + j)) % 2 = 1 ∧ (p.2.val / 2 ^ (4 * i + j)) % 2 = 1 := by
  unfold aGate eGate rowBit colBit
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  · rintro ⟨j, hj, h1, h2⟩
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩

private lemma target_cover1_lb {m : Nat} (hcov : HasCover target m) : 256 ≤ m := by
  let pts : Fin 256 → Fin N × Fin N := fun idx =>
    (⟨65536 + mask4 idx.val, by have := mask4_lt idx.val; change _ < 131072; omega⟩,
     ⟨mask4 idx.val, by have := mask4_lt idx.val; change _ < 131072; omega⟩)
  apply fooling_lb hcov pts
  · intro idx
    apply Or.inr
    have hA : ∀ i < 4, pts idx ∈ aGate i := by
      intro i hi
      rw [mem_aGate_iff]
      refine ⟨(idx.val / 4 ^ i) % 4, by omega, ?_, ?_⟩
      · dsimp [pts]
        rw [shift16_bit _ _ (by omega), mask4_bit idx.val i _ hi (by omega)]
        simp
      · dsimp [pts]
        rw [mask4_bit idx.val i _ hi (by omega)]
        simp
    exact ⟨⟨⟨hA 0 (by omega), hA 1 (by omega)⟩, hA 2 (by omega)⟩, hA 3 (by omega)⟩
  · intro idx1 idx2 hne
    left
    have hval : idx1.val ≠ idx2.val := fun h => hne (Fin.ext h)
    have hdiff : ∃ i < 4, (idx1.val / 4 ^ i) % 4 ≠ (idx2.val / 4 ^ i) % 4 := by
      by_contra hall
      have h0 : idx1.val % 4 = idx2.val % 4 := by
        by_contra h; exact hall ⟨0, by omega, by simpa using h⟩
      have h1 : (idx1.val / 4) % 4 = (idx2.val / 4) % 4 := by
        by_contra h; exact hall ⟨1, by omega, by simpa using h⟩
      have h2 : (idx1.val / 16) % 4 = (idx2.val / 16) % 4 := by
        by_contra h; exact hall ⟨2, by omega, by simpa using h⟩
      have h3 : (idx1.val / 64) % 4 = (idx2.val / 64) % 4 := by
        by_contra h; exact hall ⟨3, by omega, by simpa using h⟩
      have hlt1 := idx1.isLt
      have hlt2 := idx2.isLt
      omega
    obtain ⟨i, hi, hdi⟩ := hdiff
    intro hmem
    rcases hmem with hh0 | hg1
    · have hb : ((65536 + mask4 idx1.val) / 2 ^ 16) % 2 = 0 := hh0.2
      have hlt := mask4_lt idx1.val
      omega
    · have hAi : ((pts idx1).1, (pts idx2).2) ∈ aGate i := by
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact hg1.1.1.1
        · exact hg1.1.1.2
        · exact hg1.1.2
        · exact hg1.2
      rw [mem_aGate_iff] at hAi
      obtain ⟨j, hj, hb1, hb2⟩ := hAi
      dsimp [pts] at hb1 hb2
      rw [shift16_bit _ _ (by omega), mask4_bit idx1.val i j hi hj] at hb1
      rw [mask4_bit idx2.val i j hi hj] at hb2
      by_cases hj1 : j = (idx1.val / 4 ^ i) % 4
      · have hj2 : j ≠ (idx2.val / 4 ^ i) % 4 := by omega
        simp [hj2] at hb2
      · simp [hj1] at hb1

private lemma target_cover0_lb {m : Nat} (hcov : HasCover targetᶜ m) : 65536 ≤ m := by
  let pts : Fin 65536 → Fin N × Fin N := fun idx =>
    (⟨idx.val, by have := idx.isLt; change _ < 131072; omega⟩,
     ⟨65535 - idx.val, by have := idx.isLt; change _ < 131072; omega⟩)
  apply fooling_lb hcov pts
  · intro idx hmem
    have hnoA : ∀ i < 4, pts idx ∉ aGate i := by
      intro i hi hAi
      rw [mem_aGate_iff] at hAi
      obtain ⟨j, hj, hb1, hb2⟩ := hAi
      dsimp [pts] at hb1 hb2
      rw [compl_bit16 idx.val (4 * i + j) idx.isLt (by omega)] at hb2
      omega
    rcases hmem with hh0 | hg1
    · rcases hh0.1 with ((h | h) | h) | h
      · exact hnoA 0 (by omega) h
      · exact hnoA 1 (by omega) h
      · exact hnoA 2 (by omega) h
      · exact hnoA 3 (by omega) h
    · exact hnoA 0 (by omega) hg1.1.1.1
  · intro idx1 idx2 hne
    have hval : idx1.val ≠ idx2.val := fun h => hne (Fin.ext h)
    obtain ⟨k, hk, hdk⟩ := exists_diff_bit 16 idx1.val idx2.val idx1.isLt idx2.isLt hval
    have hmk : ∀ (a b : Fin 65536), (a.val / 2 ^ k) % 2 = 1 → (b.val / 2 ^ k) % 2 = 0 →
        ((pts a).1, (pts b).2) ∈ target := by
      intro a b ha1 hb0
      apply Or.inl
      constructor
      · have hAi : ((pts a).1, (pts b).2) ∈ aGate (k / 4) := by
          rw [mem_aGate_iff]
          refine ⟨k % 4, by omega, ?_, ?_⟩
          · dsimp [pts]
            have heq : 4 * (k / 4) + k % 4 = k := by omega
            rw [heq]; exact ha1
          · dsimp [pts]
            have heq : 4 * (k / 4) + k % 4 = k := by omega
            rw [heq, compl_bit16 b.val k b.isLt hk, hb0]
        have hi4 : k / 4 = 0 ∨ k / 4 = 1 ∨ k / 4 = 2 ∨ k / 4 = 3 := by omega
        rcases hi4 with h | h | h | h
        · rw [h] at hAi; exact Or.inl (Or.inl (Or.inl hAi))
        · rw [h] at hAi; exact Or.inl (Or.inl (Or.inr hAi))
        · rw [h] at hAi; exact Or.inl (Or.inr hAi)
        · rw [h] at hAi; exact Or.inr hAi
      · dsimp [pts, rowBit0]
        have hlt := a.isLt
        omega
    have hbits : ((idx1.val / 2 ^ k) % 2 = 1 ∧ (idx2.val / 2 ^ k) % 2 = 0) ∨
        ((idx2.val / 2 ^ k) % 2 = 1 ∧ (idx1.val / 2 ^ k) % 2 = 0) := by omega
    rcases hbits with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro hc; exact hc (hmk idx1 idx2 h1 h2)
    · right; intro hc; exact hc (hmk idx2 idx1 h1 h2)

private def U : Nat → List (Nat × Nat)
  | 0 => [(1, 1)]
  | 1 => [(2, 1), (1, 2)]
  | 2 => [(3, 1), (2, 2), (1, 3)]
  | 3 => [(4, 2), (2, 4)]
  | 4 => [(6, 2), (4, 3), (3, 4), (2, 6)]
  | 5 => [(9, 2), (8, 3), (5, 4), (4, 5), (3, 8), (2, 9)]
  | 6 => [(12, 3), (8, 4), (6, 5), (5, 6), (4, 8), (3, 12)]
  | 7 => [(18, 3), (16, 4), (10, 6), (6, 10), (4, 16), (3, 18)]
  | 8 => [(27, 4), (16, 6), (10, 9), (7, 10), (6, 16), (4, 27)]
  | 9 => [(36, 5), (20, 8), (13, 12), (9, 13), (8, 20), (5, 36)]
  | 10 => [(54, 5), (36, 8), (20, 13), (12, 20), (8, 36), (5, 54)]
  | 11 => [(81, 6), (48, 10), (28, 18), (16, 28), (10, 48), (6, 81)]
  | 12 => [(108, 6), (81, 11), (40, 21), (21, 40), (11, 81), (6, 108)]
  | 13 => [(162, 7), (108, 12), (60, 24), (32, 60), (12, 108), (7, 162)]
  | 14 => [(243, 7), (162, 13), (84, 30), (42, 84), (13, 162), (7, 243)]
  | 15 => [(256, 14), (120, 33), (64, 61), (43, 120), (14, 243), (8, 324)]
  | 16 => [(256, 15), (180, 36), (96, 85), (44, 180), (15, 324), (8, 486)]
  | 17 => [(256, 39), (128, 86), (86, 122), (45, 252), (16, 486), (9, 729)]
  | 18 => [(256, 42), (192, 86), (129, 183), (46, 360), (17, 729), (9, 972)]
  | 19 => [(256, 87), (181, 123), (132, 255), (47, 540), (18, 972), (10, 1458)]
  | 20 => [(256, 184), (135, 366), (48, 756), (19, 972), (18, 1458), (10, 2187)]
  | 21 => [(256, 258), (138, 549), (51, 1080), (20, 1459), (19, 2187), (11, 2916)]
  | 22 => [(256, 369), (141, 765), (54, 1081), (49, 1620), (20, 2916), (11, 4374)]
  | 23 => [(256, 552), (144, 1098), (54, 2268), (22, 2918), (20, 4374), (12, 6561)]
  | 24 => [(256, 774), (153, 1099), (142, 1647), (57, 3240), (22, 6561), (12, 8748)]
  | 25 => [(256, 1107), (147, 2295), (60, 3241), (55, 4860), (24, 8748), (13, 13122)]
  | 26 => [(256, 1656), (162, 3294), (60, 6804), (25, 8749), (23, 13122), (13, 19683)]
  | 27 => [(256, 2322), (171, 3297), (148, 4941), (66, 9720), (26, 19683), (14, 26244)]
  | 28 => [(256, 3321), (165, 6885), (72, 9721), (61, 14580), (27, 26244), (14, 39366)]
  | 29 => [(256, 4968), (180, 9882), (69, 13123), (67, 20412), (28, 39366), (15, 59049)]
  | 30 => [(256, 6966), (198, 9891), (166, 14823), (78, 29160), (29, 59049), (15, 65536)]
  | 31 => [(256, 9963), (183, 14581), (181, 20655), (81, 29163), (68, 43740), (30, 65536)]
  | 32 => [(256, 14904), (201, 20655), (181, 29646), (84, 39367), (79, 61236), (31, 65536)]
  | 33 => [(256, 20898), (234, 29161), (199, 29673), (182, 44469), (87, 59050), (80, 65536)]
  | 34 => [(256, 29889), (204, 43741), (184, 43743), (183, 44469), (182, 61965), (90, 65536)]
  | 35 => [(256, 44712), (237, 61237), (202, 61965), (183, 65536)]
  | 36 => [(256, 62694), (240, 65536)]
  | _ => []

private def checkPair (k : Nat) (p q : Nat × Nat) : Bool :=
  let u1 := min (p.1 + q.1) 256
  let u0 := min (p.2 * q.2) 65536
  let v1 := min (p.1 * q.1) 256
  let v0 := min (p.2 + q.2) 65536
  ((U k).any fun r => decide (u1 ≤ r.1 ∧ u0 ≤ r.2)) &&
  ((U k).any fun r => decide (v1 ≤ r.1 ∧ v0 ≤ r.2))

private def checkLevel (k : Nat) : Bool :=
  (List.range ((k + 1) / 2)).all fun i =>
    (U i).all fun p =>
      (U (k - 1 - i)).all fun q => checkPair k p q

private lemma step_ok_1 : checkLevel 1 = true := by decide

private lemma step_ok_2 : checkLevel 2 = true := by decide

private lemma step_ok_3 : checkLevel 3 = true := by decide

private lemma step_ok_4 : checkLevel 4 = true := by decide

private lemma step_ok_5 : checkLevel 5 = true := by decide

private lemma step_ok_6 : checkLevel 6 = true := by decide

private lemma step_ok_7 : checkLevel 7 = true := by decide

private lemma step_ok_8 : checkLevel 8 = true := by decide

private lemma step_ok_9 : checkLevel 9 = true := by decide

private lemma step_ok_10 : checkLevel 10 = true := by decide

private lemma step_ok_11 : checkLevel 11 = true := by decide

private lemma step_ok_12 : checkLevel 12 = true := by decide

private lemma step_ok_13 : checkLevel 13 = true := by decide

private lemma step_ok_14 : checkLevel 14 = true := by decide

private lemma step_ok_15 : checkLevel 15 = true := by decide

private lemma step_ok_16 : checkLevel 16 = true := by decide

private lemma step_ok_17 : checkLevel 17 = true := by decide

private lemma step_ok_18 : checkLevel 18 = true := by decide

private lemma step_ok_19 : checkLevel 19 = true := by decide

private lemma step_ok_20 : checkLevel 20 = true := by decide

private lemma step_ok_21 : checkLevel 21 = true := by decide

private lemma step_ok_22 : checkLevel 22 = true := by decide

private lemma step_ok_23 : checkLevel 23 = true := by decide

private lemma step_ok_24 : checkLevel 24 = true := by decide

private lemma step_ok_25 : checkLevel 25 = true := by decide

private lemma step_ok_26 : checkLevel 26 = true := by decide

private lemma step_ok_27 : checkLevel 27 = true := by decide

private lemma step_ok_28 : checkLevel 28 = true := by decide

private lemma step_ok_29 : checkLevel 29 = true := by decide

private lemma step_ok_30 : checkLevel 30 = true := by decide

private lemma step_ok_31 : checkLevel 31 = true := by decide

private lemma step_ok_32 : checkLevel 32 = true := by decide

private lemma step_ok_33 : checkLevel 33 = true := by decide

private lemma step_ok_34 : checkLevel 34 = true := by decide

private lemma step_ok_35 : checkLevel 35 = true := by decide

private lemma step_ok_36 : checkLevel 36 = true := by decide

private lemma checkLevel_all (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 36) : checkLevel k = true := by
  match k with
  | 1 => exact step_ok_1
  | 2 => exact step_ok_2
  | 3 => exact step_ok_3
  | 4 => exact step_ok_4
  | 5 => exact step_ok_5
  | 6 => exact step_ok_6
  | 7 => exact step_ok_7
  | 8 => exact step_ok_8
  | 9 => exact step_ok_9
  | 10 => exact step_ok_10
  | 11 => exact step_ok_11
  | 12 => exact step_ok_12
  | 13 => exact step_ok_13
  | 14 => exact step_ok_14
  | 15 => exact step_ok_15
  | 16 => exact step_ok_16
  | 17 => exact step_ok_17
  | 18 => exact step_ok_18
  | 19 => exact step_ok_19
  | 20 => exact step_ok_20
  | 21 => exact step_ok_21
  | 22 => exact step_ok_22
  | 23 => exact step_ok_23
  | 24 => exact step_ok_24
  | 25 => exact step_ok_25
  | 26 => exact step_ok_26
  | 27 => exact step_ok_27
  | 28 => exact step_ok_28
  | 29 => exact step_ok_29
  | 30 => exact step_ok_30
  | 31 => exact step_ok_31
  | 32 => exact step_ok_32
  | 33 => exact step_ok_33
  | 34 => exact step_ok_34
  | 35 => exact step_ok_35
  | 36 => exact step_ok_36
  | 0 => omega
  | _ + 37 => omega

private lemma U_pos_avoid :
    (List.range 37).all (fun k =>
      (U k).all fun p => decide (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 < 256 ∨ p.2 < 65536))) = true := by
  decide

private lemma U_mem_props (k : Nat) (hk : k ≤ 36) (p : Nat × Nat) (hp : p ∈ U k) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 < 256 ∨ p.2 < 65536) := by
  have h1 := List.all_eq_true.mp U_pos_avoid k (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 p hp
  exact of_decide_eq_true h2

private lemma U_step_closed (k i : Nat) (hk : k ≤ 36) (hi : i < k)
    (p q : Nat × Nat) (hp : p ∈ U i) (hq : q ∈ U (k - 1 - i)) :
    (∃ r ∈ U k, min (p.1 + q.1) 256 ≤ r.1 ∧ min (p.2 * q.2) 65536 ≤ r.2) ∧
    (∃ r ∈ U k, min (p.1 * q.1) 256 ≤ r.1 ∧ min (p.2 + q.2) 65536 ≤ r.2) := by
  have hchk := checkLevel_all k (by omega) hk
  by_cases hle : i ≤ k - 1 - i
  · have h1 := List.all_eq_true.mp hchk i (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 p hp
    have h3 := List.all_eq_true.mp h2 q hq
    unfold checkPair at h3
    rw [Bool.and_eq_true] at h3
    constructor
    · obtain ⟨r, hr, hdec⟩ := List.any_eq_true.mp h3.1
      exact ⟨r, hr, of_decide_eq_true hdec⟩
    · obtain ⟨r, hr, hdec⟩ := List.any_eq_true.mp h3.2
      exact ⟨r, hr, of_decide_eq_true hdec⟩
  · have hj : k - 1 - i < (k + 1) / 2 := by omega
    have h1 := List.all_eq_true.mp hchk (k - 1 - i) (List.mem_range.mpr hj)
    have h2 := List.all_eq_true.mp h1 q hq
    have hsub : k - 1 - (k - 1 - i) = i := by omega
    rw [hsub] at h2
    have h3 := List.all_eq_true.mp h2 p hp
    unfold checkPair at h3
    rw [Bool.and_eq_true] at h3
    constructor
    · obtain ⟨r, hr, hdec⟩ := List.any_eq_true.mp h3.1
      have hd := of_decide_eq_true hdec
      refine ⟨r, hr, ?_, ?_⟩
      · rw [Nat.add_comm]; exact hd.1
      · rw [Nat.mul_comm]; exact hd.2
    · obtain ⟨r, hr, hdec⟩ := List.any_eq_true.mp h3.2
      have hd := of_decide_eq_true hdec
      refine ⟨r, hr, ?_, ?_⟩
      · rw [Nat.mul_comm]; exact hd.1
      · rw [Nat.add_comm]; exact hd.2

private def dom (p : Nat × Nat) (a b : Nat) : Prop :=
  (p.1 < 256 → a ≤ p.1) ∧ (p.2 < 65536 → b ≤ p.2)

private lemma dom_union {p q r : Nat × Nat} {a1 b1 a2 b2 : Nat}
    (hp2 : 1 ≤ p.2) (hq2 : 1 ≤ q.2)
    (hdp : dom p a1 b1) (hdq : dom q a2 b2)
    (hr1 : min (p.1 + q.1) 256 ≤ r.1) (hr2 : min (p.2 * q.2) 65536 ≤ r.2) :
    dom r (a1 + a2) (b1 * b2) := by
  constructor
  · intro hlt
    have hsum : p.1 + q.1 ≤ r.1 := by omega
    have h1 : a1 ≤ p.1 := hdp.1 (by omega)
    have h2 : a2 ≤ q.1 := hdq.1 (by omega)
    omega
  · intro hlt
    have hprod : p.2 * q.2 ≤ r.2 := by omega
    have hp_lt : p.2 < 65536 := by
      have : p.2 ≤ p.2 * q.2 := Nat.le_mul_of_pos_right p.2 (by omega)
      omega
    have hq_lt : q.2 < 65536 := by
      have : q.2 ≤ p.2 * q.2 := Nat.le_mul_of_pos_left q.2 (by omega)
      omega
    exact (Nat.mul_le_mul (hdp.2 hp_lt) (hdq.2 hq_lt)).trans hprod

private lemma dom_inter {p q r : Nat × Nat} {a1 b1 a2 b2 : Nat}
    (hp1 : 1 ≤ p.1) (hq1 : 1 ≤ q.1)
    (hdp : dom p a1 b1) (hdq : dom q a2 b2)
    (hr1 : min (p.1 * q.1) 256 ≤ r.1) (hr2 : min (p.2 + q.2) 65536 ≤ r.2) :
    dom r (a1 * a2) (b1 + b2) := by
  constructor
  · intro hlt
    have hprod : p.1 * q.1 ≤ r.1 := by omega
    have hp_lt : p.1 < 256 := by
      have : p.1 ≤ p.1 * q.1 := Nat.le_mul_of_pos_right p.1 (by omega)
      omega
    have hq_lt : q.1 < 256 := by
      have : q.1 ≤ p.1 * q.1 := Nat.le_mul_of_pos_left q.1 (by omega)
      omega
    exact (Nat.mul_le_mul (hdp.1 hp_lt) (hdq.1 hq_lt)).trans hprod
  · intro hlt
    have hsum : p.2 + q.2 ≤ r.2 := by omega
    have h1 : b1 ≤ p.2 := hdp.2 (by omega)
    have h2 : b2 ≤ q.2 := hdq.2 (by omega)
    omega

private def F_wit (k : Nat) : Set T :=
  {u | 36 < k ∨ ∃ m1 m0, HasCover u m1 ∧ HasCover uᶜ m0 ∧ ∃ p ∈ U k, dom p m1 m0}

private lemma F_wit_base : freeSet ⊆ F_wit 0 := by
  intro u hu
  right
  obtain ⟨h1, h0⟩ := free_hasCover hu
  refine ⟨1, 1, h1, h0, (1, 1), ?_, ?_⟩
  · simp [U]
  · exact ⟨fun _ => le_refl 1, fun _ => le_refl 1⟩

private lemma F_wit_closed (i j : Nat) (x y : T) (b : Bool)
    (hx : x ∈ F_wit i) (hy : y ∈ F_wit j) :
    op b x y ∈ F_wit (i + j + 1) := by
  by_cases hgt : 36 < i + j + 1
  · exact Or.inl hgt
  · right
    have hk : i + j + 1 ≤ 36 := by omega
    have hi : ¬ (36 < i) := by omega
    have hj : ¬ (36 < j) := by omega
    rcases hx with h | ⟨m1, m0, hxm1, hxm0, p, hp, hdp⟩
    · exact (hi h).elim
    rcases hy with h | ⟨n1, n0, hyn1, hyn0, q, hq, hdq⟩
    · exact (hj h).elim
    have hsub : i + j + 1 - 1 - i = j := by omega
    have hq' : q ∈ U (i + j + 1 - 1 - i) := by rw [hsub]; exact hq
    have hcl := U_step_closed (i + j + 1) i hk (by omega) p q hp hq'
    have hpp := U_mem_props i (by omega) p hp
    have hqp := U_mem_props j (by omega) q hq
    cases b
    · obtain ⟨r, hr, hr1, hr2⟩ := hcl.1
      refine ⟨m1 + n1, m0 * n0, cover_union hxm1 hyn1, ?_, r, hr,
        dom_union hpp.2.1 hqp.2.1 hdp hdq hr1 hr2⟩
      change HasCover (x ∪ y)ᶜ (m0 * n0)
      rw [Set.compl_union]
      exact cover_inter hxm0 hyn0
    · obtain ⟨r, hr, hr1, hr2⟩ := hcl.2
      refine ⟨m1 * n1, m0 + n0, cover_inter hxm1 hyn1, ?_, r, hr,
        dom_inter hpp.1 hqp.1 hdp hdq hr1 hr2⟩
      change HasCover (x ∩ y)ᶜ (m0 + n0)
      rw [Set.compl_inter]
      exact cover_union hxm0 hyn0

private lemma target_not_in_F_wit (k : Nat) (hk : k ≤ 36) : target ∉ F_wit k := by
  rintro (hgt | ⟨m1, m0, hm1, hm0, p, hp, hdp⟩)
  · omega
  · have hlb1 : 256 ≤ m1 := target_cover1_lb hm1
    have hlb0 : 65536 ≤ m0 := target_cover0_lb hm0
    have havoid := (U_mem_props k hk p hp).2.2
    rcases havoid with h1 | h2
    · have := hdp.1 h1; omega
    · have := hdp.2 h2; omega

end PEqualNP.Outside.L_lib_25780_aux

open PEqualNP.Outside.L_lib_25780_aux in
theorem PEqualNP.Outside.L_lib_25780 :
¬ (∀ (n s : Nat) (t : Set (Fin n × Fin n)),
  let T := Set (Fin n × Fin n)
  let free : Set T := {u | (∃ a : Set (Fin n), u = {p | p.1 ∈ a}) ∨
                            (∃ a : Set (Fin n), u = {p | p.2 ∈ a})}
  let op := fun (b : Bool) (x y : T) => if b then x ∩ y else x ∪ y
  let step := fun (A : Set T) (g : T × T × Bool) =>
    A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = op g.2.2 g.1 g.2.1}
  (∃ gs : List (T × T × Bool), gs.length = s ∧ t ∈ gs.foldl step free) →
  ∃ k ≤ s, ∀ F : Nat → Set T, free ⊆ F 0 →
    (∀ i j x y b, x ∈ F i → y ∈ F j → op b x y ∈ F (i+j+1)) →
    t ∈ F k) := by
  intro hall
  have hspec := hall N 36 target ⟨allGates, rfl, target_in_dag⟩
  obtain ⟨k, hk, hF⟩ := hspec
  exact target_not_in_F_wit k hk (hF F_wit F_wit_base F_wit_closed)
