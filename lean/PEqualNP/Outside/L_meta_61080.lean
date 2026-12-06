import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61080

theorem sinj {m i j i' j' : Nat} (hj : j < m+1) (hj' : j' < m+1)
    (h : i*(m+1)+j = i'*(m+1)+j') : i = i' ∧ j = j' := by
  have e1 : ∀ x y : Nat, y < m+1 → (x*(m+1)+y)/(m+1) = x := by
    intro x y hy
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  have e2 : ∀ x y : Nat, y < m+1 → (x*(m+1)+y)%(m+1) = y := by
    intro x y hy
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  refine ⟨?_, ?_⟩
  · rw [← e1 i j hj, ← e1 i' j' hj', h]
  · rw [← e2 i j hj, ← e2 i' j' hj', h]

theorem sbound {v m i j : Nat} (hi : i < v) (hj : j < m+1) : i*(m+1)+j < v*(m+1) := by
  have := Nat.mul_le_mul_right (m+1) (show i+1 ≤ v by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

theorem decomp {v m x : Nat} (hx : x < v*(m+1)) : ∃ i j, i < v ∧ j < m+1 ∧ x = i*(m+1)+j :=
  ⟨x/(m+1), x%(m+1), (Nat.div_lt_iff_lt_mul (by omega)).2 hx, Nat.mod_lt _ (by omega),
    by linarith [Nat.div_add_mod x (m+1), Nat.mul_comm (m+1) (x/(m+1))]⟩

theorem Dform {v m : Nat} (hv : 0 < v) : v*(m+1) = v + m + m*(v-1) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w+1 := ⟨v-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem card_lt (N q : Nat) (hq : q ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < q)).card = q := by
  have : (Finset.univ.filter (fun j : Fin N => j.val < q)).map Fin.valEmbedding =
      Finset.range q := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

theorem injOn_of_cover {N q : Nat} (hq : q ≤ N) (W : Finset (Fin 3 → Fin N))
    (f : (Fin 3 → Fin N) → Fin N) (hW : W.card ≤ q)
    (hc : ∀ j : Fin N, j.val < q ↔ ∃ t ∈ W, f t = j) : Set.InjOn f W := by
  have him : W.image f = Finset.univ.filter (fun j : Fin N => j.val < q) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hc j).symm
  have h1 := Finset.card_image_le (s := W) (f := f)
  rw [him, card_lt N q hq] at h1
  apply Finset.card_image_iff.mp
  rw [him, card_lt N q hq]
  omega

def Pred (v m : Nat) (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool) (D q a b c : Nat) : Prop :=
    (∃ i : Fin v, ∃ j : Fin (m+1), a = D+(i.val*(m+1)+j.val) ∧
      ((b = a ∧ c = 2*(i.val*(m+1)+j.val)) ∨
       (b = D+(i.val*(m+1)+(j.val+1)%(m+1)) ∧ c = 2*(i.val*(m+1)+j.val)+1))) ∨
    (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool, a = (if z then q+i.val else i.val) ∧
      b = i.val ∧ c = 2*(i.val*(m+1)+0)+y.toNat ∧ (i ∈ U → y = z)) ∨
    (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool, L h i y = true ∧
      a = v+h.val ∧ b = a ∧ c = 2*(i.val*(m+1)+(h.val+1))+y.toNat) ∨
    (v+m ≤ a ∧ a < D ∧ b = a ∧ c < q)

theorem cls1 {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool} {D q a b c : Nat}
    (hv : 0 < v) (hD : D = v*(m+1)) (hq : q = 2*D)
    (h : Pred v m U L D q a b c) {i j : Nat} (hi : i < v) (hj : j < m+1)
    (ha : a = D + (i*(m+1)+j)) :
    (b = a ∧ c = 2*(i*(m+1)+j)) ∨ (b = D+(i*(m+1)+(j+1)%(m+1)) ∧ c = 2*(i*(m+1)+j)+1) := by
  have hs := sbound hi hj
  have hvm := Dform (m := m) hv
  rcases h with ⟨i', j', ha', h'⟩ | ⟨i', z, y, ha', -⟩ | ⟨h', i', y, -, ha', -⟩ | ⟨h1, h2, -⟩
  · obtain ⟨e1, e2⟩ := sinj (i := i) (i' := i'.val) hj j'.isLt (by omega)
    rw [← e1, ← e2] at h'
    exact h'
  · have := i'.isLt
    split_ifs at ha' <;> omega
  · have := h'.isLt
    omega
  · omega

theorem back (v m : Nat) (hv : 0 < v) (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (D q N : Nat) (hD : D = v*(m+1)) (hq : q = 2*D) (hN : N = q+v)
    (X Y : Fin v → Bool) (W : Finset (Fin 3 → Fin N))
    (hWF : ∀ t ∈ W, Pred v m U L D q (t 0).val (t 1).val (t 2).val)
    (hWc : W.card ≤ q)
    (hc0 : ∀ j : Fin N, ((v ≤ j.val ∧ j.val < q) ∨
        ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)) ↔
        ∃ t ∈ W, t 0 = j)
    (hc1 : ∀ j : Fin N, j.val < q ↔ ∃ t ∈ W, t 1 = j)
    (hc2 : ∀ j : Fin N, j.val < q ↔ ∃ t ∈ W, t 2 = j)
    (hdec : ∀ i, (Y i = true ↔ ∃ t ∈ W, (t 0).val = D+(i.val*(m+1)+0) ∧
        (t 2).val = 2*(i.val*(m+1)+0))) :
    (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, L h i (Y i) = true := by
  have hvm := Dform (m := m) hv
  have hqN : q ≤ N := by omega
  have injB := injOn_of_cover hqN W (fun t => t 1) hWc hc1
  have injC := injOn_of_cover hqN W (fun t => t 2) hWc hc2

  have hit : ∀ a : Nat, v ≤ a → a < q → ∃ t ∈ W, (t 0).val = a := by
    intro a h1 h2
    obtain ⟨t, ht, e⟩ := (hc0 ⟨a, by omega⟩).1 (Or.inl ⟨h1, h2⟩)
    exact ⟨t, ht, by rw [e]⟩

  have hpar : ∀ i : Fin v, ∀ j, j < m+1 → ∃ t ∈ W, (t 0).val = D + (i.val*(m+1)+j) ∧
      (t 2).val = 2*(i.val*(m+1)+j) + (!Y i).toNat := by
    intro i
    let Ev := fun j => ∃ t ∈ W, (t 0).val = D + (i.val*(m+1)+j) ∧ (t 1).val = (t 0).val ∧
      (t 2).val = 2*(i.val*(m+1)+j)
    let Od := fun j => ∃ t ∈ W, (t 0).val = D + (i.val*(m+1)+j) ∧
      (t 1).val = D + (i.val*(m+1)+(j+1)%(m+1)) ∧ (t 2).val = 2*(i.val*(m+1)+j)+1
    have dich : ∀ j, j < m+1 → Ev j ∨ Od j := by
      intro j hj
      have hs := sbound i.isLt hj
      obtain ⟨t, ht, e⟩ := hit (D + (i.val*(m+1)+j)) (by omega) (by omega)
      rcases cls1 hv hD hq (hWF t ht) i.isLt hj e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨t, ht, e, h1, h2⟩
      · exact Or.inr ⟨t, ht, e, h1, h2⟩
    have step : ∀ j, j < m+1 → Od j → ¬ Ev ((j+1)%(m+1)) := by
      intro j hj ⟨t1, ht1, a1, b1, c1⟩ ⟨t2, ht2, a2, b2, c2⟩
      have : t1 = t2 := injB ht1 ht2 (Fin.ext (by rw [b1, b2, a2]))
      subst this
      omega
    have ev0 : Y i = true → ∀ j, j < m+1 → Ev j := by
      intro hy
      obtain ⟨t, ht, a, c⟩ := (hdec i).1 hy
      have e0 : Ev 0 := by
        rcases cls1 hv hD hq (hWF t ht) i.isLt (by omega) a with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨t, ht, a, h1, h2⟩
        · omega
      have hk : ∀ k, k ≤ m → Ev (m - k) := by
        intro k
        induction k with
        | zero =>
          intro _
          rcases dich m (by omega) with h | h
          · simpa using h
          · exact absurd (by rw [Nat.mod_self]; exact e0) (step m (by omega) h)
        | succ k ih =>
          intro hk
          rcases dich (m - (k+1)) (by omega) with h | h
          · exact h
          · have e := ih (by omega)
            have : (m - (k+1) + 1) % (m+1) = m - k := by
              rw [show m - (k+1) + 1 = m - k by omega]; exact Nat.mod_eq_of_lt (by omega)
            exact absurd (by rw [this]; exact e) (step _ (by omega) h)
      intro j hj
      have := hk (m - j) (by omega)
      rwa [show m - (m - j) = j by omega] at this
    have od0 : Y i = false → ∀ j, j < m+1 → Od j := by
      intro hy j
      induction j with
      | zero =>
        intro _
        rcases dich 0 (by omega) with ⟨t, ht, a, -, c⟩ | h
        · have := (hdec i).2 ⟨t, ht, a, c⟩
          rw [hy] at this
          exact absurd this (by simp)
        · exact h
      | succ j ih =>
        intro hj
        rcases dich (j+1) hj with h | h
        · exact absurd (by rw [Nat.mod_eq_of_lt hj]; exact h) (step j (by omega) (ih (by omega)))
        · exact h
    intro j hj
    cases hy : Y i
    · obtain ⟨t, ht, a, -, c⟩ := od0 hy j hj
      exact ⟨t, ht, a, by simp [c]⟩
    · obtain ⟨t, ht, a, -, c⟩ := ev0 hy j hj
      exact ⟨t, ht, a, by simp [c]⟩

  have slot : ∀ (i : Fin v) (j : Nat), j < m+1 → ∀ t ∈ W, ∀ y : Bool,
      (t 2).val = 2*(i.val*(m+1)+j) + y.toNat → ((t 0).val < D ∨ q ≤ (t 0).val) → y = Y i := by
    intro i j hj t ht y hc ha
    obtain ⟨t', ht', a', c'⟩ := hpar i j hj
    have hs := sbound i.isLt hj
    by_contra hne
    have hy : y = !Y i := by revert hne; cases y <;> cases Y i <;> decide
    have : t = t' := injC ht ht' (Fin.ext (by rw [hc, c', hy]))
    subst this
    omega
  refine ⟨?_, ?_⟩
  · intro i hiU
    obtain ⟨t, ht, e⟩ := (hc0 ⟨if X i then q + i.val else i.val, by split_ifs <;> omega⟩).1
      (Or.inr ⟨i, by cases X i <;> simp⟩)
    have ea : (t 0).val = if X i then q + i.val else i.val := by rw [e]
    have hlab : (t 0).val < v ∨ q ≤ (t 0).val := by rw [ea]; split_ifs <;> omega
    rcases hWF t ht with ⟨i', j', ha', -⟩ | ⟨i', z, y, ha', -, hc', hU⟩ |
        ⟨h', i', y, -, ha', -⟩ | ⟨h1, h2, -⟩
    · have := sbound i'.isLt j'.isLt
      omega
    · have hii : i' = i ∧ z = X i := by
        have := i.isLt
        have := i'.isLt
        rw [ea] at ha'
        cases hz : z <;> cases hx : X i <;> simp only [hz, hx] at ha' <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at ha' <;>
          first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
      obtain ⟨rfl, rfl⟩ := hii
      have := slot i' 0 (by omega) t ht y hc' (by omega)
      rw [← this]
      exact hU hiU
    · have := h'.isLt
      omega
    · omega
  · intro h
    have hh := h.isLt
    obtain ⟨t, ht, e⟩ := hit (v + h.val) (by omega) (by omega)
    rcases hWF t ht with ⟨i', j', ha', -⟩ | ⟨i', z, y, ha', -⟩ |
        ⟨h', i', y, hL, ha', -, hc'⟩ | ⟨h1, h2, -⟩
    · omega
    · have := i'.isLt
      split_ifs at ha' <;> omega
    · have : h' = h := Fin.ext (by omega)
      subst this
      have := slot i' (h'.val+1) (by omega) t ht y hc' (by omega)
      exact ⟨i', by rw [← this]; exact hL⟩
    · omega

def Iv (v m : Nat) (I : Fin m → Fin v) (h : Nat) : Nat :=
  if hh : h < m then (I ⟨h, hh⟩).val else 0

def Aval (v m D q : Nat) (X Y : Fin v → Bool) (J : Nat → Nat) (i : Fin v) (j : Nat) (e : Bool) :
    Nat :=
  if e = Y i then
    (if j = 0 then (if X i = true then q + i.val else i.val)
     else if J (j-1) = i.val then v + (j-1)
     else v + m + (j-1)*(v-1) + (if i.val < J (j-1) then i.val else i.val - 1))
  else D + (i.val*(m+1)+j)

def Bval (v m D q : Nat) (X Y : Fin v → Bool) (J : Nat → Nat) (i : Fin v) (j : Nat) (e : Bool) :
    Nat :=
  if e = Y i then (if j = 0 then i.val else Aval v m D q X Y J i j e)
  else if Y i = true then D + (i.val*(m+1)+j) else D + (i.val*(m+1)+(j+1)%(m+1))

def Trip (N : Nat) (hN : 0 < N) (a b c : Nat) : Fin 3 → Fin N :=
  ![⟨a % N, Nat.mod_lt _ hN⟩, ⟨b % N, Nat.mod_lt _ hN⟩, ⟨c % N, Nat.mod_lt _ hN⟩]

theorem fwd (v m : Nat) (hv : 0 < v) (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (D q N : Nat) (hD : D = v*(m+1)) (hq : q = 2*D) (hN : N = q+v)
    (X Y : Fin v → Bool) (hU : ∀ i ∈ U, Y i = X i) (hL : ∀ h, ∃ i, L h i (Y i) = true) :
    ∃ W : Finset (Fin 3 → Fin N), (∀ t ∈ W, Pred v m U L D q (t 0).val (t 1).val (t 2).val) ∧
      W.card ≤ q ∧
      (∀ j : Fin N, ((v ≤ j.val ∧ j.val < q) ∨
        ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)) ↔
        ∃ t ∈ W, t 0 = j) ∧
      (∀ j : Fin N, j.val < q ↔ ∃ t ∈ W, t 1 = j) ∧
      (∀ j : Fin N, j.val < q ↔ ∃ t ∈ W, t 2 = j) ∧
      (∀ i, (Y i = true ↔ ∃ t ∈ W, (t 0).val = D+(i.val*(m+1)+0) ∧
        (t 2).val = 2*(i.val*(m+1)+0))) := by
  have hvm := Dform (m := m) hv
  have hNpos : 0 < N := by omega
  choose I hI using hL
  let J := Iv v m I
  have hJv : ∀ h, J h < v := by
    intro h
    simp only [J, Iv]
    split_ifs
    · exact (I _).isLt
    · exact hv
  have hJI : ∀ h : Fin m, J h.val = (I h).val := by
    intro h
    simp only [J, Iv, dif_pos h.isLt]
  let A := Aval v m D q X Y J
  let B := Bval v m D q X Y J
  let C := fun (i : Fin v) (j : Nat) (e : Bool) => 2*(i.val*(m+1)+j) + e.toNat
  let W := (Finset.univ : Finset (Fin v × Fin (m+1) × Bool)).image
    (fun p => Trip N hNpos (A p.1 p.2.1.val p.2.2) (B p.1 p.2.1.val p.2.2) (C p.1 p.2.1.val p.2.2))

  have hA : ∀ (i : Fin v) j e, j < m+1 → A i j e < N ∧ B i j e < q ∧ C i j e < q ∧
      Pred v m U L D q (A i j e) (B i j e) (C i j e) ∧
      ((v ≤ A i j e ∧ A i j e < q) ∨
        ∃ h : Fin v, (X h = false ∧ A i j e = h.val) ∨ (X h = true ∧ A i j e = q+h.val)) := by
    intro i j e hj
    have hs := sbound i.isLt hj
    have hi := i.isLt
    by_cases he : e = Y i
    · subst he
      by_cases hj0 : j = 0
      · subst hj0
        have hA0 : A i 0 (Y i) = if X i = true then q + i.val else i.val := by
          simp [A, Aval]
        have hB0 : B i 0 (Y i) = i.val := by simp [B, Bval]
        rw [hA0, hB0]
        refine ⟨by split_ifs <;> omega, by omega, by simp only [C]; cases Y i <;> simp <;> omega,
          Or.inr (Or.inl ⟨i, X i, Y i, rfl, rfl, rfl, fun h => hU i h⟩), Or.inr ⟨i, ?_⟩⟩
        cases X i <;> simp
      · have hh : j - 1 < m := by omega
        by_cases hc : J (j-1) = i.val
        · have hA1 : A i j (Y i) = v + (j-1) := by simp [A, Aval, hj0, hc]
          have hB1 : B i j (Y i) = v + (j-1) := by simp [B, Bval, hj0, hA1.symm]; rfl
          rw [hA1, hB1]
          refine ⟨by omega, by omega, by simp only [C]; cases Y i <;> simp <;> omega,
            Or.inr (Or.inr (Or.inl ⟨⟨j-1, hh⟩, i, Y i, ?_, rfl, rfl, ?_⟩)), Or.inl ⟨by omega, by omega⟩⟩
          · have : I ⟨j-1, hh⟩ = i := Fin.ext (by rw [← hJI ⟨j-1, hh⟩]; exact hc)
            rw [← this]
            exact hI _
          · simp only [C]
            congr 3
            omega
        · have hA1 : A i j (Y i) = v + m + (j-1)*(v-1) +
              (if i.val < J (j-1) then i.val else i.val - 1) := by simp [A, Aval, hj0, hc]
          have hB1 : B i j (Y i) = A i j (Y i) := by simp [B, Bval, hj0]; rfl
          have hidx : (if i.val < J (j-1) then i.val else i.val - 1) < v - 1 := by
            have := hJv (j-1)
            split_ifs <;> omega
          have hmul := Nat.mul_le_mul_right (v-1) (show j - 1 + 1 ≤ m by omega)
          rw [Nat.add_mul, one_mul] at hmul
          rw [hB1, hA1]
          refine ⟨by omega, by omega, by simp only [C]; cases Y i <;> simp <;> omega,
            Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, ?_⟩)), Or.inl ⟨by omega, by omega⟩⟩
          simp only [C]
          cases Y i <;> simp <;> omega
    · have hA2 : A i j e = D + (i.val*(m+1)+j) := by simp [A, Aval, he]
      have hmod := Nat.mod_lt (j+1) (show 0 < m+1 by omega)
      have hs2 := sbound i.isLt hmod
      rw [hA2]
      refine ⟨by omega, ?_, by simp only [C]; cases e <;> simp <;> omega,
        Or.inl ⟨i, ⟨j, hj⟩, rfl, ?_⟩, Or.inl ⟨by omega, by omega⟩⟩
      · simp only [B, Bval, if_neg he]
        split_ifs <;> omega
      · simp only [B, Bval, if_neg he, C]
        cases hy : Y i <;> cases e <;> simp_all
  have hmem : ∀ t ∈ W, ∃ (i : Fin v) (j : Nat) (e : Bool), j < m+1 ∧ (t 0).val = A i j e ∧
      (t 1).val = B i j e ∧ (t 2).val = C i j e := by
    intro t ht
    obtain ⟨⟨i, j, e⟩, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h1, h2, h3, -⟩ := hA i j.val e j.isLt
    exact ⟨i, j.val, e, j.isLt, by simp [Trip, Nat.mod_eq_of_lt h1],
      by simp [Trip, Nat.mod_eq_of_lt (show B i j e < N by omega)],
      by simp [Trip, Nat.mod_eq_of_lt (show C i j e < N by omega)]⟩
  have hget : ∀ (i : Fin v) (j : Nat) (e : Bool), j < m+1 → ∃ t ∈ W, (t 0).val = A i j e ∧
      (t 1).val = B i j e ∧ (t 2).val = C i j e := by
    intro i j e hj
    obtain ⟨h1, h2, h3, -⟩ := hA i j e hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i, ⟨j, hj⟩, e)), ?_, ?_, ?_⟩
    · simp [Trip, Nat.mod_eq_of_lt h1]
    · simp [Trip, Nat.mod_eq_of_lt (show B i j e < N by omega)]
    · simp [Trip, Nat.mod_eq_of_lt (show C i j e < N by omega)]
  have hBA : ∀ (i : Fin v) j, j ≠ 0 → B i j (Y i) = A i j (Y i) := by
    intro i j hj
    simp [B, Bval, hj]
    rfl
  have hmid : ∀ a, v ≤ a → a < D → ∃ (i : Fin v) (j : Nat), j < m+1 ∧ j ≠ 0 ∧ A i j (Y i) = a := by
    intro a h1 h2
    by_cases h3 : a < v + m
    · have hJ := hJI ⟨a - v, by omega⟩
      refine ⟨I ⟨a - v, by omega⟩, a - v + 1, by omega, by omega, ?_⟩
      simp only [Fin.val_mk] at hJ
      simp [A, Aval, hJ]
      omega
    · have hk : a - (v+m) < m*(v-1) := by omega
      have hw : 0 < v - 1 := by
        by_contra hw0
        rw [show v - 1 = 0 by omega, Nat.mul_zero] at hk
        omega
      obtain ⟨hh, rr, hhm, hr, hkr⟩ : ∃ hh rr, hh < m ∧ rr < v - 1 ∧ hh*(v-1) + rr = a - (v+m) :=
        ⟨(a - (v+m)) / (v-1), (a - (v+m)) % (v-1), (Nat.div_lt_iff_lt_mul hw).2 hk,
          Nat.mod_lt _ hw, by
            linarith [Nat.div_add_mod (a - (v+m)) (v-1), Nat.mul_comm (v-1) ((a - (v+m)) / (v-1))]⟩
      have hJh := hJv hh
      by_cases hrJ : rr < J hh
      · refine ⟨⟨rr, by omega⟩, hh + 1, by omega, by omega, ?_⟩
        have hne : J hh ≠ rr := by omega
        simp [A, Aval, hne, hrJ]
        omega
      · refine ⟨⟨rr + 1, by omega⟩, hh + 1, by omega, by omega, ?_⟩
        have hne : J hh ≠ rr + 1 := by omega
        have hlt : ¬ (rr + 1 < J hh) := by omega
        simp [A, Aval, hne, hlt]
        omega
  have hhigh : ∀ a, D ≤ a → a < q → ∃ (i : Fin v) (j : Nat), j < m+1 ∧ a = D + (i.val*(m+1)+j) := by
    intro a h1 h2
    obtain ⟨i, j, hi, hj, e⟩ := decomp (v := v) (m := m) (x := a - D) (by omega)
    exact ⟨⟨i, hi⟩, j, hj, by simp only [Fin.val_mk]; omega⟩
  have hfin : ∀ (t : Fin 3 → Fin N) (k : Fin 3) (j : Fin N), (t k).val = j.val → t k = j :=
    fun t k j h => Fin.ext h
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, j, e, hj, h0, h1, h2⟩ := hmem t ht
    rw [h0, h1, h2]
    exact (hA i j e hj).2.2.2.1
  · refine (Finset.card_image_le).trans (Nat.le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [hq, hD]
    ring
  · intro jN
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h, ⟨hx, hj⟩ | ⟨hx, hj⟩⟩)
      · by_cases h3 : jN.val < D
        · obtain ⟨i, j, hj, hj0, e⟩ := hmid jN.val h1 h3
          obtain ⟨t, ht, a, -, -⟩ := hget i j (Y i) hj
          exact ⟨t, ht, hfin _ _ _ (a.trans e)⟩
        · obtain ⟨i, j, hj, e⟩ := hhigh jN.val (by omega) h2
          obtain ⟨t, ht, a, -, -⟩ := hget i j (!Y i) hj
          refine ⟨t, ht, hfin _ _ _ (a.trans ?_)⟩
          rw [e]
          cases hy : Y i <;> simp [A, Aval, hy]
      · obtain ⟨t, ht, a, -, -⟩ := hget h 0 (Y h) (by omega)
        refine ⟨t, ht, hfin _ _ _ (a.trans ?_)⟩
        simp [A, Aval, hx, hj]
      · obtain ⟨t, ht, a, -, -⟩ := hget h 0 (Y h) (by omega)
        refine ⟨t, ht, hfin _ _ _ (a.trans ?_)⟩
        simp [A, Aval, hx, hj]
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, j, e, hj, h0, -, -⟩ := hmem t ht
      rw [h0]
      exact (hA i j e hj).2.2.2.2
  · intro jN
    constructor
    · intro h2
      by_cases h1 : jN.val < v
      · obtain ⟨t, ht, -, b, -⟩ := hget ⟨jN.val, h1⟩ 0 (Y ⟨jN.val, h1⟩) (by omega)
        refine ⟨t, ht, hfin _ _ _ (b.trans ?_)⟩
        simp [B, Bval]
      by_cases h3 : jN.val < D
      · obtain ⟨i, j, hj, hj0, e⟩ := hmid jN.val (by omega) h3
        obtain ⟨t, ht, -, b, -⟩ := hget i j (Y i) hj
        exact ⟨t, ht, hfin _ _ _ (b.trans ((hBA i j hj0).trans e))⟩
      · obtain ⟨i, j, hj, e⟩ := hhigh jN.val (by omega) h2
        cases hy : Y i
        · by_cases hj0 : j = 0
          · obtain ⟨t, ht, -, b, -⟩ := hget i m true (by omega)
            refine ⟨t, ht, hfin _ _ _ (b.trans ?_)⟩
            simp [B, Bval, hy, e, hj0]
          · obtain ⟨t, ht, -, b, -⟩ := hget i (j-1) true (by omega)
            refine ⟨t, ht, hfin _ _ _ (b.trans ?_)⟩
            have : (j - 1 + 1) % (m+1) = j := by
              rw [show j - 1 + 1 = j by omega]; exact Nat.mod_eq_of_lt hj
            simp [B, Bval, hy, e, this]
        · obtain ⟨t, ht, -, b, -⟩ := hget i j false hj
          refine ⟨t, ht, hfin _ _ _ (b.trans ?_)⟩
          simp [B, Bval, hy, e]
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, j, e, hj, -, h1, -⟩ := hmem t ht
      rw [h1]
      exact (hA i j e hj).2.1
  · intro jN
    constructor
    · intro h2
      obtain ⟨i, j, hi, hj, e⟩ := decomp (v := v) (m := m) (x := jN.val / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one jN.val with hp | hp
      · obtain ⟨t, ht, -, -, c⟩ := hget ⟨i, hi⟩ j false hj
        refine ⟨t, ht, hfin _ _ _ (c.trans ?_)⟩
        simp only [C, Fin.val_mk, Bool.toNat_false]
        omega
      · obtain ⟨t, ht, -, -, c⟩ := hget ⟨i, hi⟩ j true hj
        refine ⟨t, ht, hfin _ _ _ (c.trans ?_)⟩
        simp only [C, Fin.val_mk, Bool.toNat_true]
        omega
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, j, e, hj, -, -, h2⟩ := hmem t ht
      rw [h2]
      exact (hA i j e hj).2.2.1
  · intro i
    constructor
    · intro hy
      obtain ⟨t, ht, a, -, c⟩ := hget i 0 false (by omega)
      refine ⟨t, ht, ?_, ?_⟩
      · rw [a]
        simp [A, Aval, hy]
      · rw [c]
        simp [C]
    · rintro ⟨t, ht, ha, hc⟩
      obtain ⟨i', j, e, hj, h0, -, h2⟩ := hmem t ht
      have hs := sbound i.isLt (show 0 < m+1 by omega)
      have he : e = false := by
        cases e
        · rfl
        · simp only [C, Bool.toNat_true] at h2
          omega
      subst he
      simp only [C, Bool.toNat_false] at h2
      obtain ⟨e1, e2⟩ := sinj (i := i'.val) (i' := i.val) hj (show 0 < m+1 by omega) (by omega)
      have : i' = i := Fin.ext e1
      subst this
      subst e2
      by_contra hy
      have hyf : Y i' = false := by simpa using hy
      have hA0 : A i' 0 false = if X i' = true then q + i'.val else i'.val := by
        simp [A, Aval, hyf]
      rw [hA0] at h0
      have := i'.isLt
      split_ifs at h0 <;> omega

theorem main (v m : Nat) (hv : 0 < v) (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (D q N : Nat) (hD : D = v*(m+1)) (hq : q = 2*D) (hN : N = q+v)
    (F : Finset (Fin 3 → Fin N))
    (hF : ∀ t, t ∈ F ↔ Pred v m U L D q (t 0).val (t 1).val (t 2).val)
    (pin : (Fin v → Bool) → Fin 3 → Finset (Fin N))
    (hp0 : ∀ X j, j ∈ pin X 0 ↔ ((v ≤ j.val ∧ j.val < q) ∨
        ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)))
    (hp1 : ∀ X j, j ∈ pin X 1 ↔ j.val < q)
    (hp2 : ∀ X j, j ∈ pin X 2 ↔ j.val < q)
    (X Y : Fin v → Bool) :
    ((∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, L h i (Y i) = true) ↔
    ∃ W : Finset (Fin 3 → Fin N), W ⊆ F ∧ W.card ≤ q ∧
      (∀ i j, j ∈ pin X i ↔ ∃ t ∈ W, t i = j) ∧
      ∀ i, (Y i = true ↔ ∃ t ∈ W, (t 0).val = D+(i.val*(m+1)+0) ∧ (t 2).val = 2*(i.val*(m+1)+0)) := by
  constructor
  · rintro ⟨hU, hL⟩
    obtain ⟨W, hP, hc, h0, h1, h2, hd⟩ := fwd v m hv U L D q N hD hq hN X Y hU hL
    refine ⟨W, fun t ht => (hF t).2 (hP t ht), hc, ?_, hd⟩
    intro i j
    fin_cases i
    · exact (hp0 X j).trans (h0 j)
    · exact (hp1 X j).trans (h1 j)
    · exact (hp2 X j).trans (h2 j)
  · rintro ⟨W, hWF, hWc, hcov, hdec⟩
    exact back v m hv U L D q N hD hq hN X Y W (fun t ht => (hF t).1 (hWF ht)) hWc
      (fun j => (hp0 X j).symm.trans (hcov 0 j)) (fun j => (hp1 X j).symm.trans (hcov 1 j))
      (fun j => (hp2 X j).symm.trans (hcov 2 j)) hdec

end PEqualNP.Outside.L_meta_61080

theorem PEqualNP.Outside.L_meta_61080 :
∀ (v m : Nat), 0 < v → ∀ (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool),
  let D := v*(m+1)
  let q := 2*D
  let N := q+v
  let s := fun (i : Fin v) (j : Nat) => i.val*(m+1)+j
  let F := Finset.univ.filter (fun t : Fin 3 → Fin N =>
    let a := (t 0).val
    let b := (t 1).val
    let c := (t 2).val
    (∃ i : Fin v, ∃ j : Fin (m+1), a = D+s i j.val ∧
      ((b = a ∧ c = 2*s i j.val) ∨
       (b = D+s i ((j.val+1)%(m+1)) ∧ c = 2*s i j.val+1))) ∨
    (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool, a = (if z then q+i.val else i.val) ∧
      b = i.val ∧ c = 2*s i 0+y.toNat ∧ (i ∈ U → y = z)) ∨
    (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool, L h i y = true ∧
      a = v+h.val ∧ b = a ∧ c = 2*s i (h.val+1)+y.toNat) ∨
    (v+m ≤ a ∧ a < D ∧ b = a ∧ c < q))
  let pin := fun (X : Fin v → Bool) (i : Fin 3) =>
    Finset.univ.filter (fun j : Fin N =>
      if i.val = 0 then (v ≤ j.val ∧ j.val < q) ∨
        ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = q+h.val)
      else j.val < q)
  ∀ X Y : Fin v → Bool,
    ((∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, L h i (Y i) = true) ↔
    ∃ W : Finset (Fin 3 → Fin N), W ⊆ F ∧ W.card ≤ q ∧
      (∀ i j, j ∈ pin X i ↔ ∃ t ∈ W, t i = j) ∧
      ∀ i, (Y i = true ↔ ∃ t ∈ W, (t 0).val = D+s i 0 ∧ (t 2).val = 2*s i 0) := by
  intro v m hv U L D q N s F pin X Y
  exact PEqualNP.Outside.L_meta_61080.main v m hv U L D q N rfl rfl rfl F
    (fun t => by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    pin (fun X j => by simp [pin]) (fun X j => by simp [pin]) (fun X j => by simp [pin]) X Y
