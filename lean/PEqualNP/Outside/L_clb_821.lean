import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_821_aux

open PEqualNP.CircuitLowerBounds

private theorem tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => rfl
  | succ k =>
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [tri_succ]
    omega

private theorem pair_lt_choose {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    j * (j - 1) / 2 + i < n.choose 2 := by
  rw [Nat.choose_two_right]
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
    rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (a := j + 1) (b := n) (by omega)
    simpa only [Nat.add_sub_cancel] using this
  omega

private theorem decode_unique {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : j₁ * (j₁ - 1) / 2 + i₁ = j₂ * (j₂ - 1) / 2 + i₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hle : ∀ {a b c d : ℕ}, a < b → c < d → b * (b - 1) / 2 + a = d * (d - 1) / 2 + c → ¬ b < d := by
    intro a b c d hab _ he hlt
    have h1 : b * (b - 1) / 2 + a < (b + 1) * b / 2 := by rw [tri_succ]; omega
    have h2 : (b + 1) * b / 2 ≤ d * (d - 1) / 2 := by
      have := tri_mono (a := b + 1) (b := d) (by omega)
      simpa only [Nat.add_sub_cancel] using this
    omega
  have h12 : ¬ j₁ < j₂ := hle h₁ h₂ heq
  have h21 : ¬ j₂ < j₁ := hle h₂ h₁ heq.symm
  have hj : j₁ = j₂ := by omega
  subst hj
  exact ⟨by omega, rfl⟩

private noncomputable def srcI (n e : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ i j : ℕ, i < j ∧ j < n ∧ j * (j - 1) / 2 + i = e then Classical.choose h else 0

private theorem srcI_pair {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    srcI n (j * (j - 1) / 2 + i) = i := by
  classical
  unfold srcI
  have hex : ∃ i' j' : ℕ, i' < j' ∧ j' < n ∧ j' * (j' - 1) / 2 + i' = j * (j - 1) / 2 + i :=
    ⟨i, j, hij, hjn, rfl⟩
  rw [dif_pos hex]
  obtain ⟨j', hij', _, heq⟩ := Classical.choose_spec hex
  exact (decode_unique hij' hij heq).1

private theorem srcI_lt {n e : ℕ} (hn : 2 ≤ n) : srcI n e < n - 1 := by
  classical
  unfold srcI
  split_ifs with h
  · obtain ⟨j', hij', hjn', _⟩ := Classical.choose_spec h
    omega
  · omega

private noncomputable def remap (n w : ℕ) : ℕ :=
  if w < n.choose 2 then srcI n w
  else if w < 2 * n.choose 2 then (n - 1) + srcI n (w - n.choose 2)
  else 2 * (n - 1) + (w - 2 * n.choose 2)

private theorem getD_append_of_lt {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private theorem getD_append_of_le {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right h]

private theorem getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

private theorem wires_fold_eq (n : ℕ) (gs : List Gate) :
    ∀ (k : ℕ) (wX wY : List Bool),
      wX.length = 2 * n.choose 2 + k →
      wY.length = 2 * (n - 1) + k →
      (∀ w, wY.getD (remap n w) false = wX.getD w false) →
      ∀ w,
        ((gs.map fun g : Gate => (⟨g.op, g.inputs.map (remap n)⟩ : Gate)).foldl
          (fun (w : List Bool) (g : Gate) => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) wY).getD (remap n w) false =
        (gs.foldl
          (fun (w : List Bool) (g : Gate) => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) wX).getD w false := by
  induction gs with
  | nil =>
    intro k wX wY _ _ hinv w
    exact hinv w
  | cons g gs ih =>
    intro k wX wY hlenX hlenY hinv w
    simp only [List.map_cons, List.foldl_cons]
    have hval : g.op.eval ((g.inputs.map (remap n)).map fun i => wY.getD i false) =
        g.op.eval (g.inputs.map fun i => wX.getD i false) := by
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact hinv i
    rw [hval]
    set b := g.op.eval (g.inputs.map fun i => wX.getD i false)
    apply ih (k + 1) (wX ++ [b]) (wY ++ [b])
    · simp [hlenX]; omega
    · simp [hlenY]; omega
    · intro u
      by_cases hu : u < 2 * n.choose 2
      · have hE : 2 ≤ n := by
          by_contra hlt
          have hchoose : n.choose 2 = 0 := by
            have : n < 2 := by omega
            exact Nat.choose_eq_zero_of_lt this
          omega
        have hrm : remap n u < 2 * (n - 1) := by
          unfold remap
          split_ifs
          · have := srcI_lt (e := u) hE; omega
          · have := srcI_lt (e := u - n.choose 2) hE; omega
        rw [getD_append_of_lt wY [b] _ _ (by omega), getD_append_of_lt wX [b] _ _ (by omega)]
        exact hinv u
      · have hrm : remap n u = 2 * (n - 1) + (u - 2 * n.choose 2) := by
          unfold remap
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hrm]
        by_cases hlt : u < 2 * n.choose 2 + k
        · rw [getD_append_of_lt wY [b] _ _ (by omega), getD_append_of_lt wX [b] _ _ (by omega)]
          rw [← hrm]
          exact hinv u
        · rw [getD_append_of_le wY [b] _ _ (by omega), getD_append_of_le wX [b] _ _ (by omega)]
          have heq : 2 * (n - 1) + (u - 2 * n.choose 2) - wY.length = u - wX.length := by omega
          rw [heq]

private theorem depths_fold_eq (n : ℕ) (gs : List Gate) :
    ∀ (k : ℕ) (dX dY : List ℕ),
      dX.length = 2 * n.choose 2 + k →
      dY.length = 2 * (n - 1) + k →
      (∀ w, dY.getD (remap n w) 0 = dX.getD w 0) →
      ∀ w,
        ((gs.map fun g : Gate => (⟨g.op, g.inputs.map (remap n)⟩ : Gate)).foldl
          (fun (d : List ℕ) (g : Gate) => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) dY).getD (remap n w) 0 =
        (gs.foldl
          (fun (d : List ℕ) (g : Gate) => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) dX).getD w 0 := by
  induction gs with
  | nil =>
    intro k dX dY _ _ hinv w
    exact hinv w
  | cons g gs ih =>
    intro k dX dY hlenX hlenY hinv w
    simp only [List.map_cons, List.foldl_cons]
    have hval : ((g.inputs.map (remap n)).map fun i => dY.getD i 0).foldr max 0 + 1 =
        (g.inputs.map fun i => dX.getD i 0).foldr max 0 + 1 := by
      congr 2
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact hinv i
    rw [hval]
    set b := (g.inputs.map fun i => dX.getD i 0).foldr max 0 + 1
    apply ih (k + 1) (dX ++ [b]) (dY ++ [b])
    · simp [hlenX]; omega
    · simp [hlenY]; omega
    · intro u
      by_cases hu : u < 2 * n.choose 2
      · have hE : 2 ≤ n := by
          by_contra hlt
          have hchoose : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          omega
        have hrm : remap n u < 2 * (n - 1) := by
          unfold remap
          split_ifs
          · have := srcI_lt (e := u) hE; omega
          · have := srcI_lt (e := u - n.choose 2) hE; omega
        rw [getD_append_of_lt dY [b] _ _ (by omega), getD_append_of_lt dX [b] _ _ (by omega)]
        exact hinv u
      · have hrm : remap n u = 2 * (n - 1) + (u - 2 * n.choose 2) := by
          unfold remap
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hrm]
        by_cases hlt : u < 2 * n.choose 2 + k
        · rw [getD_append_of_lt dY [b] _ _ (by omega), getD_append_of_lt dX [b] _ _ (by omega)]
          rw [← hrm]
          exact hinv u
        · rw [getD_append_of_le dY [b] _ _ (by omega), getD_append_of_le dX [b] _ _ (by omega)]
          have heq : 2 * (n - 1) + (u - 2 * n.choose 2) - dY.length = u - dX.length := by omega
          rw [heq]

private theorem card_filter_getD_eq_count (y : List Bool) :
    (Finset.univ.filter (fun i : Fin y.length => y.getD i.val false = true)).card = y.count true := by
  induction y with
  | nil => simp
  | cons a t ih =>
    have hcard :
        (Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t).getD i.val false = true)).card =
        (if a = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin t.length => t.getD i.val false = true)).card := by
      simp only [Finset.card_filter, List.length_cons]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hcard, ih]
    cases a <;> simp <;> omega

private theorem card_active_eq_count {n : ℕ} (y : List Bool) (hy : y.length = n - 1) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - 1 ∧ y.getD (i : ℕ) false = true)).card =
      y.count true := by
  rw [← card_filter_getD_eq_count y]
  refine Finset.card_bij (fun i hi => ⟨i.val, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro a₁ _ a₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨⟨b.val, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, hb⟩

end PEqualNP.Outside.L_clb_821_aux

theorem PEqualNP.Outside.L_clb_821 : (
  (∀ (d m t : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * m) ≤ d →
    (∀ x : List Bool, x.length = m → (C.eval (x ++ x.map (fun b => !b)) = true ↔ t ≤ x.count true)) →
    min t (m - t) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2)) →
  (∀ (d n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d → 1 ≤ k → k ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ d →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    min (k - 1) (n - k) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2))
  ) := by
  intro hThr d n k C hd hk hkn hops hdep hdec
  open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_clb_821_aux in
  let C' : Circuit := ⟨C.gates.map fun g : Gate => (⟨g.op, g.inputs.map (remap n)⟩ : Gate), remap n C.output⟩
  have hsize : C'.size = C.size := by simp [C', Circuit.size]
  have hops' : ∀ g ∈ C'.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    exact hops g₀ hg₀
  have hdep' : C'.depth (2 * (n - 1)) ≤ d := by
    have heq : C'.depth (2 * (n - 1)) = C.depth (2 * n.choose 2) := by
      unfold Circuit.depth Circuit.depths
      apply depths_fold_eq n C.gates 0 (List.replicate (2 * n.choose 2) 0) (List.replicate (2 * (n - 1)) 0)
      · simp
      · simp
      · intro w
        simp [List.getD]
    omega
  have hdec' : ∀ y : List Bool, y.length = n - 1 →
      (C'.eval (y ++ y.map (fun b => !b)) = true ↔ k - 1 ≤ y.count true) := by
    intro y hy
    let x : List Bool := List.ofFn fun e : Fin (n.choose 2) => y.getD (srcI n e.val) false
    have hxlen : x.length = n.choose 2 := by simp [x]
    have heval : C'.eval (y ++ y.map (fun b => !b)) = C.eval (x ++ x.map (fun b => !b)) := by
      unfold Circuit.eval Circuit.wires
      apply wires_fold_eq n C.gates 0 (x ++ x.map fun b => !b) (y ++ y.map fun b => !b)
      · simp [hxlen]; omega
      · simp [hy]; omega
      · intro w
        by_cases h1 : w < n.choose 2
        · have hn2 : 2 ≤ n := by
            by_contra hlt
            have := Nat.choose_eq_zero_of_lt (n := n) (k := 2) (by omega)
            omega
          have hrm : remap n w = srcI n w := by unfold remap; rw [if_pos h1]
          have hs : srcI n w < n - 1 := srcI_lt hn2
          rw [hrm, getD_append_of_lt y _ _ _ (by omega), getD_append_of_lt x _ _ _ (by omega)]
          simp [x, List.getD, h1]
        · by_cases h2 : w < 2 * n.choose 2
          · have hn2 : 2 ≤ n := by
              by_contra hlt
              have := Nat.choose_eq_zero_of_lt (n := n) (k := 2) (by omega)
              omega
            have hrm : remap n w = (n - 1) + srcI n (w - n.choose 2) := by
              unfold remap; rw [if_neg h1, if_pos h2]
            have hs : srcI n (w - n.choose 2) < n - 1 := srcI_lt hn2
            rw [hrm, getD_append_of_le y _ _ _ (by omega), getD_append_of_le x _ _ _ (by omega)]
            have hsubY : n - 1 + srcI n (w - n.choose 2) - y.length = srcI n (w - n.choose 2) := by omega
            rw [hsubY, hxlen]
            have hlt1 : srcI n (w - n.choose 2) < y.length := by omega
            have hlt2 : w - n.choose 2 < x.length := by omega
            simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt1,
              List.getElem?_eq_getElem hlt2, Option.map_some, Option.getD_some]
            simp [x, List.getD, hlt1]
          · have hrm : remap n w = 2 * (n - 1) + (w - 2 * n.choose 2) := by
              unfold remap; rw [if_neg h1, if_neg h2]
            rw [hrm, getD_of_ge (y ++ y.map fun b => !b) _ _ (by simp [hy]; omega),
              getD_of_ge (x ++ x.map fun b => !b) _ _ (by simp [hxlen]; omega)]
    rw [heval, hdec x hxlen]
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < n - 1 ∧ y.getD (i : ℕ) false = true)
    have hAcard : A.card = y.count true := card_active_eq_count y hy
    constructor
    · rintro ⟨S, hScard, hSclq⟩
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let mx := S.max' hSne
      have hmx : mx ∈ S := Finset.max'_mem S hSne
      let T := S.erase mx
      have hTcard : T.card = k - 1 := by
        rw [Finset.card_erase_of_mem hmx, hScard]
      have hTA : T ⊆ A := by
        intro i hi
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hine : i ≠ mx := Finset.ne_of_mem_erase hi
        have hle : i ≤ mx := Finset.le_max' S i hiS
        have hlt : (i : ℕ) < (mx : ℕ) := lt_of_le_of_ne hle (fun h => hine (Fin.ext h))
        have hxget := hSclq i hiS mx hmx hlt
        have hpair : (mx : ℕ) * ((mx : ℕ) - 1) / 2 + (i : ℕ) < n.choose 2 :=
          pair_lt_choose hlt mx.isLt
        have hxval : x.getD ((mx : ℕ) * ((mx : ℕ) - 1) / 2 + (i : ℕ)) false = y.getD (i : ℕ) false := by
          simp only [x, List.getD, List.getElem?_ofFn, dif_pos hpair, Option.getD_some]
          rw [srcI_pair hlt mx.isLt]
        rw [hxval] at hxget
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, hxget⟩
      have := Finset.card_le_card hTA
      omega
    · intro hcnt
      rw [← hAcard] at hcnt
      obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq hcnt
      let last : Fin n := ⟨n - 1, by omega⟩
      have hnotmem : last ∉ T := by
        intro hmem
        have := (Finset.mem_filter.mp (hTA hmem)).2.1
        simp [last] at this
      refine ⟨insert last T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnotmem, hTcard]; omega
      · intro i hi j hj hij
        have hpair : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < n.choose 2 :=
          pair_lt_choose hij j.isLt
        have hxval : x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = y.getD (i : ℕ) false := by
          simp only [x, List.getD, List.getElem?_ofFn, dif_pos hpair, Option.getD_some]
          rw [srcI_pair hij j.isLt]
        rw [hxval]
        have hine : i ≠ last := by
          intro h
          have : (i : ℕ) = n - 1 := by simp [h, last]
          omega
        have hiT : i ∈ T := by
          rcases Finset.mem_insert.mp hi with rfl | h
          · exact absurd rfl hine
          · exact h
        exact (Finset.mem_filter.mp (hTA hiT)).2.2
  have hres := hThr d (n - 1) (k - 1) C' hd hops' hdep' hdec'
  rw [hsize] at hres
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rwa [hsub] at hres
