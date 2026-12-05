import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24954_aux

private def Cyc (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun c : Fin n → Fin 3 =>
    ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v

private def Path (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun c : Fin n → Fin 3 =>
    ∀ i : Fin n, ∀ hi : i.val + 1 < n, c i ≠ c ⟨i.val + 1, hi⟩

private def extPath {n : ℕ} (c : Fin (n + 1) → Fin 3) (x : Fin 3) : Fin (n + 2) → Fin 3 :=
  fun u => if h : u.val < n + 1 then c ⟨u.val, h⟩ else x

private lemma card_path : ∀ n : ℕ, 1 ≤ n → (Path n).card = 3 * 2 ^ (n - 1)
  | 0, hn => by omega
  | 1, _ => by
    have h : Path 1 = Finset.univ := by
      ext c
      simp only [Path, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i hi; omega
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  | n + 2, _ => by
    have ih := card_path (n + 1) (by omega)
    have hbij : Path (n + 2) =
        (Path (n + 1)).biUnion fun c => (Finset.univ.erase (c ⟨n, by omega⟩)).image (extPath c) := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Path, Finset.mem_filter, true_and]
      constructor
      · intro hf
        refine ⟨fun u => f ⟨u.val, by omega⟩, ?_, f ⟨n + 1, by omega⟩, ?_, ?_⟩
        · intro i hi
          exact hf ⟨i.val, by omega⟩ (by dsimp; omega)
        · exact Ne.symm (hf ⟨n, by omega⟩ (by dsimp; omega))
        · funext u
          unfold extPath
          by_cases hu : u.val < n + 1
          · simp [hu]
          · have hult := u.isLt
            have hueq : u = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [hu, hueq]
      · rintro ⟨c, hc, x, hx, rfl⟩ i hi
        unfold extPath
        by_cases hi1 : i.val + 1 < n + 1
        · have hi0 : i.val < n + 1 := by omega
          simp only [hi0, hi1, dite_true]
          exact hc ⟨i.val, hi0⟩ hi1
        · have hieq : i.val = n := by omega
          have hi0 : i.val < n + 1 := by omega
          simp only [hi0, hi1, dite_true, dite_false]
          have hfin : (⟨i.val, hi0⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hieq
          rw [hfin]
          exact Ne.symm hx
    rw [hbij, Finset.card_biUnion]
    · have hinner : ∀ c ∈ Path (n + 1),
          ((Finset.univ.erase (c ⟨n, by omega⟩)).image (extPath c)).card = 2 := by
        intro c _
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        · intro x y hxy
          have h := congrFun hxy ⟨n + 1, by omega⟩
          simpa [extPath] using h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, ih]
      have hpow : 2 ^ (n + 2 - 1) = 2 ^ (n + 1 - 1) * 2 := by
        rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]
      rw [hpow]; ring
    · intro c1 _ c2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Finset.mem_image] at hf1 hf2
      rcases hf1 with ⟨x1, _, rfl⟩
      rcases hf2 with ⟨x2, _, heq⟩
      apply hne
      funext u
      have h := congrFun heq ⟨u.val, by omega⟩
      simpa [extPath, u.isLt] using h.symm

private lemma path_split (n : ℕ) (hn : 1 ≤ n) :
    (Path (n + 1)).card = (Cyc (n + 1)).card + (Cyc n).card := by
  let p : (Fin (n + 1) → Fin 3) → Prop := fun c => c ⟨0, by omega⟩ ≠ c ⟨n, by omega⟩
  have hpart : ((Path (n + 1)).filter p).card + ((Path (n + 1)).filter (fun c => ¬ p c)).card =
      (Path (n + 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have h1 : (Path (n + 1)).filter p = Cyc (n + 1) := by
    ext c
    simp only [Finset.mem_filter, Path, Cyc, Finset.mem_univ, true_and, p]
    constructor
    · rintro ⟨hpath, h0n⟩ u v huv
      by_cases hu : u.val < n
      · have hmod : (u.val + 1) % (n + 1) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hv : v = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hv]
        exact hpath u (by omega)
      · have hult := u.isLt
        have hueq : u = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
        have hmod : (u.val + 1) % (n + 1) = 0 := by rw [show u.val = n by omega, Nat.mod_self]
        have hveq : v = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hueq, hveq]
        exact Ne.symm h0n
    · intro hcyc
      refine ⟨?_, ?_⟩
      · intro i hi
        exact hcyc i ⟨i.val + 1, hi⟩ (by simp [Nat.mod_eq_of_lt hi])
      · exact Ne.symm (hcyc ⟨n, by omega⟩ ⟨0, by omega⟩ (by simp))
  have h2 : ((Path (n + 1)).filter (fun c => ¬ p c)).card = (Cyc n).card := by
    apply Finset.card_bij (fun c _ => fun u : Fin n => c ⟨u.val, by omega⟩)
    · intro c hc
      simp only [Finset.mem_filter, Path, Cyc, Finset.mem_univ, true_and, p, not_not] at hc ⊢
      rcases hc with ⟨hpath, h0n⟩
      intro u v huv
      by_cases hu : u.val + 1 < n
      · have hmod : (u.val + 1) % n = u.val + 1 := Nat.mod_eq_of_lt hu
        have hv : v.val = u.val + 1 := by omega
        have hstep := hpath ⟨u.val, by omega⟩ (by dsimp; omega)
        have hvfin : (⟨v.val, by omega⟩ : Fin (n + 1)) = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hvfin]
        exact hstep
      · have hult := u.isLt
        have hueq : u.val = n - 1 := by omega
        have hmod : (u.val + 1) % n = 0 := by rw [show u.val + 1 = n by omega, Nat.mod_self]
        have hv : v.val = 0 := by omega
        have hstep := hpath ⟨n - 1, by omega⟩ (by dsimp; omega)
        have h1' : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1', ← h0n] at hstep
        have hufin : (⟨u.val, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hvfin : (⟨v.val, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hufin, hvfin]
        exact hstep
    · intro c1 hc1 c2 hc2 heq
      simp only [Finset.mem_filter, p, not_not] at hc1 hc2
      funext u
      by_cases hu : u.val < n
      · exact congrFun heq ⟨u.val, hu⟩
      · have hult := u.isLt
        have hueq : u = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hueq, ← hc1.2, ← hc2.2]
        exact congrFun heq ⟨0, hn⟩
    · intro d hd
      simp only [Cyc, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      let c : Fin (n + 1) → Fin 3 := fun u => if h : u.val < n then d ⟨u.val, h⟩ else d ⟨0, hn⟩
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Path, Finset.mem_univ, true_and, p, not_not]
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases hi1 : i.val + 1 < n
          · have hi0 : i.val < n := by omega
            simp only [c, hi0, hi1, dite_true]
            exact hd ⟨i.val, hi0⟩ ⟨i.val + 1, hi1⟩ (by simp [Nat.mod_eq_of_lt hi1])
          · have hieq : i.val = n - 1 := by omega
            have hi0 : i.val < n := by omega
            simp only [c, hi0, hi1, dite_true, dite_false]
            exact hd ⟨i.val, hi0⟩ ⟨0, hn⟩ (by simp [show i.val + 1 = n by omega])
        · simp only [c]; split_ifs <;> first | rfl | omega
      · funext u
        simp [c, u.isLt]
  rw [← hpart, h1, h2]

lemma main_proof :
∀ n : ℕ, 1 ≤ n →
  ((Finset.univ.filter fun c : Fin n → Fin 3 =>
      ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card : ℤ) = 2 ^ n + 2 * (-1) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hemp : Cyc 1 = ∅ := by
        ext c
        simp only [Cyc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_forall]
        exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by simp, fun h => h rfl⟩
      change ((Cyc 1).card : ℤ) = 2 ^ 1 + 2 * (-1) ^ 1
      rw [hemp, Finset.card_empty]
      norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih : ((Cyc (m + 1)).card : ℤ) = 2 ^ (m + 1) + 2 * (-1) ^ (m + 1) := ih hm
      have hsp := path_split (m + 1) hm
      have hpc := card_path (m + 2) (by omega)
      have hsum : ((Cyc (m + 2)).card : ℤ) + ((Cyc (m + 1)).card : ℤ) = 3 * 2 ^ (m + 1) := by
        have hnat : (Cyc (m + 2)).card + (Cyc (m + 1)).card = 3 * 2 ^ (m + 1) := by
          rw [← hsp, hpc]
          simp
        exact_mod_cast hnat
      change ((Cyc (m + 2)).card : ℤ) = 2 ^ (m + 2) + 2 * (-1) ^ (m + 2)
      rw [show (2 : ℤ) ^ (m + 2) = 2 ^ (m + 1) * 2 from pow_succ 2 (m + 1),
          show (-1 : ℤ) ^ (m + 2) = (-1) ^ (m + 1) * (-1) from pow_succ (-1) (m + 1)]
      linarith


end PEqualNP.Outside.L_lib_24954_aux

theorem PEqualNP.Outside.L_lib_24954 :
∀ n : ℕ, 1 ≤ n →
  ((Finset.univ.filter fun c : Fin n → Fin 3 =>
      ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card : ℤ) = 2 ^ n + 2 * (-1) ^ n :=
  PEqualNP.Outside.L_lib_24954_aux.main_proof
