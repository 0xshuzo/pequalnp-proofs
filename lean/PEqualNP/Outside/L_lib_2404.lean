import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2404

open PEqualNP.CircuitLowerBounds

def dg : Gate := ⟨GateOp.or, []⟩

def W (gs : List Gate) (inp : List Bool) : ℕ → List Bool
  | 0 => inp
  | k + 1 => W gs inp k ++
      [(gs.getD k dg).op.eval ((gs.getD k dg).inputs.map fun i => (W gs inp k).getD i false)]

theorem W_length (gs : List Gate) (inp : List Bool) : ∀ k, (W gs inp k).length = inp.length + k
  | 0 => rfl
  | k + 1 => by
    show (W gs inp k ++ [_]).length = _
    rw [List.length_append, W_length gs inp k]
    rfl

theorem take_succ' (gs : List Gate) :
    ∀ k, k < gs.length → gs.take (k + 1) = gs.take k ++ [gs.getD k dg] := by
  induction gs with
  | nil =>
    intro k hk
    simp at hk
  | cons g gs ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      have h := ih k (by simpa using hk)
      simp [h]

theorem W_eq (gs : List Gate) (inp : List Bool) : ∀ k, k ≤ gs.length →
    W gs inp k = (gs.take k).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) inp
  | 0, _ => by simp [W]
  | k + 1, hk => by
    rw [take_succ' gs k hk, List.foldl_append, ← W_eq gs inp k (Nat.le_of_succ_le hk)]
    rfl

theorem eval_eq (C : Circuit) (inp : List Bool) :
    C.eval inp = (W C.gates inp C.gates.length).getD C.output false := by
  rw [W_eq C.gates inp _ le_rfl, List.take_length]
  rfl

theorem W_get_lt (gs : List Gate) (inp : List Bool) (k w : ℕ) (hw : w < inp.length + k) :
    (W gs inp (k + 1)).getD w false = (W gs inp k).getD w false := by
  show (W gs inp k ++ [_]).getD w false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [W_length]; exact hw),
    ← List.getD_eq_getElem?_getD]

theorem W_get_eq (gs : List Gate) (inp : List Bool) (k : ℕ) :
    (W gs inp (k + 1)).getD (inp.length + k) false =
      (gs.getD k dg).op.eval ((gs.getD k dg).inputs.map fun i => (W gs inp k).getD i false) := by
  show (W gs inp k ++ [_]).getD (inp.length + k) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_get_ge (gs : List Gate) (inp : List Bool) (k w : ℕ) (hw : inp.length + k ≤ w) :
    (W gs inp k).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hw)]
  rfl

theorem getD_mem (gs : List Gate) (k : ℕ) (hk : k < gs.length) : gs.getD k dg ∈ gs := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem W_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (inp inp' : List Bool) (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) :
    ∀ k, k ≤ gs.length →
      ∀ w, (W gs inp k).getD w false = true → (W gs inp' k).getD w false = true := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    exact hm w hw
  | succ k ih =>
    intro hk w hw
    have ihk := ih (Nat.le_of_succ_le hk)
    rcases Nat.lt_trichotomy w (inp.length + k) with hlt | heq | hgt
    · rw [W_get_lt gs inp k w hlt] at hw
      rw [W_get_lt gs inp' k w (by omega)]
      exact ihk w hw
    · subst heq
      rw [W_get_eq] at hw
      have e2 := W_get_eq gs inp' k
      rw [← hl] at e2
      rw [e2]
      rcases hAO _ (getD_mem gs k hk) with hop | hop
      · rw [hop] at hw ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at hw ⊢
        intro c hc
        exact ihk c (hw c hc)
      · rw [hop] at hw ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at hw ⊢
        obtain ⟨c, hc, hv⟩ := hw
        exact ⟨c, hc, ihk c hv⟩
    · rw [W_get_ge gs inp (k + 1) w (by omega)] at hw
      exact absurd hw (by simp)

theorem ofFn_get_lt {n : ℕ} (a : Fin n → Bool) (Q : List Bool) (w : ℕ) (hw : w < n) :
    (List.ofFn a ++ Q).getD w false = a ⟨w, hw⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hw)]
  simp [hw]

theorem ofFn_get_ge {n : ℕ} (a : Fin n → Bool) (Q : List Bool) (w : ℕ) (hw : n ≤ w) :
    (List.ofFn a ++ Q).getD w false = Q.getD (w - n) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hw),
    List.getD_eq_getElem?_getD]
  simp

theorem inp_mono {n : ℕ} (a a' : Fin n → Bool) (Q : List Bool)
    (h : ∀ u, a u = true → a' u = true) :
    ∀ w, (List.ofFn a ++ Q).getD w false = true → (List.ofFn a' ++ Q).getD w false = true := by
  intro w hw
  by_cases hlt : w < n
  · rw [ofFn_get_lt a' Q w hlt]
    rw [ofFn_get_lt a Q w hlt] at hw
    exact h _ hw
  · rw [ofFn_get_ge a' Q w (by omega)]
    rw [ofFn_get_ge a Q w (by omega)] at hw
    exact hw

theorem wires_eq (C : Circuit) (inp : List Bool) :
    C.wires inp = W C.gates inp C.gates.length := by
  rw [W_eq C.gates inp _ le_rfl, List.take_length]
  rfl

theorem mono2_AO (C : Circuit) (h : PEqualNP.MetaComplexity.Monotone2 C) :
    ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  have h1 := (h g hg).1
  simpa using h1

theorem wires_mono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (inp inp' : List Bool)
    (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) (w : ℕ) :
    (C.wires inp).getD w false = true → (C.wires inp').getD w false = true := by
  rw [wires_eq, wires_eq]
  exact W_mono C.gates (mono2_AO C hC) inp inp' hl hm _ le_rfl w

theorem eval_mono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (inp inp' : List Bool)
    (hl : inp.length = inp'.length)
    (hm : ∀ w, inp.getD w false = true → inp'.getD w false = true) :
    C.eval inp = true → C.eval inp' = true := by
  rw [eval_eq, eval_eq]
  exact W_mono C.gates (mono2_AO C hC) inp inp' hl hm _ le_rfl _

theorem ofFn_getD {b : ℕ} (a : Fin b → Bool) (w : ℕ) :
    (List.ofFn a).getD w false = if h : w < b then a ⟨w, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : w < b <;> simp [h]

theorem suf_mono (P : List Bool) {b : ℕ} (a a' : Fin b → Bool)
    (h : ∀ u, a u = true → a' u = true) :
    ∀ w, (P ++ List.ofFn a).getD w false = true → (P ++ List.ofFn a').getD w false = true := by
  intro w hw
  rw [List.getD_eq_getElem?_getD] at hw ⊢
  by_cases hlt : w < P.length
  · rw [List.getElem?_append_left hlt] at hw ⊢
    exact hw
  · rw [List.getElem?_append_right (by omega)] at hw ⊢
    rw [← List.getD_eq_getElem?_getD, ofFn_getD] at hw ⊢
    by_cases h2 : w - P.length < b
    · rw [dif_pos h2] at hw ⊢
      exact h _ hw
    · rw [dif_neg h2] at hw
      exact absurd hw (by simp)

def ext (r d : ℕ) (u : Fin r → ZMod 2) : Fin d → ZMod 2 :=
  fun t => if h : t.val < r then u ⟨t.val, h⟩ else 0

theorem ext_at (r d : ℕ) (hrd : r ≤ d) (u : Fin r → ZMod 2) (s : Fin r) :
    ext r d u (Fin.castLE hrd s) = u s := by
  have h : (Fin.castLE hrd s).val < r := s.isLt
  show (if h : (Fin.castLE hrd s).val < r then u ⟨(Fin.castLE hrd s).val, h⟩ else 0) = u s
  rw [dif_pos h]
  rfl

theorem dot_single (d : ℕ) (k : Fin d) (y : Fin d → ZMod 2) :
    ∑ t : Fin d, (Pi.single k 1 : Fin d → ZMod 2) t * y t = y k := by
  simp [Pi.single_apply]

theorem dot_single2 (d : ℕ) (k l : Fin d) (y : Fin d → ZMod 2) :
    ∑ t : Fin d, (Pi.single k 1 + Pi.single l 1 : Fin d → ZMod 2) t * y t = y k + y l := by
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem single_low (r d : ℕ) (k : Fin d) (hk : k.val < r) (t : Fin d) (ht : r ≤ t.val) :
    (Pi.single k 1 : Fin d → ZMod 2) t = 0 := by
  rw [Pi.single_apply, if_neg]
  intro h
  rw [h] at ht
  omega

theorem z2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem exists_ne_zero {r : ℕ} (u : Fin r → ZMod 2) (hu : u ≠ 0) : ∃ s, u s = 1 := by
  by_contra hno
  apply hu
  funext s
  rcases z2_cases (u s) with h | h
  · exact h
  · exact absurd ⟨s, h⟩ hno

theorem sep_vec (r d : ℕ) (hrd : r ≤ d) (u u' : Fin r → ZMod 2) (hu : u ≠ 0) (hne : u ≠ u') :
    ∃ a : Fin d → ZMod 2, (∀ t : Fin d, r ≤ t.val → a t = 0) ∧
      (∑ t : Fin d, a t * ext r d u t) = 1 ∧ (∑ t : Fin d, a t * ext r d u' t) ≠ 1 := by
  by_cases hex : ∃ s : Fin r, u s = 1 ∧ u' s = 0
  · obtain ⟨s, h1, h2⟩ := hex
    refine ⟨Pi.single (Fin.castLE hrd s) 1, fun t ht => single_low r d _ s.isLt t ht, ?_, ?_⟩
    · rw [dot_single, ext_at, h1]
    · rw [dot_single, ext_at, h2]
      decide
  · have hall : ∀ s, u s = 1 → u' s = 1 := by
      intro s hs
      rcases z2_cases (u' s) with h | h
      · exact absurd ⟨s, hs, h⟩ hex
      · exact h
    obtain ⟨s, hs1⟩ := exists_ne_zero u hu
    obtain ⟨t, ht⟩ : ∃ t, u t ≠ u' t := by
      by_contra hno
      apply hne
      funext t
      by_contra ht
      exact hno ⟨t, ht⟩
    have ht0 : u t = 0 := by
      rcases z2_cases (u t) with h | h
      · exact h
      · exact absurd (h.trans (hall t h).symm) ht
    have ht1 : u' t = 1 := by
      rcases z2_cases (u' t) with h | h
      · exact absurd (ht0.trans h.symm) ht
      · exact h
    refine ⟨Pi.single (Fin.castLE hrd s) 1 + Pi.single (Fin.castLE hrd t) 1, ?_, ?_, ?_⟩
    · intro t' ht'
      rw [Pi.add_apply, single_low r d _ s.isLt t' ht', single_low r d _ t.isLt t' ht', add_zero]
    · rw [dot_single2, ext_at, ext_at, hs1, ht0, add_zero]
    · rw [dot_single2, ext_at, ext_at, hall s hs1, ht1]
      decide

theorem card_nonzero (r : ℕ) :
    (Finset.univ.filter (fun u : Fin r → ZMod 2 => u ≠ 0)).card = 2 ^ r - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [ZMod.card]

theorem nec_abs {β : Type} [DecidableEq β] (d r e : ℕ) (hrd : r ≤ d)
    (v : Fin (2^d) ≃ (Fin d → ZMod 2))
    (hi : Fin (2^d) → Fin (2^d) → Finset β) (hc : Fin (2^d) → Finset β)
    (Mz : Fin (2^d) → Finset β → Bool)
    (hsub : ∀ i j, hi i j ⊆ hc j)
    (heq : ∀ i, (∀ t : Fin d, r ≤ t.val → v i t = 0) → ∀ j, hi i j = hc j)
    (hmono : ∀ i z z', z ⊆ z' → Mz i z = true → Mz i z' = true)
    (hcorr : ∀ i j z, z ⊆ hi i j → (hi i j \ z).card ≤ e →
      (Mz i z = true ↔ (∑ t : Fin d, v i t * v j t) = 1)) :
    ∃ F : Finset (Finset β),
      (F.card = 2^r-1 ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card) ∧
      (r = d ∨ ∃ Z : Finset β, e < Z.card ∧ ∀ x ∈ F, e < (x \ Z).card) := by
  obtain ⟨S, hS, hSmem⟩ : ∃ S : Finset (Fin r → ZMod 2), S.card = 2 ^ r - 1 ∧ ∀ u, u ∈ S ↔ u ≠ 0 :=
    ⟨_, card_nonzero r, fun u => by simp⟩
  have sep : ∀ i j j', (∀ t : Fin d, r ≤ t.val → v i t = 0) →
      (∑ t : Fin d, v i t * v j t) = 1 → (∑ t : Fin d, v i t * v j' t) ≠ 1 →
      e < (hc j \ hc j').card := by
    intro i j j' hlow h1 h0
    by_contra hle
    have hle' : (hc j \ hc j').card ≤ e := Nat.le_of_not_lt hle
    have e1 := heq i hlow j
    have e2 := heq i hlow j'
    have hz : (hc j).filter (fun h => h ∈ hc j') ⊆ hi i j := by
      rw [e1]
      exact Finset.filter_subset _ _
    have t1 : Mz i ((hc j).filter (fun h => h ∈ hc j')) = true := by
      refine (hcorr i j _ hz (le_trans (Finset.card_le_card ?_) hle')).mpr h1
      intro h hh
      rw [e1] at hh
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hh ⊢
      exact ⟨hh.1, hh.2 hh.1⟩
    have t2 := hmono i _ (hc j') (fun h hh => (Finset.mem_filter.mp hh).2) t1
    have hz' : hc j' ⊆ hi i j' := fun h hh => by
      rw [e2]
      exact hh
    have t3 := (hcorr i j' _ hz'
      (by rw [e2, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _)).mp t2
    exact h0 t3
  have big : ∀ i j j0, (∑ t : Fin d, v i t * v j t) = 1 → (∑ t : Fin d, v i t * v j0 t) ≠ 1 →
      e < (hc j).card := by
    intro i j j0 h1 h0
    by_contra hle
    have hle' : (hi i j).card ≤ e :=
      le_trans (Finset.card_le_card (hsub i j)) (Nat.le_of_not_lt hle)
    have t1 := (hcorr i j ∅ (Finset.empty_subset _)
      (by rw [Finset.sdiff_empty]; exact hle')).mpr h1
    have t2 := hmono i ∅ (hi i j0) (Finset.empty_subset _) t1
    have t3 := (hcorr i j0 _ (Finset.Subset.refl _)
      (by rw [Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _)).mp t2
    exact h0 t3
  have sep' : ∀ a x x' : Fin d → ZMod 2, (∀ t : Fin d, r ≤ t.val → a t = 0) →
      (∑ t : Fin d, a t * x t) = 1 → (∑ t : Fin d, a t * x' t) ≠ 1 →
      e < (hc (v.symm x) \ hc (v.symm x')).card := by
    intro a x x' hlow h1 h0
    have h := sep (v.symm a) (v.symm x) (v.symm x')
    simp only [Equiv.apply_symm_apply] at h
    exact h hlow h1 h0
  have big' : ∀ a x x0 : Fin d → ZMod 2,
      (∑ t : Fin d, a t * x t) = 1 → (∑ t : Fin d, a t * x0 t) ≠ 1 →
      e < (hc (v.symm x)).card := by
    intro a x x0 h1 h0
    have h := big (v.symm a) (v.symm x) (v.symm x0)
    simp only [Equiv.apply_symm_apply] at h
    exact h h1 h0
  have pair : ∀ u u' : Fin r → ZMod 2, u ≠ 0 → u ≠ u' →
      e < (hc (v.symm (ext r d u)) \ hc (v.symm (ext r d u'))).card := by
    intro u u' hu hne
    obtain ⟨a, hlow, h1, h0⟩ := sep_vec r d hrd u u' hu hne
    exact sep' a _ _ hlow h1 h0
  have inj : Set.InjOn (fun u : Fin r → ZMod 2 => hc (v.symm (ext r d u))) (S : Set (Fin r → ZMod 2)) := by
    intro u hu u' hu' huu
    by_contra hne
    have h1 := pair u u' ((hSmem u).mp (Finset.mem_coe.mp hu)) hne
    have huu' : hc (v.symm (ext r d u)) = hc (v.symm (ext r d u')) := huu
    rw [huu', Finset.sdiff_self, Finset.card_empty] at h1
    omega
  refine ⟨S.image (fun u : Fin r → ZMod 2 => hc (v.symm (ext r d u))), ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn inj, hS]
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hy
    exact pair u u' ((hSmem u).mp hu) (fun h => hxy (by rw [h]))
  · by_cases hd : r = d
    · exact Or.inl hd
    · right
      have hlt : r < d := lt_of_le_of_ne hrd hd
      refine ⟨hc (v.symm (Pi.single (⟨r, hlt⟩ : Fin d) 1)), ?_, ?_⟩
      · refine big' (Pi.single (⟨r, hlt⟩ : Fin d) 1) (Pi.single (⟨r, hlt⟩ : Fin d) 1) 0 ?_ ?_
        · rw [dot_single, Pi.single_eq_same]
        · rw [dot_single]
          show (0 : ZMod 2) ≠ 1
          decide
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s, hs1⟩ := exists_ne_zero u ((hSmem u).mp hu)
        refine sep' (Pi.single (Fin.castLE hrd s) 1) (ext r d u)
          (Pi.single (⟨r, hlt⟩ : Fin d) 1) (fun t ht => single_low r d _ s.isLt t ht) ?_ ?_
        · rw [dot_single, ext_at, hs1]
        · rw [dot_single, Pi.single_apply, if_neg]
          · decide
          · intro h
            have h2 : s.val = r := congrArg Fin.val h
            have h3 := s.isLt
            omega

theorem nec : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d r e : ℕ), 2 ≤ r → r ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    let R := Finset.univ.filter (fun i : Fin n => ∃ t : Fin d, r ≤ t.val ∧ v i t ≠ 0)
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i R ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ e →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    ∀ b, let W := Finset (Fin b)
         let code := fun (F : Finset W) => F.card = 2^r-1 ∧
           ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card
         let guard := fun (F : Finset W) => ∃ Z : W, e < Z.card ∧ ∀ x ∈ F, e < (x \ Z).card
         (fits b → ∃ F, code F ∧ (r = d ∨ guard F))
  ) := by
  intro d r e hr hrd n m v A R lit _ b W code guard hf
  obtain ⟨H, M, tap, hH, hM, hRH, hRM, htap, hout, hcorr⟩ := hf
  have hl0 : ∀ j : Fin m, lit m j (∅ : Finset (Fin m)) = List.ofFn (fun _ : Fin m => false) := by
    intro j
    show List.ofFn _ = List.ofFn _
    congr 1
    funext j'
    rw [decide_eq_false_iff_not]
    exact fun hh => absurd hh.2 (Finset.notMem_empty _)
  have hlR : ∀ i : Fin n, (∀ t : Fin d, r ≤ t.val → v i t = 0) →
      lit n i R = List.ofFn (fun _ : Fin n => false) := by
    intro i hlow
    show List.ofFn _ = List.ofFn _
    congr 1
    funext j'
    rw [decide_eq_false_iff_not]
    rintro ⟨hij, hj⟩
    rw [← hij] at hj
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨t, ht, hne⟩ := hj
    exact hne (hlow t ht)
  refine @nec_abs (Fin b) (fun x y => Classical.propDecidable (x = y)) d r e hrd v
    (fun i j => @Finset.filter (Fin b) (fun h =>
      (H.wires (lit n i R ++ lit m j Finset.univ)).getD (tap h) false = false)
      (fun h => Classical.propDecidable _) Finset.univ)
    (fun j => @Finset.filter (Fin b) (fun h =>
      (H.wires (List.ofFn (fun _ : Fin n => false) ++ lit m j Finset.univ)).getD (tap h) false
        = false) (fun h => Classical.propDecidable _) Finset.univ)
    (fun i z => M.eval ((lit n i Finset.univ ++ List.ofFn (fun _ : Fin m => false)) ++
      List.ofFn (fun h : Fin b => @decide (h ∈ z) (Classical.propDecidable _))))
    ?_ ?_ ?_ ?_
  · intro i j h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    by_contra hne
    have ht : (H.wires (List.ofFn (fun _ : Fin n => false) ++ lit m j Finset.univ)).getD
        (tap h) false = true := by
      simpa using hne
    have h2 : (H.wires (lit n i R ++ lit m j Finset.univ)).getD (tap h) false = true :=
      wires_mono H hH _ _ (by simp [lit])
        (inp_mono (fun _ : Fin n => false) _ _ (fun u hu => absurd hu (by simp))) (tap h) ht
    rw [hh] at h2
    exact absurd h2 (by simp)
  · intro i hlow j
    beta_reduce
    rw [hlR i hlow]
  · intro i z z' hzz h1
    have hm := suf_mono (lit n i Finset.univ ++ List.ofFn (fun _ : Fin m => false))
      (fun h : Fin b => @decide (h ∈ z) (Classical.propDecidable _))
      (fun h : Fin b => @decide (h ∈ z') (Classical.propDecidable _))
      (fun u hu => by
        simp only [decide_eq_true_eq] at hu ⊢
        exact hzz hu)
    exact eval_mono M hM _ _ (by simp) hm h1
  · intro i j z hz hcd
    have h := hcorr i j z hz hcd
    rw [hl0] at h
    show M.eval _ = true ↔ _
    rw [h]
    simp only [A, decide_eq_true_eq]

theorem gd1 {β : Type} [DecidableEq β] (e : ℕ) (F : Finset (Finset β))
    (hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card)
    (x0 : Finset β) (hx0 : x0 ∈ F) (hbig : 2*e+2 ≤ x0.card) :
    ∃ Z : Finset β, e < Z.card ∧ ∀ x ∈ F, e < (x \ Z).card := by
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq (show e + 1 ≤ x0.card by omega)
  refine ⟨Z, by omega, fun x hx => ?_⟩
  by_cases hxx : x = x0
  · have h1 := Finset.card_sdiff_add_card_eq_card hZsub
    rw [hxx]
    omega
  · exact lt_of_lt_of_le (hpair x hx x0 hx0 hxx)
      (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hZsub))

theorem gd2 {β : Type} [Fintype β] [DecidableEq β] (e r : ℕ) (hr : 2 ≤ r)
    (hb : 4*e+3 ≤ Fintype.card β) (F : Finset (Finset β)) (hcard : F.card = 2^r-1)
    (hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card) :
    ∃ F' : Finset (Finset β),
      (F'.card = 2^r-1 ∧ ∀ x ∈ F', ∀ y ∈ F', x ≠ y → e < (x \ y).card) ∧
      ∃ Z : Finset β, e < Z.card ∧ ∀ x ∈ F', e < (x \ Z).card := by
  by_cases hex : ∃ x0 ∈ F, 2*e+2 ≤ x0.card
  · obtain ⟨x0, hx0, hbig⟩ := hex
    exact ⟨F, ⟨hcard, hpair⟩, gd1 e F hpair x0 hx0 hbig⟩
  · have hsmall : ∀ x ∈ F, x.card ≤ 2*e+1 := by
      intro x hx
      by_contra h
      exact hex ⟨x, hx, by omega⟩
    have h4 : 4 ≤ 2 ^ r :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have hne : F.Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    obtain ⟨x1, hx1⟩ := hne
    have hpair' : ∀ x ∈ F.image (fun x : Finset β => xᶜ),
        ∀ y ∈ F.image (fun x : Finset β => xᶜ), x ≠ y → e < (x \ y).card := by
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      have hne' : y' ≠ x' := fun h => hxy (by rw [h])
      refine lt_of_lt_of_le (hpair y' hy' x' hx' hne') (Finset.card_le_card ?_)
      intro h hh
      simp only [Finset.mem_sdiff, Finset.mem_compl, not_not] at hh ⊢
      exact ⟨hh.2, hh.1⟩
    refine ⟨F.image (fun x : Finset β => xᶜ), ⟨?_, hpair'⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ compl_injective]
      exact hcard
    · refine gd1 e _ hpair' (x1ᶜ) (Finset.mem_image_of_mem _ hx1) ?_
      have h1 := hsmall x1 hx1
      rw [Finset.card_compl]
      omega

theorem gd : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d r e : ℕ), 2 ≤ r → r ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    let R := Finset.univ.filter (fun i : Fin n => ∃ t : Fin d, r ≤ t.val ∧ v i t ≠ 0)
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i R ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ e →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    ∀ b, let W := Finset (Fin b)
         let code := fun (F : Finset W) => F.card = 2^r-1 ∧
           ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card
         let guard := fun (F : Finset W) => ∃ Z : W, e < Z.card ∧ ∀ x ∈ F, e < (x \ Z).card
         (4*e+3 ≤ b → (∃ F, code F) → ∃ F, code F ∧ guard F)
  ) := by
  intro d r e hr hrd n m v A R lit fits b W code guard hb hF
  obtain ⟨F, hcard, hpair⟩ := hF
  exact @gd2 (Fin b) _ (fun x y => Classical.propDecidable (x = y)) e r hr
    (by rw [Fintype.card_fin]; exact hb) F hcard hpair

def s_step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def s_wl (gs : List Gate) (x : List Bool) : List Bool := gs.foldl s_step x

theorem s_fold_len : ∀ (ext : List Gate) (ws : List Bool),
    (ext.foldl s_step ws).length = ws.length + ext.length := by
  intro ext
  induction ext with
  | nil =>
    intro ws
    simp
  | cons g ext ih =>
    intro ws
    rw [List.foldl_cons, ih]
    simp [s_step]
    omega

theorem s_fold_get : ∀ (ext : List Gate) (ws : List Bool) (w : ℕ), w < ws.length →
    (ext.foldl s_step ws).getD w false = ws.getD w false := by
  intro ext
  induction ext with
  | nil =>
    intro ws w _
    rfl
  | cons g ext ih =>
    intro ws w hw
    rw [List.foldl_cons, ih (s_step ws g) w (by simp [s_step]; omega)]
    unfold s_step
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hw, ← List.getD_eq_getElem?_getD]

theorem s_wl_len (gs : List Gate) (x : List Bool) : (s_wl gs x).length = x.length + gs.length :=
  s_fold_len gs x

theorem s_wl_app (gs ext : List Gate) (x : List Bool) :
    s_wl (gs ++ ext) x = ext.foldl s_step (s_wl gs x) := by
  unfold s_wl
  rw [List.foldl_append]

theorem s_wl_stable (gs ext : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length + gs.length) :
    (s_wl (gs ++ ext) x).getD w false = (s_wl gs x).getD w false := by
  rw [s_wl_app]
  exact s_fold_get ext _ w (by rw [s_wl_len]; exact hw)

theorem s_wl_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (s_wl (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (s_wl gs x).getD i false) := by
  rw [s_wl_app]
  show (s_step (s_wl gs x) g).getD _ false = _
  unfold s_step
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [s_wl_len]), s_wl_len]
  simp

def s_ok (N : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  (∀ j, j < gs.length → ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j)

theorem s_ok_nil (N : ℕ) : s_ok N [] :=
  ⟨fun g hg => absurd hg (by simp), fun j hj => absurd hj (by simp)⟩

theorem s_ok_snoc (N : ℕ) (gs : List Gate) (g : Gate) (h : s_ok N gs)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hlen : g.inputs.length ≤ 2)
    (hin : ∀ i ∈ g.inputs, i < N + gs.length) : s_ok N (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h1
    · exact h.1 g' h1
    · rw [List.mem_singleton.mp h1]
      exact ⟨hop, hlen⟩
  · intro j hj i hi
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD] at hi
      exact h.2 j hlt i hi
    · have hj' : j = gs.length := by omega
      subst hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hi
      simp at hi
      exact hin i hi

theorem s_ok_mono (N : ℕ) (gs : List Gate) (o : ℕ) (h : s_ok N gs) :
    PEqualNP.MetaComplexity.Monotone2 ⟨gs, o⟩ := by
  intro g hg
  obtain ⟨hop, hl⟩ := h.1 g hg
  refine ⟨?_, hl⟩
  rcases hop with h1 | h1
  · rw [h1]
    exact Set.mem_insert _ _
  · rw [h1]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem s_ok_rb (N : ℕ) (gs : List Gate) (o : ℕ) (h : s_ok N gs) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack N ⟨gs, o⟩ := by
  intro j hj i hi
  exact h.2 j hj i hi

def s_Rz (N : ℕ) (f : List Bool → Bool) : Prop :=
  ∀ gs, s_ok N gs → ∃ ext, s_ok N (gs ++ ext) ∧ ∃ w, w < N + (gs ++ ext).length ∧
    ∀ x : List Bool, x.length = N → (s_wl (gs ++ ext) x).getD w false = f x

theorem s_rz_in (N i : ℕ) (hi : i < N) : s_Rz N (fun x => x.getD i false) := by
  intro gs hgs
  refine ⟨[], by rw [List.append_nil]; exact hgs, i, by omega, ?_⟩
  intro x hx
  rw [List.append_nil]
  exact s_fold_get gs x i (by omega)

theorem s_rz_false (N : ℕ) : s_Rz N (fun _ => false) := by
  intro gs hgs
  refine ⟨[⟨GateOp.or, []⟩], s_ok_snoc N gs _ hgs (Or.inr rfl) (by simp) (by simp),
    N + gs.length, by simp, ?_⟩
  intro x hx
  have h1 := s_wl_snoc gs ⟨GateOp.or, []⟩ x
  rw [hx] at h1
  rw [h1]
  rfl

theorem s_rz_true (N : ℕ) : s_Rz N (fun _ => true) := by
  intro gs hgs
  refine ⟨[⟨GateOp.and, []⟩], s_ok_snoc N gs _ hgs (Or.inl rfl) (by simp) (by simp),
    N + gs.length, by simp, ?_⟩
  intro x hx
  have h1 := s_wl_snoc gs ⟨GateOp.and, []⟩ x
  rw [hx] at h1
  rw [h1]
  rfl

theorem s_rz_bin (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (f g : List Bool → Bool) (hf : s_Rz N f) (hg : s_Rz N g) :
    s_Rz N (fun x => op.eval [f x, g x]) := by
  intro gs hgs
  obtain ⟨e1, ok1, w1, hw1, v1⟩ := hf gs hgs
  obtain ⟨e2, ok2, w2, hw2, v2⟩ := hg (gs ++ e1) ok1
  have hl : (gs ++ e1 ++ e2).length = (gs ++ e1).length + e2.length := List.length_append
  have hassoc : gs ++ (e1 ++ e2 ++ [⟨op, [w1, w2]⟩]) = (gs ++ e1 ++ e2) ++ [⟨op, [w1, w2]⟩] := by
    simp [List.append_assoc]
  refine ⟨e1 ++ e2 ++ [⟨op, [w1, w2]⟩], ?_, N + (gs ++ e1 ++ e2).length, ?_, ?_⟩
  · rw [hassoc]
    refine s_ok_snoc N _ _ ok2 hop (by simp) ?_
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · omega
    · exact hw2
  · rw [hassoc]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro x hx
    rw [hassoc]
    have hv := s_wl_snoc (gs ++ e1 ++ e2) ⟨op, [w1, w2]⟩ x
    rw [hx] at hv
    rw [hv]
    have a1 : (s_wl (gs ++ e1 ++ e2) x).getD w1 false = f x := by
      rw [s_wl_stable (gs ++ e1) e2 x w1 (by rw [hx]; exact hw1)]
      exact v1 x hx
    have a2 : (s_wl (gs ++ e1 ++ e2) x).getD w2 false = g x := v2 x hx
    show op.eval [(s_wl (gs ++ e1 ++ e2) x).getD w1 false, (s_wl (gs ++ e1 ++ e2) x).getD w2 false] = _
    rw [a1, a2]

theorem s_rz_and (N : ℕ) (f g : List Bool → Bool) (hf : s_Rz N f) (hg : s_Rz N g) :
    s_Rz N (fun x => f x && g x) := by
  have h1 := s_rz_bin N GateOp.and (Or.inl rfl) f g hf hg
  have e : (fun x => GateOp.and.eval [f x, g x]) = fun x => f x && g x := by
    funext x
    simp [GateOp.eval]
  rw [e] at h1
  exact h1

theorem s_rz_or (N : ℕ) (f g : List Bool → Bool) (hf : s_Rz N f) (hg : s_Rz N g) :
    s_Rz N (fun x => f x || g x) := by
  have h1 := s_rz_bin N GateOp.or (Or.inr rfl) f g hf hg
  have e : (fun x => GateOp.or.eval [f x, g x]) = fun x => f x || g x := by
    funext x
    simp [GateOp.eval]
  rw [e] at h1
  exact h1

theorem s_rz_gate (N : ℕ) (c : Bool) (f : List Bool → Bool) (hf : s_Rz N f) :
    s_Rz N (fun x => c && f x) := by
  cases c
  · exact s_rz_false N
  · exact hf

theorem s_rz_any {κ : Type} (N : ℕ) : ∀ (l : List κ) (f : κ → List Bool → Bool),
    (∀ a ∈ l, s_Rz N (f a)) → s_Rz N (fun x => l.any (fun a => f a x))
  | [], _, _ => s_rz_false N
  | a :: l, f, hf => by
    have h1 := hf a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := s_rz_any N l f (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha'))
    exact s_rz_or N _ _ h1 h2

theorem s_rz_all {κ : Type} (N : ℕ) : ∀ (l : List κ) (f : κ → List Bool → Bool),
    (∀ a ∈ l, s_Rz N (f a)) → s_Rz N (fun x => l.all (fun a => f a x))
  | [], _, _ => s_rz_true N
  | a :: l, f, hf => by
    have h1 := hf a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := s_rz_all N l f (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha'))
    exact s_rz_and N _ _ h1 h2

theorem s_multi (N b : ℕ) (fs : Fin b → List Bool → Bool) (hfs : ∀ h, s_Rz N (fs h)) :
    ∀ k, k ≤ b → ∀ gs, s_ok N gs → ∃ ext, s_ok N (gs ++ ext) ∧ ∃ tap : ℕ → ℕ,
      ∀ h : Fin b, h.val < k → tap h.val < N + (gs ++ ext).length ∧
        ∀ x : List Bool, x.length = N → (s_wl (gs ++ ext) x).getD (tap h.val) false = fs h x := by
  intro k
  induction k with
  | zero =>
    intro _ gs hgs
    exact ⟨[], by rw [List.append_nil]; exact hgs, fun _ => 0,
      fun h hh => absurd hh (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk gs hgs
    obtain ⟨e1, ok1, tap1, ht1⟩ := ih (Nat.le_of_succ_le hk) gs hgs
    obtain ⟨e2, ok2, w, hw, hv⟩ := hfs ⟨k, hk⟩ (gs ++ e1) ok1
    have hassoc : gs ++ (e1 ++ e2) = gs ++ e1 ++ e2 := (List.append_assoc gs e1 e2).symm
    refine ⟨e1 ++ e2, by rw [hassoc]; exact ok2, fun t => if t = k then w else tap1 t, ?_⟩
    intro h hh
    rw [hassoc]
    by_cases hk' : h.val = k
    · have hheq : h = ⟨k, hk⟩ := Fin.ext hk'
      subst hheq
      dsimp only
      rw [if_pos rfl]
      exact ⟨hw, hv⟩
    · have hlt : h.val < k := by omega
      obtain ⟨b1, b2⟩ := ht1 h hlt
      dsimp only
      rw [if_neg hk']
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      intro x hx
      rw [s_wl_stable (gs ++ e1) e2 x _ (by rw [hx]; exact b1)]
      exact b2 x hx

theorem s_get_o {n : ℕ} (f : Fin n → Bool) (k : Fin n) : (List.ofFn f).getD k.val false = f k := by
  rw [List.getD_eq_getElem?_getD]
  simp

theorem s_get_l {n : ℕ} (f : Fin n → Bool) (l : List Bool) (k : Fin n) :
    (List.ofFn f ++ l).getD k.val false = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
  simp

theorem s_get_r {n : ℕ} (f : Fin n → Bool) (l : List Bool) (w : ℕ) :
    (List.ofFn f ++ l).getD (n + w) false = l.getD w false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    List.getD_eq_getElem?_getD]
  simp

theorem s_get_rr {n : ℕ} (f g : Fin n → Bool) (k : Fin n) :
    (List.ofFn f ++ List.ofFn g).getD (n + k.val) false = g k := by
  rw [s_get_r, s_get_o]

theorem s_get3 {n b : ℕ} (f g : Fin n → Bool) (z : Fin b → Bool) (k : Fin n) :
    ((List.ofFn f ++ List.ofFn g) ++ List.ofFn z).getD k.val false = f k := by
  rw [List.append_assoc, s_get_l]

theorem s_get4 {n b : ℕ} (f g : Fin n → Bool) (z : Fin b → Bool) (k : Fin b) :
    ((List.ofFn f ++ List.ofFn g) ++ List.ofFn z).getD (n + n + k.val) false = z k := by
  rw [List.append_assoc, Nat.add_assoc, s_get_r, s_get_r, s_get_o]

theorem s_H (n b : ℕ) (P : Fin b → Fin n → Bool) (Q : Fin n → Fin n → Bool) :
    ∃ (H : Circuit) (tap : Fin b → ℕ), PEqualNP.MetaComplexity.Monotone2 H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n) H ∧ (∀ h, tap h < n + n + H.size) ∧
      ∀ (ρ γ : Fin n → Bool) (h : Fin b),
        ((H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = true ↔
          ((∃ j', P h j' = true ∧ γ j' = true) ∨
            ∃ i' j', Q i' j' = true ∧ ρ i' = true ∧ γ j' = true)) := by
  have hrz : ∀ h : Fin b, s_Rz (n + n) (fun x =>
      (List.finRange n).any (fun j' => P h j' && x.getD (n + j'.val) false) ||
      (List.finRange n).any (fun i' => (List.finRange n).any (fun j' =>
        Q i' j' && (x.getD i'.val false && x.getD (n + j'.val) false)))) := by
    intro h
    apply s_rz_or
    · apply s_rz_any
      intro j' _
      exact s_rz_gate _ _ _ (s_rz_in _ _ (by have h1 := j'.isLt; omega))
    · apply s_rz_any
      intro i' _
      apply s_rz_any
      intro j' _
      exact s_rz_gate _ _ _ (s_rz_and _ _ _ (s_rz_in _ _ (by have h1 := i'.isLt; omega))
        (s_rz_in _ _ (by have h1 := j'.isLt; omega)))
  obtain ⟨ext, ok, tap, ht⟩ := s_multi (n + n) b _ hrz b le_rfl [] (s_ok_nil _)
  simp only [List.nil_append] at ok ht
  refine ⟨⟨ext, 0⟩, fun h => tap h.val, s_ok_mono _ _ _ ok, s_ok_rb _ _ _ ok,
    fun h => (ht h h.isLt).1, ?_⟩
  intro ρ γ h
  have hv := (ht h h.isLt).2 (List.ofFn ρ ++ List.ofFn γ) (by simp)
  show (s_wl ext (List.ofFn ρ ++ List.ofFn γ)).getD (tap h.val) false = true ↔ _
  rw [hv]
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    s_get_l, s_get_rr, iff_self]

theorem s_M (n b : ℕ) (T : Fin n → List (List (Fin b))) :
    ∃ M : Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n + b) M ∧
      M.output < n + n + b + M.size ∧
      ∀ (ι zeros : Fin n → Bool) (ζ : Fin b → Bool),
        (M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = true ↔
          ∃ i', ι i' = true ∧ ∃ t ∈ T i', ∀ h ∈ t, ζ h = true) := by
  have hrz : s_Rz (n + n + b) (fun x => (List.finRange n).any (fun i' =>
      x.getD i'.val false &&
        (T i').any (fun t => t.all (fun h => x.getD (n + n + h.val) false)))) := by
    apply s_rz_any
    intro i' _
    apply s_rz_and
    · exact s_rz_in _ _ (by have h1 := i'.isLt; omega)
    · apply s_rz_any
      intro t _
      apply s_rz_all
      intro h _
      exact s_rz_in _ _ (by have h1 := h.isLt; omega)
  obtain ⟨ext, ok, w, hw, hv⟩ := hrz [] (s_ok_nil _)
  simp only [List.nil_append] at ok hw hv
  refine ⟨⟨ext, w⟩, s_ok_mono _ _ _ ok, s_ok_rb _ _ _ ok, hw, ?_⟩
  intro ι zeros ζ
  have h1 := hv ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ)
    (by rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn,
      List.length_ofFn])
  show (s_wl ext ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ)).getD w false = true ↔ _
  rw [h1]
  simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true, List.mem_finRange, true_and,
    s_get3, s_get4, iff_self]

def s_u (d r : ℕ) (hrd : r ≤ d) (x : Fin d → ZMod 2) : Fin r → ZMod 2 :=
  fun t => x ⟨t.val, lt_of_lt_of_le t.isLt hrd⟩

def s_ip (d r : ℕ) (a w : Fin r → ZMod 2) : ZMod 2 :=
  ∑ t : Fin d, if h : t.val < r then a ⟨t.val, h⟩ * w ⟨t.val, h⟩ else 0

theorem s_ip_zero (d r : ℕ) (a : Fin r → ZMod 2) : s_ip d r a 0 = 0 := by
  unfold s_ip
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : t.val < r
  · rw [dif_pos h]
    simp
  · rw [dif_neg h]

theorem s_ip_eq (d r : ℕ) (hrd : r ≤ d) (x y : Fin d → ZMod 2)
    (hx : ∀ t : Fin d, r ≤ t.val → x t = 0) :
    (∑ t : Fin d, x t * y t) = s_ip d r (s_u d r hrd x) (s_u d r hrd y) := by
  unfold s_ip
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t.val < r
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h, hx t (by omega), zero_mul]

theorem s_inj (r b : ℕ) (F : Finset (Finset (Fin b))) (hcard : F.card = 2 ^ r - 1) :
    ∃ c : (Fin r → ZMod 2) → Finset (Fin b), (∀ u, u ≠ 0 → c u ∈ F) ∧
      ∀ u u', u ≠ 0 → u' ≠ 0 → c u = c u' → u = u' := by
  classical
  have hS : (Finset.univ.erase (0 : Fin r → ZMod 2)).card = F.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    simp [ZMod.card]
  obtain ⟨eqv⟩ : Nonempty ((Finset.univ.erase (0 : Fin r → ZMod 2)) ≃ F) :=
    ⟨((Finset.univ.erase (0 : Fin r → ZMod 2)).equivFin.trans (finCongr hS)).trans
      F.equivFin.symm⟩
  refine ⟨fun u => if hu : u ∈ Finset.univ.erase (0 : Fin r → ZMod 2) then (eqv ⟨u, hu⟩).val
    else ∅, ?_, ?_⟩
  · intro u hu
    have hm : u ∈ Finset.univ.erase (0 : Fin r → ZMod 2) :=
      Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
    simp only [dif_pos hm]
    exact (eqv ⟨u, hm⟩).2
  · intro u u' hu hu' hcc
    have hm : u ∈ Finset.univ.erase (0 : Fin r → ZMod 2) :=
      Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
    have hm' : u' ∈ Finset.univ.erase (0 : Fin r → ZMod 2) :=
      Finset.mem_erase.mpr ⟨hu', Finset.mem_univ _⟩
    simp only [dif_pos hm, dif_pos hm'] at hcc
    have h1 := eqv.injective (Subtype.ext hcc)
    exact congrArg Subtype.val h1

theorem s_sd {α : Type} (inst : DecidableEq α) (x y z' : Finset α) (e : ℕ) (h : e < (x \ y).card)
    (h1 : z' ⊆ x) (h2 : z' ⊆ y) : z'.card + e < x.card := by
  have h3 : (x \ y).card ≤ (x \ z').card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl x) h2)
  have h4 := Finset.card_sdiff_add_card_eq_card h1
  omega

theorem s_Sbound {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p)
    (inst2 : DecidableEq α) (z : Finset α) (e : ℕ)
    (hz : z ⊆ @Finset.filter α p inst Finset.univ)
    (hzc : (@Finset.filter α p inst Finset.univ \ z).card ≤ e) (S : Finset α)
    (hS : ∀ h ∈ S, p h) : S.card ≤ z.card + e := by
  have hsub : S ⊆ @Finset.filter α p inst Finset.univ :=
    fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ h, hS h hh⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_eq_card hz
  omega

theorem s_filter_mem {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (a : α)
    (h : a ∈ @Finset.filter α p inst Finset.univ) : p a :=
  (Finset.mem_filter.mp h).2

theorem s_mem_filter {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (a : α) :
    a ∈ @Finset.filter α p inst Finset.univ ↔ p a := by
  simp

theorem s_dec (p : Prop) (inst : Decidable p) : @decide p inst = true ↔ p := by
  simp

theorem s_bool_decide (bb : Bool) (p : Prop) (inst : Decidable p) (h : bb = true ↔ p) :
    bb = @decide p inst := by
  by_cases hp : p
  · rw [h.mpr hp]
    exact (decide_eq_true hp).symm
  · have h1 : bb = false := by
      cases hb : bb
      · rfl
      · exact absurd (h.mp hb) hp
    rw [h1]
    exact (decide_eq_false hp).symm

theorem s_core (d r e : ℕ) (hr : 2 ≤ r) (hrd : r ≤ d) (v : Fin (2 ^ d) ≃ (Fin d → ZMod 2))
    (b : ℕ) (F : Finset (Finset (Fin b))) (hcard : F.card = 2 ^ r - 1)
    (hK : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ z' : Finset (Fin b), z' ⊆ x → z' ⊆ y →
      z'.card + e < x.card)
    (hG : r = d ∨ ∃ Z : Finset (Fin b), e < Z.card ∧
      ∀ x ∈ F, ∀ z' : Finset (Fin b), z' ⊆ x → z' ⊆ Z → z'.card + e < x.card) :
    ∃ (H M : Circuit) (tap : Fin b → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 ^ d + 2 ^ d) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 ^ d + 2 ^ d + b) M ∧
      (∀ h, tap h < 2 ^ d + 2 ^ d + H.size) ∧ M.output < 2 ^ d + 2 ^ d + b + M.size ∧
      ∀ (i j : Fin (2 ^ d)) (ρ γ ι zeros : Fin (2 ^ d) → Bool) (ζ : Fin b → Bool)
        (z : Finset (Fin b)),
        (∀ i', ρ i' = true ↔ (i = i' ∧ ∃ t : Fin d, r ≤ t.val ∧ v i' t ≠ 0)) →
        (∀ j', γ j' = true ↔ j = j') → (∀ i', ι i' = true ↔ i = i') →
        (∀ h, ζ h = true ↔ h ∈ z) →
        (∀ h, h ∈ z → (H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = false) →
        (∀ S : Finset (Fin b),
          (∀ h ∈ S, (H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = false) →
            S.card ≤ z.card + e) →
        (M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = true ↔
          (∑ t : Fin d, v i t * v j t) = 1) := by
  classical
  obtain ⟨c, hc1, hc2⟩ := s_inj r b F hcard
  have hF2 : 1 < F.card := by
    rw [hcard]
    have h4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hX : ∀ x ∈ F, e < x.card := by
    intro x hx
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne hF2 x
    have h5 := hK x hx y hy hne.symm ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    simpa using h5
  obtain ⟨Z0, hZ1, hZ2⟩ : ∃ Z0 : Finset (Fin b),
      (∀ x ∈ F, ∀ z' : Finset (Fin b), z' ⊆ x → z' ⊆ Z0 → z'.card + e < x.card) ∧
      (r = d ∨ e < Z0.card) := by
    rcases hG with h | ⟨Z, hZa, hZb⟩
    · refine ⟨∅, ?_, Or.inl h⟩
      intro x hx z' _ hz'
      have h6 : z' = ∅ := Finset.subset_empty.mp hz'
      rw [h6]
      simpa using hX x hx
    · exact ⟨Z, hZb, Or.inr hZa⟩
  obtain ⟨hcol, hhcol⟩ : ∃ hcol : Fin (2 ^ d) → Finset (Fin b), ∀ j, hcol j =
      if s_u d r hrd (v j) = 0 then Z0 else c (s_u d r hrd (v j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin b → Fin (2 ^ d) → Bool, ∀ h j', P h j' = true ↔ h ∉ hcol j' :=
    ⟨fun h j' => decide (h ∉ hcol j'), fun h j' => by simp⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin (2 ^ d) → Fin (2 ^ d) → Bool,
      ∀ i' j', Q i' j' = true ↔ ¬ (∑ t : Fin d, v i' t * v j' t) = 1 :=
    ⟨fun i' j' => decide (¬ (∑ t : Fin d, v i' t * v j' t) = 1), fun i' j' => by simp⟩
  obtain ⟨T, hT1, hT2⟩ : ∃ T : Fin (2 ^ d) → List (List (Fin b)),
      (∀ i', (∃ t : Fin d, r ≤ t.val ∧ v i' t ≠ 0) → ∀ t, t ∈ T i' ↔ ∃ h : Fin b, t = [h]) ∧
      (∀ i', (¬ ∃ t : Fin d, r ≤ t.val ∧ v i' t ≠ 0) → ∀ t, t ∈ T i' ↔
        ∃ z' : Finset (Fin b), (∃ u : Fin r → ZMod 2, u ≠ 0 ∧
          s_ip d r (s_u d r hrd (v i')) u = 1 ∧ z' ⊆ c u ∧ (c u).card ≤ z'.card + e) ∧
          z'.toList = t) := by
    refine ⟨fun i' => if (∃ t : Fin d, r ≤ t.val ∧ v i' t ≠ 0) then
      (List.finRange b).map (fun h => [h]) else
      ((Finset.univ.filter (fun z' : Finset (Fin b) => ∃ u : Fin r → ZMod 2, u ≠ 0 ∧
        s_ip d r (s_u d r hrd (v i')) u = 1 ∧ z' ⊆ c u ∧ (c u).card ≤ z'.card + e)).toList.map
        Finset.toList), ?_, ?_⟩
    · intro i' hR t
      show t ∈ (if _ then _ else _) ↔ _
      rw [if_pos hR]
      constructor
      · intro ht
        obtain ⟨h, _, rfl⟩ := List.mem_map.mp ht
        exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩
        exact List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩
    · intro i' hR t
      show t ∈ (if _ then _ else _) ↔ _
      rw [if_neg hR]
      constructor
      · intro ht
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp ht
        exact ⟨z', (Finset.mem_filter.mp (Finset.mem_toList.mp hz')).2, rfl⟩
      · rintro ⟨z', hz', rfl⟩
        exact List.mem_map.mpr ⟨z', Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩), rfl⟩
  obtain ⟨H, tap, hH1, hH2, hH3, hH4⟩ := s_H (2 ^ d) b P Q
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ := s_M (2 ^ d) b T
  refine ⟨H, M, tap, hH1, hM1, hH2, hM2, hH3, hM3, ?_⟩
  intro i j ρ γ ι zeros ζ z hρ hγ hι hζ hz hS
  have hwire : ∀ h, ((H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = false ↔
      (h ∈ hcol j ∧ ¬ ((∃ t : Fin d, r ≤ t.val ∧ v i t ≠ 0) ∧
        ¬ (∑ t : Fin d, v i t * v j t) = 1))) := by
    intro h
    have h1 := hH4 ρ γ h
    constructor
    · intro hfalse
      have hno : ¬ ((∃ j', P h j' = true ∧ γ j' = true) ∨
          ∃ i' j', Q i' j' = true ∧ ρ i' = true ∧ γ j' = true) := by
        intro hh
        rw [h1.mpr hh] at hfalse
        exact absurd hfalse (by simp)
      refine ⟨?_, ?_⟩
      · by_contra hmem
        exact hno (Or.inl ⟨j, (hP h j).mpr hmem, (hγ j).mpr rfl⟩)
      · rintro ⟨hR, hA⟩
        exact hno (Or.inr ⟨i, j, (hQ i j).mpr hA, (hρ i).mpr ⟨rfl, hR⟩, (hγ j).mpr rfl⟩)
    · rintro ⟨hmem, hnot⟩
      by_contra hne
      have htrue : (H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = true := by
        simpa using hne
      rcases h1.mp htrue with ⟨j', hPj, hgj⟩ | ⟨i', j', hQq, hri, hgj⟩
      · have e1 : j = j' := (hγ j').mp hgj
        subst e1
        exact (hP h j).mp hPj hmem
      · have e1 : j = j' := (hγ j').mp hgj
        obtain ⟨e2, hR⟩ := (hρ i').mp hri
        subst e1
        subst e2
        exact hnot ⟨hR, (hQ i j).mp hQq⟩
  by_cases hR : ∃ t : Fin d, r ≤ t.val ∧ v i t ≠ 0
  · have hMz : (M.eval ((List.ofFn ι ++ List.ofFn zeros) ++ List.ofFn ζ) = true ↔
        ∃ h, h ∈ z) := by
      rw [hM4 ι zeros ζ]
      constructor
      · rintro ⟨i', hi', t, ht, hall⟩
        have e1 : i = i' := (hι i').mp hi'
        subst e1
        obtain ⟨h, rfl⟩ := (hT1 i hR t).mp ht
        exact ⟨h, (hζ h).mp (hall h (List.mem_singleton.mpr rfl))⟩
      · rintro ⟨h, hh⟩
        refine ⟨i, (hι i).mpr rfl, [h], (hT1 i hR [h]).mpr ⟨h, rfl⟩, ?_⟩
        intro h' hh'
        rw [List.mem_singleton.mp hh']
        exact (hζ h).mpr hh
    rw [hMz]
    constructor
    · rintro ⟨h, hh⟩
      by_contra hA
      exact ((hwire h).mp (hz h hh)).2 ⟨hR, hA⟩
    · intro hA
      have hcolS : (hcol j).card ≤ z.card + e :=
        hS (hcol j) (fun h hh => (hwire h).mpr ⟨hh, fun hc => hc.2 hA⟩)
      have hbig : e < (hcol j).card := by
        rw [hhcol j]
        by_cases hu : s_u d r hrd (v j) = 0
        · rw [if_pos hu]
          rcases hZ2 with hrd' | hZ
          · exfalso
            have hv0 : ∀ t : Fin d, v j t = 0 := by
              intro t
              have h5 := congrFun hu ⟨t.val, by have h6 := t.isLt; omega⟩
              exact h5
            have h0 : (∑ t : Fin d, v i t * v j t) = 0 :=
              Finset.sum_eq_zero (fun t _ => by rw [hv0 t, mul_zero])
            rw [h0] at hA
            exact absurd hA (by decide)
          · exact hZ
        · rw [if_neg hu]
          exact hX _ (hc1 _ hu)
      have hpos : 0 < z.card := by omega
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      exact ⟨h, hh⟩
  · have hv0 : ∀ t : Fin d, r ≤ t.val → v i t = 0 := by
      intro t ht
      by_contra hne
      exact hR ⟨t, ht, hne⟩
    have hA1 : ∀ j', (∑ t : Fin d, v i t * v j' t) =
        s_ip d r (s_u d r hrd (v i)) (s_u d r hrd (v j')) :=
      fun j' => s_ip_eq d r hrd (v i) (v j') hv0
    have hwire' : ∀ h, ((H.wires (List.ofFn ρ ++ List.ofFn γ)).getD (tap h) false = false ↔
        h ∈ hcol j) :=
      fun h => (hwire h).trans ⟨fun hh => hh.1, fun hh => ⟨hh, fun hc => hR hc.1⟩⟩
    rw [hM4 ι zeros ζ, hA1 j]
    constructor
    · rintro ⟨i', hi', t, ht, hall⟩
      have e1 : i = i' := (hι i').mp hi'
      subst e1
      obtain ⟨z', ⟨u, hu0, hu1, hzc, hzcard⟩, rfl⟩ := (hT2 i hR t).mp ht
      have hz'z : z' ⊆ z := fun h hh => (hζ h).mp (hall h (Finset.mem_toList.mpr hh))
      have hz'col : z' ⊆ hcol j := fun h hh => (hwire' h).mp (hz h (hz'z hh))
      by_contra hne
      rw [hhcol j] at hz'col
      by_cases huj : s_u d r hrd (v j) = 0
      · rw [if_pos huj] at hz'col
        have h7 := hZ1 (c u) (hc1 u hu0) z' hzc hz'col
        omega
      · rw [if_neg huj] at hz'col
        have hne' : c u ≠ c (s_u d r hrd (v j)) := by
          intro hcc
          have h8 := hc2 u _ hu0 huj hcc
          rw [h8] at hu1
          exact hne hu1
        have h7 := hK (c u) (hc1 u hu0) (c (s_u d r hrd (v j))) (hc1 _ huj) hne' z' hzc hz'col
        omega
    · intro hA
      have huj : s_u d r hrd (v j) ≠ 0 := by
        intro h0
        rw [h0, s_ip_zero] at hA
        exact absurd hA (by decide)
      have hcolj : hcol j = c (s_u d r hrd (v j)) := by rw [hhcol j, if_neg huj]
      have hzc : z ⊆ c (s_u d r hrd (v j)) := by
        rw [← hcolj]
        exact fun h hh => (hwire' h).mp (hz h hh)
      have hcard' : (c (s_u d r hrd (v j))).card ≤ z.card + e := by
        rw [← hcolj]
        exact hS (hcol j) (fun h hh => (hwire' h).mpr hh)
      exact ⟨i, (hι i).mpr rfl, z.toList,
        (hT2 i hR z.toList).mpr ⟨z, ⟨_, huj, hA, hzc, hcard'⟩, rfl⟩,
        fun h hh => (hζ h).mpr (Finset.mem_toList.mp hh)⟩

theorem suf : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d r e : ℕ), 2 ≤ r → r ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    let R := Finset.univ.filter (fun i : Fin n => ∃ t : Fin d, r ≤ t.val ∧ v i t ≠ 0)
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i R ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ e →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    ∀ b, let W := Finset (Fin b)
         let code := fun (F : Finset W) => F.card = 2^r-1 ∧
           ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card
         let guard := fun (F : Finset W) => ∃ Z : W, e < Z.card ∧ ∀ x ∈ F, e < (x \ Z).card
         ((∃ F, code F ∧ (r = d ∨ guard F)) → fits b)
  ) := by
  intro d r e hr hrd n m v A R lit fits b W code guard
  rintro ⟨F, ⟨hcard, hcode⟩, hG⟩
  have hK : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ z' : Finset (Fin b), z' ⊆ x → z' ⊆ y →
      z'.card + e < x.card :=
    fun x hx y hy hne z' h1 h2 => s_sd _ x y z' e (hcode x hx y hy hne) h1 h2
  have hG' : r = d ∨ ∃ Z : Finset (Fin b), e < Z.card ∧
      ∀ x ∈ F, ∀ z' : Finset (Fin b), z' ⊆ x → z' ⊆ Z → z'.card + e < x.card := by
    rcases hG with h | ⟨Z, hZ1, hZ2⟩
    · exact Or.inl h
    · exact Or.inr ⟨Z, hZ1, fun x hx z' h1 h2 => s_sd _ x Z z' e (hZ2 x hx) h1 h2⟩
  obtain ⟨H, M, tap, hH1, hM1, hH2, hM2, hH3, hM3, hmain⟩ :=
    s_core d r e hr hrd v b F hcard hK hG'
  refine ⟨H, M, tap, hH1, hM1, hH2, hM2, hH3, hM3, ?_⟩
  intro i j w high z hz hzc
  refine s_bool_decide _ _ _ ?_
  have hz' : ∀ h, h ∈ z → w.getD (tap h) false = false :=
    fun h hh => s_filter_mem _ _ h (hz hh)
  refine hmain i j _ _ _ _ _ z ?_ ?_ ?_ ?_ hz' ?_
  · intro i'
    refine (s_dec _ _).trans ?_
    exact and_congr_right (fun _ => s_mem_filter _ _ i')
  · intro j'
    refine (s_dec _ _).trans ?_
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ _⟩⟩
  · intro i'
    refine (s_dec _ _).trans ?_
    exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ _⟩⟩
  · intro h
    exact s_dec _ _
  · intro S hS
    exact s_Sbound _ _ _ z e hz hzc S hS

end PEqualNP.Outside.L_lib_2404

theorem PEqualNP.Outside.L_lib_2404 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (d r e : ℕ), 2 ≤ r → r ≤ d →
    let n := 2^d
    let m := n
    ∀ (v : Fin n ≃ (Fin d → ZMod 2)),
    let A := fun i j : Fin n => decide ((∑ t : Fin d, v i t * v j t) = 1)
    let R := Finset.univ.filter (fun i : Fin n => ∃ t : Fin d, r ≤ t.val ∧ v i t ≠ 0)
    let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
      List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
    let fits := fun (b : ℕ) =>
      ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin b → ℕ),
        PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m+b) M ∧
        (∀ h, tap h < n+m+H.size) ∧ M.output < n+m+b+M.size ∧
        ∀ i j, let w := H.wires (lit n i R ++ lit m j Finset.univ)
               let high := Finset.univ.filter (fun h : Fin b => w.getD (tap h) false = false)
               ∀ z : Finset (Fin b), z ⊆ high → (high \ z).card ≤ e →
                 M.eval ((lit n i Finset.univ ++ lit m j (∅ : Finset (Fin m))) ++
                   List.ofFn (fun h : Fin b => decide (h ∈ z))) = A i j
    ∀ b, let W := Finset (Fin b)
         let code := fun (F : Finset W) => F.card = 2^r-1 ∧
           ∀ x ∈ F, ∀ y ∈ F, x ≠ y → e < (x \ y).card
         let guard := fun (F : Finset W) => ∃ Z : W, e < Z.card ∧ ∀ x ∈ F, e < (x \ Z).card
         (fits b ↔ ∃ F, code F ∧ (r = d ∨ guard F)) ∧
         (4*e+3 ≤ b → (fits b ↔ ∃ F, code F))
  ) := by
  intro d r e hr hrd n m v A R lit fits b W code guard
  have hn := PEqualNP.Outside.L_lib_2404.nec d r e hr hrd v b
  have hs := PEqualNP.Outside.L_lib_2404.suf d r e hr hrd v b
  have hg := PEqualNP.Outside.L_lib_2404.gd d r e hr hrd v b
  refine ⟨⟨hn, hs⟩, fun hb => ⟨fun hf => ?_, fun hF => ?_⟩⟩
  · obtain ⟨F, hF, _⟩ := hn hf
    exact ⟨F, hF⟩
  · obtain ⟨F, hF, hG⟩ := hg hb hF
    exact hs ⟨F, hF, Or.inr hG⟩
