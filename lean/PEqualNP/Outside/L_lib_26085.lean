import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26085_aux

abbrev Formula := List (List ℕ)
abbrev row (F : Formula) (i : ℕ) := F.getD i []
abbrev arity (F : Formula) (i : ℕ) := (row F i).length
abbrev code (F : Formula) (i j : ℕ) := (row F i).getD j 0
abbrev var (F : Formula) (i j : ℕ) := code F i j / 2
abbrev bit (F : Formula) (i j : ℕ) := code F i j % 2
abbrev Rows := ℕ → ℕ → ℕ

def Good (F : Formula) (P : Rows) (A : ℕ → Bool) (i : ℕ) : Prop :=
  ∃ p : ℕ, p < arity F i ∧ ∃ q : ℕ, q < arity F i ∧
    (A (P i p) != (bit F i p == 1)) ≠ (A (P i q) != (bit F i q == 1))

abbrev Bad (F : Formula) := ¬ ∃ A : ℕ → Bool, ∀ i : ℕ, i < F.length → Good F (var F) A i

def Minimal (F : Formula) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → Good F (var F) A d

def Square (F : Formula) : Prop :=
  (∀ i : ℕ, i < F.length → ∀ j : ℕ, j < arity F i → var F i j < F.length) ∧
  (∀ x : ℕ, x < F.length → ∃ i : ℕ, i < F.length ∧ ∃ j : ℕ, j < arity F i ∧ var F i j = x)

def Cut (Cp F : Formula) (g : ℕ → ℕ) : Prop :=
  Cp.length = F.length ∧
    ∀ i : ℕ, i < Cp.length → (row Cp i).map (fun l => 2 * g (l / 2) + l % 2) = row F i

structure Rep (F : Formula) (g : ℕ → ℕ) (P : Rows) : Prop where
  labels : ∀ i : ℕ, i < F.length → ∀ j : ℕ, j < arity F i → P i j < F.length ∧ g (P i j) = var F i j
  used : ∀ x : ℕ, x < F.length → ∃ i : ℕ, i < F.length ∧ ∃ j : ℕ, j < arity F i ∧ P i j = x
  bad : ¬ ∃ A : ℕ → Bool, ∀ i : ℕ, i < F.length → Good F P A i

def old (c i : ℕ) := if i < c then i else i + 1
def down (c i : ℕ) := if i < c then i else i - 1
def ren (u v x : ℕ) := if x = u then v else x
def contract (F : Formula) (c u v : ℕ) :=
  (F.eraseIdx c).map (fun cl => cl.map (fun l => if l / 2 = u then 2 * v + l % 2 else l))

def holds (F R : Formula) (c : ℕ) (P : Rows) (w z : ℕ) : Prop :=
  ∃ i : ℕ, i < R.length ∧ ∃ j : ℕ, j < arity R i ∧ P i j = w ∧ var F (old c i) j = z

theorem quotient (x b : ℕ) (hb : b < 2) : (2 * x + b) / 2 = x := by omega
theorem remainder (x b : ℕ) (hb : b < 2) : (2 * x + b) % 2 = b := by omega

theorem map_get {α β : Type} (L : List α) (f : α → β) (a : α) (b : β) {i : ℕ}
    (hi : i < L.length) : (L.map f).getD i b = f (L.getD i a) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
    List.getElem_map, ← List.getD_eq_getElem _ _ hi]

theorem ofFn_get {α : Type} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi), List.getElem_ofFn]

theorem good_eq {F G : Formula} {P Q : Rows} {A B : ℕ → Bool} {i k : ℕ}
    (hlen : arity F i = arity G k)
    (he : ∀ j < arity F i,
      (A (P i j) != (bit F i j == 1)) = (B (Q k j) != (bit G k j == 1))) :
    Good F P A i ↔ Good G Q B k := by
  constructor
  · rintro ⟨p, hp, q, hq, hn⟩
    exact ⟨p, hlen ▸ hp, q, hlen ▸ hq, by rwa [he p hp, he q hq] at hn⟩
  · rintro ⟨p, hp, q, hq, hn⟩
    have hp' := hlen.symm ▸ hp
    have hq' := hlen.symm ▸ hq
    exact ⟨p, hp', q, hq', by rwa [he p hp', he q hq']⟩

theorem of_cut {F Cp : Formula} {g : ℕ → ℕ} (H : Cut Cp F g)
    (S : Square Cp) (B : Bad Cp) : Rep F g (var Cp) := by
  have L (i : ℕ) (hi : i < F.length) : arity Cp i = arity F i := by
    simpa only [List.length_map] using congrArg List.length (H.2 i (H.1.symm ▸ hi))
  have E (i : ℕ) (hi : i < F.length) (j : ℕ) (hj : j < arity F i) :
      code F i j = 2 * g (var Cp i j) + bit Cp i j := by
    have h := H.2 i (H.1.symm ▸ hi)
    have hp : j < arity Cp i := (L i hi).symm ▸ hj
    change (row F i).getD j 0 = _
    rw [← h, map_get _ _ 0 0 hp]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    exact ⟨H.1 ▸ S.1 i (H.1.symm ▸ hi) j ((L i hi).symm ▸ hj), by
      change g (var Cp i j) = code F i j / 2
      rw [E i hi j hj, quotient _ _ (Nat.mod_lt _ (by decide))]⟩
  · intro x hx
    obtain ⟨i, hi, j, hj, e⟩ := S.2 x (H.1.symm ▸ hx)
    have hi' : i < F.length := H.1 ▸ hi
    exact ⟨i, hi', j, L i hi' ▸ hj, e⟩
  · rintro ⟨A, hA⟩
    apply B
    refine ⟨A, fun i hi => ?_⟩
    have hi' : i < F.length := H.1 ▸ hi
    apply (good_eq (L i hi') (A := A) (B := A) (P := var Cp) (Q := var Cp) ?_).mpr (hA i hi')
    intro j hj
    have e : bit F i j = bit Cp i j := by
      change code F i j % 2 = bit Cp i j
      rw [E i hi' j (L i hi' ▸ hj), remainder _ _ (Nat.mod_lt _ (by decide))]
    rw [e]

def built (F : Formula) (P : Rows) : Formula :=
  List.ofFn (fun i : Fin F.length =>
    List.ofFn (fun j : Fin (arity F i.val) => 2 * P i.val j.val + bit F i.val j.val))

theorem built_len (F : Formula) (P : Rows) : (built F P).length = F.length := List.length_ofFn

theorem built_arity (F : Formula) (P : Rows) {i : ℕ} (hi : i < F.length) :
    arity (built F P) i = arity F i := by
  change ((built F P).getD i []).length = _
  rw [built, ofFn_get _ _ hi, List.length_ofFn]

theorem built_code (F : Formula) (P : Rows) {i j : ℕ} (hi : i < F.length) (hj : j < arity F i) :
    code (built F P) i j = 2 * P i j + bit F i j := by
  change ((built F P).getD i []).getD j 0 = _
  rw [built, ofFn_get _ _ hi, ofFn_get _ _ hj]

theorem built_var (F : Formula) (P : Rows) {i j : ℕ} (hi : i < F.length) (hj : j < arity F i) :
    var (built F P) i j = P i j := by
  change code (built F P) i j / 2 = _
  rw [built_code F P hi hj, quotient _ _ (Nat.mod_lt _ (by decide))]

theorem to_cut {F : Formula} {g : ℕ → ℕ} {P : Rows} (H : Rep F g P) :
    Cut (built F P) F g ∧ Square (built F P) ∧ Bad (built F P) := by
  have L := built_len F P
  refine ⟨⟨L, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have hi' : i < F.length := L ▸ hi
    have len := built_arity F P hi'
    apply List.ext_getElem (by simpa only [List.length_map] using len)
    intro j h₁ h₂
    have hj : j < arity (built F P) i := by simpa only [List.length_map] using h₁
    have e := built_code F P hi' h₂
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 h₂]
    change 2 * g (code (built F P) i j / 2) + code (built F P) i j % 2 = code F i j
    rw [e, quotient _ _ (Nat.mod_lt _ (by decide)), remainder _ _ (Nat.mod_lt _ (by decide)),
      (H.labels i hi' j h₂).2]
    unfold var
    omega
  · intro i hi j hj
    have hi' : i < F.length := L ▸ hi
    have hj' : j < arity F i := built_arity F P hi' ▸ hj
    rw [built_var F P hi' hj', L]
    exact (H.labels i hi' j hj').1
  · intro x hx
    obtain ⟨i, hi, j, hj, e⟩ := H.used x (L ▸ hx)
    exact ⟨i, L.symm ▸ hi, j, (built_arity F P hi).symm ▸ hj, (built_var F P hi hj).trans e⟩
  · rintro ⟨A, hA⟩
    apply H.bad
    refine ⟨A, fun i hi => ?_⟩
    apply (good_eq (built_arity F P hi).symm (P := P) (Q := var (built F P)) (A := A) (B := A) ?_).mpr
      (hA i (L.symm ▸ hi))
    intro j hj
    rw [built_var F P hi hj]
    have e : bit (built F P) i j = bit F i j := by
      change code (built F P) i j % 2 = _
      rw [built_code F P hi hj, remainder _ _ (Nat.mod_lt _ (by decide))]
    rw [e]

theorem old_ne (c i : ℕ) : old c i ≠ c := by unfold old; split <;> omega
theorem old_lt {m c i : ℕ} (h : i + 1 < m) : old c i < m := by unfold old; split <;> omega
theorem down_lt {m c i : ℕ} (hc : c < m) (hi : i < m) (hn : i ≠ c) :
    down c i < m - 1 := by unfold down; split <;> omega
theorem old_down {c i : ℕ} (hn : i ≠ c) : old c (down c i) = i := by
  by_cases h : i < c
  · simp [down, old, h]
  · have h' : ¬ i - 1 < c := by omega
    simp only [down, old, ite_eq_right h, ite_eq_right h']
    omega
theorem down_old (c i : ℕ) : down c (old c i) = i := by
  by_cases h : i < c
  · simp [down, old, h]
  · have h' : ¬ i + 1 < c := by omega
    simp [down, old, h, h']

theorem contract_len {F : Formula} {c : ℕ} (hc : c < F.length) (u v : ℕ) :
    (contract F c u v).length = F.length - 1 := by simp [contract, List.length_eraseIdx_of_lt hc]

theorem contract_row {F : Formula} {c u v i : ℕ}
    (hi : i < (contract F c u v).length) :
    row (contract F c u v) i = (row F (old c i)).map
      (fun l => if l / 2 = u then 2 * v + l % 2 else l) := by
  have hir : i < (F.eraseIdx c).length := by simpa [contract] using hi
  unfold row contract
  rw [map_get _ _ [] [] hir, List.getD_eq_getElem _ _ hir, List.getElem_eraseIdx hir]
  unfold old
  split <;> rw [List.getD_eq_getElem]

theorem contract_arity {F : Formula} {c u v i : ℕ} (hi : i < (contract F c u v).length) :
    arity (contract F c u v) i = arity F (old c i) := by
  change (row (contract F c u v) i).length = _
  rw [contract_row hi, List.length_map]

theorem contract_code {F : Formula} {c u v i j : ℕ} (hi : i < (contract F c u v).length)
    (hj : j < arity (contract F c u v) i) :
    var (contract F c u v) i j = ren u v (var F (old c i) j) ∧
    bit (contract F c u v) i j = bit F (old c i) j := by
  have hp := contract_arity hi ▸ hj
  change ((row (contract F c u v) i).getD j 0 / 2 = _) ∧
    ((row (contract F c u v) i).getD j 0 % 2 = _)
  rw [contract_row hi, map_get _ _ 0 0 hp]
  unfold ren
  change (if var F (old c i) j = u then 2 * v + bit F (old c i) j else code F (old c i) j) / 2 = _ ∧ _
  by_cases e : var F (old c i) j = u
  · simp only [ite_eq_left e]
    exact ⟨quotient _ _ (Nat.mod_lt _ (by decide)), remainder _ _ (Nat.mod_lt _ (by decide))⟩
  · rw [ite_eq_right e, ite_eq_right e]
    exact ⟨rfl, rfl⟩

theorem link_data {F : Formula} {c u v : ℕ} (hl : row F c = [2 * u + 1, 2 * v]) :
    arity F c = 2 ∧ var F c 0 = u ∧ var F c 1 = v ∧ bit F c 0 = 1 ∧ bit F c 1 = 0 := by
  unfold arity var bit code
  rw [hl]
  simp <;> omega

theorem link {F : Formula} {c u v : ℕ} (hl : row F c = [2 * u + 1, 2 * v]) (P : Rows) (A : ℕ → Bool) :
    Good F P A c ↔ A (P c 0) = A (P c 1) := by
  obtain ⟨L, _, _, e₀, e₁⟩ := link_data hl
  have E : ∀ a b : Bool, (a != (1 == (1 : ℕ))) ≠ (b != (0 == (1 : ℕ))) ↔ a = b := by decide
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    have hp' : p = 0 ∨ p = 1 := by omega
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · contradiction
    · rw [e₀, e₁] at h
      exact (E _ _).mp h
    · rw [e₁, e₀] at h
      exact (E _ _).mp h.symm
    · contradiction
  · intro h
    refine ⟨0, by omega, 1, by omega, ?_⟩
    rw [e₀, e₁]
    exact (E _ _).mpr h

def merge (a b x : ℕ) := down a (ren a b x)

theorem merge_old (a b x : ℕ) : merge a b (old a x) = x := by
  rw [merge, ren, if_neg (old_ne _ _), down_old]

theorem merge_other {a b x : ℕ} (h : x ≠ a) :
    old a (merge a b x) = x := by rw [merge, ren, if_neg h, old_down h]

theorem merge_pair (a b : ℕ) : merge a b a = merge a b b := by
  unfold merge ren
  split <;> split <;> simp_all

theorem forward {F : Formula} {c u v : ℕ} (hc : c < F.length)
    (hl : row F c = [2 * u + 1, 2 * v]) (huv : u ≠ v) (Hmin : Minimal F)
    {g : ℕ → ℕ} {P : Rows} (H : Rep F g P) :
    ∃ h Q, Rep (contract F c u v) h Q ∧
      ∃ w, (holds F (contract F c u v) c Q w u ∧ holds F (contract F c u v) c Q w v) ∧
        ∀ y, (holds F (contract F c u v) c Q y u ∧ holds F (contract F c u v) c Q y v) → y = w := by
  let R := contract F c u v
  let a := P c 0
  let b := P c 1
  obtain ⟨Lc, v₀, v₁, _, _⟩ := link_data hl
  have h₀ := H.labels c hc 0 (by omega)
  have h₁ := H.labels c hc 1 (by omega)
  have ga : g a = u := h₀.2.trans v₀
  have gb : g b = v := h₁.2.trans v₁
  have ha : a < F.length := h₀.1
  have hb : b < F.length := h₁.1
  have hab : a ≠ b := fun e => huv (ga.symm.trans (e ▸ gb))
  have hba := Ne.symm hab
  have LR : R.length = F.length - 1 := contract_len hc u v
  have oldR {i : ℕ} (hi : i < R.length) : old c i < F.length := old_lt (by omega)
  let Q : Rows := fun i j => merge a b (P (old c i) j)
  let h : ℕ → ℕ := fun w => ren u v (g (old a w))
  obtain ⟨A, hA⟩ := Hmin c hc
  have dSat (i : ℕ) (hi : i < F.length) (hn : i ≠ c) : Good F P (A ∘ g) i :=
    (good_eq rfl (fun j hj => by rw [Function.comp_apply, (H.labels i hi j hj).2])).mp (hA i hi hn)
  have outside (x : ℕ) (hx : x = a ∨ x = b) :
      ∃ i, i < F.length ∧ i ≠ c ∧ ∃ j, j < arity F i ∧ P i j = x := by
    classical
    by_contra! hh
    let B := Function.update (A ∘ g) x ((A ∘ g) (if x = a then b else a))
    apply H.bad
    refine ⟨B, fun i hi => ?_⟩
    by_cases hn : i = c
    · subst i
      apply (link hl P B).mpr
      change B a = B b
      rcases hx with rfl | rfl
      · simp [B, hab, hba]
      · simp [B, hab, hba]
    · apply (good_eq rfl (A := A ∘ g) (B := B) (P := P) (Q := P) ?_).mp (dSat i hi hn)
      intro j hj
      dsimp only [B]
      rw [Function.update_of_ne (hh i hi hn j hj)]
  have place {i j : ℕ} (hi : i < F.length) (hn : i ≠ c) (hj : j < arity F i) :
      down c i < R.length ∧ j < arity R (down c i) := by
    have hd : down c i < R.length := LR.symm ▸ down_lt hc hi hn
    exact ⟨hd, by rw [contract_arity hd, old_down hn]; exact hj⟩
  have has (x : ℕ)
      (hx : ∃ i, i < F.length ∧ i ≠ c ∧ ∃ j, j < arity F i ∧ P i j = x) :
      holds F R c Q (merge a b x) (g x) := by
    obtain ⟨i, hi, hn, j, hj, e⟩ := hx
    have hp := place hi hn hj
    refine ⟨down c i, hp.1, j, hp.2, ?_, ?_⟩
    · simp only [Q, old_down hn, e]
    · rw [old_down hn, ← (H.labels i hi j hj).2, e]
  refine ⟨h, Q, ⟨?_, ?_, ?_⟩, merge a b b, ⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj
    have hcj := contract_arity hi ▸ hj
    have he := H.labels (old c i) (oldR hi) j hcj
    let x := P (old c i) j
    change x < F.length ∧ g x = _ at he
    have E := (contract_code hi hj).1
    change merge a b x < R.length ∧ ren u v (g (old a (merge a b x))) = var R i j
    rw [E, ← he.2]
    by_cases hx : x = a
    · rw [hx, merge_pair a b, merge_other hba, ga, gb]
      refine ⟨?_, by simp [ren, huv]⟩
      simpa [merge, ren, hba, LR] using down_lt ha hb hba
    · rw [merge_other hx]
      refine ⟨?_, rfl⟩
      simpa [merge, ren, hx, LR] using down_lt ha he.1 hx
  · intro w hw
    let x := old a w
    change w < R.length at hw
    rw [LR] at hw
    have hx : x < F.length := old_lt (by omega)
    have occ : ∃ i, i < F.length ∧ i ≠ c ∧ ∃ j, j < arity F i ∧ P i j = x := by
      by_cases ex : x = b
      · exact ex.symm ▸ outside b (Or.inr rfl)
      · obtain ⟨i, hi, j, hj, e⟩ := H.used x hx
        refine ⟨i, hi, ?_, j, hj, e⟩
        rintro rfl
        have ej : j = 0 ∨ j = 1 := by omega
        rcases ej with rfl | rfl
        · exact old_ne a w e.symm
        · exact ex e.symm
    obtain ⟨i, hi, j, hj, hQ, _⟩ := has x occ
    exact ⟨i, hi, j, hj, hQ.trans (merge_old a b w)⟩
  · rintro ⟨D, hD⟩
    apply H.bad
    let B := D ∘ merge a b
    refine ⟨B, fun i hi => ?_⟩
    by_cases hn : i = c
    · subst i
      exact (link hl P B).mpr (congrArg D (merge_pair a b))
    · have hk : down c i < R.length := LR.symm ▸ down_lt hc hi hn
      apply (good_eq (F := R) (G := F) (P := Q) (Q := P) (A := D) (B := B)
        (k := i) (by rw [contract_arity hk, old_down hn]) ?_).mp (hD _ hk)
      intro j hj
      have e : bit R (down c i) j = bit F (old c (down c i)) j := (contract_code hk hj).2
      simp only [Q, B, Function.comp_apply, e, old_down hn]
  · have e := has a (outside a (Or.inl rfl))
    rw [ga, merge_pair a b] at e
    exact e
  · simpa only [gb] using has b (outside b (Or.inr rfl))
  · intro y hy
    obtain ⟨i, hi, j, hj, hiy, hiu⟩ := hy.1
    obtain ⟨k, hk, l, hl', hky, hkv⟩ := hy.2
    let x := P (old c i) j
    let z := P (old c k) l
    have gx : g x = u := (H.labels _ (oldR hi) _ (contract_arity hi ▸ hj)).2.trans hiu
    have gz : g z = v := (H.labels _ (oldR hk) _ (contract_arity hk ▸ hl')).2.trans hkv
    have hz : z ≠ a := fun e => huv (ga.symm.trans (e ▸ gz))
    change merge a b x = y at hiy
    change merge a b z = y at hky
    by_cases hx : x = a
    · rw [hx, merge_pair] at hiy
      exact hiy.symm
    · have e : x = z := (merge_other hx).symm.trans
        ((congrArg (old a) (hiy.trans hky.symm)).trans (merge_other hz))
      exact (huv (gx.symm.trans (e ▸ gz))).elim

theorem reverse {F : Formula} {c u v : ℕ} (hc : c < F.length)
    (hl : row F c = [2 * u + 1, 2 * v]) (huv : u ≠ v)
    {h : ℕ → ℕ} {Q : Rows} (H : Rep (contract F c u v) h Q) (w : ℕ)
    (hw : holds F (contract F c u v) c Q w u ∧ holds F (contract F c u v) c Q w v)
    (hw' : ∀ y, (holds F (contract F c u v) c Q y u ∧ holds F (contract F c u v) c Q y v) → y = w) :
    ∃ g P, Rep F g P := by
  classical
  let R := contract F c u v
  let n := R.length
  have LR : n = F.length - 1 := contract_len hc u v
  obtain ⟨Lc, v₀, v₁, _, _⟩ := link_data hl
  have hn : n < F.length := by omega
  obtain ⟨i, hi, j, hj, e, ez⟩ := hw.1
  have hwN : w < n := e ▸ (H.labels i hi j hj).1
  have hwv : h w = v := by
    rw [← e, (H.labels i hi j hj).2, (contract_code hi hj).1, ez, ren, if_pos rfl]
  let P : Rows := fun i j =>
    if i = c then (if j = 0 then n else w) else
    let x := Q (down c i) j
    if x = w ∧ var F i j = u then n else x
  let g : ℕ → ℕ := fun x =>
    if x = n ∨ (x ≠ w ∧ holds F R c Q x u) then u else h x
  have gn : g n = u := by simp [g]
  have gw : g w = v := by simp [g, ne_of_lt hwN, hwv]
  refine ⟨g, P, ⟨?_, ?_, ?_⟩⟩
  · intro k hk l hlj
    by_cases hkc : k = c
    · subst k
      have le : l = 0 ∨ l = 1 := by omega
      rcases le with rfl | rfl
      · simpa [P, gn, v₀] using hn
      · simpa [P, gw, v₁] using (lt_trans hwN hn)
    · have hkR : down c k < R.length := by
        change down c k < n
        rw [LR]
        exact down_lt hc hk hkc
      have L : arity R (down c k) = arity F k := by rw [contract_arity hkR, old_down hkc]
      have hjR := L.symm ▸ hlj
      let x := Q (down c k) l
      let z := var F k l
      have hx : x < n := (H.labels _ hkR _ hjR).1
      have he : h x = ren u v z := by
        rw [show h x = var R (down c k) l from (H.labels _ hkR _ hjR).2,
          (contract_code hkR hjR).1, old_down hkc]
      have here (q : ℕ) (hq : z = q) : holds F R c Q x q :=
        ⟨down c k, hkR, l, hjR, rfl, by rw [old_down hkc]; exact hq⟩
      change (if k = c then _ else if x = w ∧ z = u then n else x) < F.length ∧
        g (if k = c then _ else if x = w ∧ z = u then n else x) = z
      rw [ite_eq_right hkc]
      by_cases hxw : x = w
      · by_cases hzu : z = u
        · simp [hxw, hzu, gn, hn]
        · rw [if_neg (fun e => hzu e.2), hxw, gw]
          exact ⟨lt_trans hwN hn, by simpa [hxw, hwv, ren, hzu] using he⟩
      · rw [if_neg (fun e => hxw e.1)]
        refine ⟨lt_trans hx hn, ?_⟩
        by_cases hxu : holds F R c Q x u
        · have hxv : h x = v := by
            obtain ⟨a, ha, b, hb, eq, eb⟩ := hxu
            rw [← eq, (H.labels a ha b hb).2, (contract_code ha hb).1, eb, ren, if_pos rfl]
          have hzv : z ≠ v := fun e => hxw (hw' x ⟨hxu, here v e⟩)
          have hzu : z = u := by
            by_contra nz
            exact hzv (by simpa [hxv, ren, nz] using he.symm)
          simp [g, hxw, hxu, hzu]
        · have hzu : z ≠ u := fun e => hxu (here u e)
          simp [g, ne_of_lt hx, hxu, he, ren, hzu]
  · intro x hx
    by_cases ex : x = n
    · exact ⟨c, hc, 0, by omega, by simp [P, ex]⟩
    by_cases ew : x = w
    · exact ⟨c, hc, 1, by omega, by simp [P, ew]⟩
    have hxN : x < R.length := by change x < n; omega
    obtain ⟨k, hk, l, hl', e⟩ := H.used x hxN
    have hkF : old c k < F.length := old_lt (by change k < n at hk; omega)
    refine ⟨old c k, hkF, l, contract_arity hk ▸ hl', ?_⟩
    simp only [P, if_neg (old_ne _ _), down_old, e, ew, false_and, if_false]
  · rintro ⟨B, hB⟩
    have he := (link hl P B).mp (hB c hc)
    have e : B n = B w := by simpa [P] using he
    apply H.bad
    refine ⟨B, fun k hk => ?_⟩
    have hi : old c k < F.length := old_lt (by change k < n at hk; omega)
    apply (good_eq (F := F) (G := R) (P := P) (Q := Q) (A := B) (B := B)
      (i := old c k) (contract_arity hk).symm ?_).mp (hB (old c k) hi)
    intro j hj
    have hj' := (contract_arity hk).symm ▸ hj
    rw [(contract_code hk hj').2]
    simp only [P, if_neg (old_ne _ _), down_old]
    split
    · rename_i hs
      rw [e, hs.1]
    · rfl

theorem result (F : Formula) (c u v : ℕ) (hc : c < F.length)
    (hl : row F c = [2 * u + 1, 2 * v]) (huv : u ≠ v) (Hmin : Minimal F) :
    (∃ Cp g, Cut Cp F g ∧ Square Cp ∧ Bad Cp) ↔
      (∃ Cq h, Cut Cq (contract F c u v) h ∧ Square Cq ∧ Bad Cq ∧
        ∃ w, (holds F Cq c (var Cq) w u ∧ holds F Cq c (var Cq) w v) ∧
          ∀ w', (holds F Cq c (var Cq) w' u ∧ holds F Cq c (var Cq) w' v) → w' = w) := by
  let R := contract F c u v
  have bridge (Q : Rows) (w z : ℕ) : holds F (built R Q) c (var (built R Q)) w z ↔ holds F R c Q w z := by
    have L := built_len R Q
    constructor
    · rintro ⟨i, hi, j, hj, e, hz⟩
      have hi' : i < R.length := L ▸ hi
      have hj' : j < arity R i := built_arity R Q hi' ▸ hj
      exact ⟨i, hi', j, hj', (built_var R Q hi' hj').symm.trans e, hz⟩
    · rintro ⟨i, hi, j, hj, e, hz⟩
      exact ⟨i, L.symm ▸ hi, j, (built_arity R Q hi).symm ▸ hj, (built_var R Q hi hj).trans e, hz⟩
  constructor
  · rintro ⟨Cp, g, hCut, hSq, hBad⟩
    obtain ⟨h, Q, H, w, hw, uniq⟩ := forward hc hl huv Hmin (of_cut hCut hSq hBad)
    obtain ⟨hC, hS, hB⟩ := to_cut H
    exact ⟨built R Q, h, hC, hS, hB, w, ⟨(bridge Q w u).mpr hw.1, (bridge Q w v).mpr hw.2⟩,
      fun y hy => uniq y ⟨(bridge Q y u).mp hy.1, (bridge Q y v).mp hy.2⟩⟩
  · rintro ⟨Cq, h, hCut, hSq, hBad, w, hw, uniq⟩
    have H := of_cut hCut hSq hBad
    have E (x z : ℕ) : holds F Cq c (var Cq) x z ↔ holds F R c (var Cq) x z := by
      have L (i : ℕ) (hi : i < Cq.length) : arity Cq i = arity R i := by
        simpa only [List.length_map] using congrArg List.length (hCut.2 i hi)
      constructor
      · rintro ⟨i, hi, j, hj, e, hz⟩
        exact ⟨i, hCut.1 ▸ hi, j, L i hi ▸ hj, e, hz⟩
      · rintro ⟨i, hi, j, hj, e, hz⟩
        have hi' : i < Cq.length := hCut.1.symm ▸ hi
        exact ⟨i, hi', j, (L i hi').symm ▸ hj, e, hz⟩
    obtain ⟨g, P, HP⟩ := reverse hc hl huv H w ⟨(E w u).mp hw.1, (E w v).mp hw.2⟩
      (fun y hy => uniq y ⟨(E y u).mpr hy.1, (E y v).mpr hy.2⟩)
    exact ⟨built F P, g, to_cut HP⟩

end PEqualNP.Outside.L_lib_26085_aux

theorem PEqualNP.Outside.L_lib_26085 :
    ∀ (Cl : List (List ℕ)) (c u v : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  let R : List (List ℕ) := (Cl.eraseIdx c).map (fun cl => cl.map (fun l => if l / 2 = u then 2 * v + l % 2 else l))
  let old : ℕ → ℕ := fun k => if k < c then k else k + 1
  let holds : List (List ℕ) → ℕ → ℕ → Prop := fun Cq w z =>
    ∃ k : ℕ, k < Cq.length ∧ ∃ p : ℕ, p < (Cq.getD k []).length ∧
      (Cq.getD k []).getD p 0 / 2 = w ∧ (Cl.getD (old k) []).getD p 0 / 2 = z
  c < Cl.length → Cl.getD c [] = [2 * u + 1, 2 * v] → u ≠ v → minl Cl →
  ((∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) ↔
   (∃ (Cq : List (List ℕ)) (h : ℕ → ℕ), cutting Cq R h ∧ sq Cq ∧ bad Cq ∧
      ∃ w : ℕ, (holds Cq w u ∧ holds Cq w v) ∧ ∀ w' : ℕ, (holds Cq w' u ∧ holds Cq w' v) → w' = w)) := by
  exact PEqualNP.Outside.L_lib_26085_aux.result
