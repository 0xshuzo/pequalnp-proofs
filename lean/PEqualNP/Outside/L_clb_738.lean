import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Embedding

namespace PEqualNP.Outside.L_clb_738

theorem swap_core {n l g : ℕ} (f : Finset (Fin n) → Prop)
    (hm : ∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (x y P N : Finset (Fin n)) (hx : x.card = l) (hy : y.card = l+g)
    (hxy : (x \ y).card = 1) (hfy : ¬ f y)
    (hP : P ⊆ x) (hN : Disjoint N x) (hPy : P ⊆ y)
    (ht : ∀ s, P ⊆ s → Disjoint N s → s.card = l → f s) : y \ N = x ∩ y := by
  classical
  have hc : (x ∩ y).card + 1 = l := by
    have := Finset.card_sdiff_add_card_inter x y
    omega
  apply Finset.Subset.antisymm
  · intro b hb
    obtain ⟨hby, hbN⟩ := Finset.mem_sdiff.mp hb
    by_cases hbx : b ∈ x
    · exact Finset.mem_inter.mpr ⟨hbx, hby⟩
    · exfalso
      let s := insert b (x ∩ y)
      have hs : s ⊆ y := by
        intro i hi
        rcases Finset.mem_insert.mp hi with h | h
        · simpa [h] using hby
        · exact (Finset.mem_inter.mp h).2
      have hps : P ⊆ s := by
        intro i hi
        exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hP hi, hPy hi⟩)
      have hns : Disjoint N s := by
        apply Finset.disjoint_left.mpr
        intro i hi his
        rcases Finset.mem_insert.mp his with h | h
        · exact hbN (h ▸ hi)
        · exact Finset.disjoint_left.mp hN hi (Finset.mem_inter.mp h).1
      have hsc : s.card = l := by
        dsimp [s]
        rw [Finset.card_insert_of_notMem (by simp [hbx])]
        omega
      exact hfy (hm s y hs (by omega) (by omega) (ht s hps hns hsc))
  · intro b hb
    obtain ⟨hbx, hby⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_sdiff.mpr ⟨hby, fun hbN => Finset.disjoint_left.mp hN hbN hbx⟩

noncomputable def checksum {n : ℕ} (x : Finset (Fin n)) : ZMod (n+1) :=
  ∑ i ∈ x, (i.val : ZMod (n+1))

theorem checksum_recover {n : ℕ} (x y : Finset (Fin n)) (a : Fin n)
    (ha : x \ y = {a}) : checksum x - checksum (x ∩ y) = (a.val : ZMod (n+1)) := by
  classical
  have h : Disjoint (x \ y) (x ∩ y) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have hu : (x \ y) ∪ (x ∩ y) = x := by ext i; simp
  have he := Finset.sum_union h (f := fun i : Fin n => (i.val : ZMod (n+1)))
  rw [hu, ha] at he
  simp only [Finset.sum_singleton] at he
  unfold checksum
  exact sub_eq_iff_eq_add.mpr he

end PEqualNP.Outside.L_clb_738


namespace PEqualNP.Outside.L_clb_738
noncomputable def run {n : ℕ} (q : ℕ → Fin n) (S : Finset (Fin n)) : ℕ → ℕ
 | 0 => 1
 | t+1 => 2 * run q S t + if q (run q S t) ∈ S then 1 else 0

noncomputable def path {n : ℕ} (D : ℕ) (q : ℕ → Fin n) (S : Finset (Fin n)) (t : Fin D) : Bool :=
  decide (q (run q S t) ∈ S)

def node (D : ℕ) (w : Fin D → Bool) : ℕ → ℕ
 | 0 => 1
 | t+1 => 2 * node D w t + if h : t < D then (if w ⟨t,h⟩ then 1 else 0) else 0

theorem run_bounds {n : ℕ} (q : ℕ → Fin n) (S : Finset (Fin n)) (t : ℕ) :
    2^t ≤ run q S t ∧ run q S t < 2^(t+1) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    simp only [run, pow_succ]
    split <;> omega

theorem node_path {n D : ℕ} (q : ℕ → Fin n) (S : Finset (Fin n)) :
    ∀ t, t ≤ D → node D (path D q S) t = run q S t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h : t < D := by omega
    simp [node, run, h, ih (by omega), path]

def positive {n D : ℕ} (q : ℕ → Fin n) (w : Fin D → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ t : Fin D, w t = true ∧ q (node D w t) = i)

def negative {n D : ℕ} (q : ℕ → Fin n) (w : Fin D → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ t : Fin D, w t = false ∧ q (node D w t) = i)

theorem path_positive {n D : ℕ} (q : ℕ → Fin n) (S : Finset (Fin n)) :
    positive q (path D q S) ⊆ S := by
  intro i hi
  obtain ⟨t, ht, rfl⟩ := (Finset.mem_filter.mp hi).2
  rw [node_path q S t (by omega)]
  simpa [path] using ht

theorem path_negative {n D : ℕ} (q : ℕ → Fin n) (S : Finset (Fin n)) :
    Disjoint (negative q (path D q S)) S := by
  apply Finset.disjoint_left.mpr
  intro i hi hs
  obtain ⟨t, ht, rfl⟩ := (Finset.mem_filter.mp hi).2
  rw [node_path q S t (by omega)] at hs
  simpa [path, hs] using ht

theorem term_node {n D : ℕ} (q : ℕ → Fin n) (w : Fin D → Bool) (S : Finset (Fin n))
    (hp : positive q w ⊆ S) (hn : Disjoint (negative q w) S) :
    ∀ t, t ≤ D → run q S t = node D w t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h : t < D := by omega
    have hq : (q (node D w t) ∈ S) ↔ w ⟨t,h⟩ = true := by
      constructor
      · intro hs
        cases hw : w ⟨t,h⟩ with
        | true => rfl
        | false =>
          exfalso
          apply Finset.disjoint_left.mp hn _ hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t,h⟩, hw, rfl⟩⟩
      · intro hw
        apply hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t,h⟩, hw, rfl⟩⟩
    simp only [run, node, dif_pos h, ih (by omega), hq]

theorem tree_leaf {n D : ℕ} (q : ℕ → Fin n) (lb : ℕ → Prop)
    (val : Finset (Fin n) → ℕ → Prop)
    (ht : ∀ S j, 1 ≤ j → j < 2^D →
      (val S j ↔ ((q j ∈ S ∧ val S (2*j+1)) ∨ (q j ∉ S ∧ val S (2*j)))))
    (hl : ∀ S j, 2^D ≤ j → j < 2^(D+1) → (val S j ↔ lb j))
    (S : Finset (Fin n)) : val S 1 ↔ lb (run q S D) := by
  have descend : ∀ t, t ≤ D → (val S 1 ↔ val S (run q S t)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      have htD : t < D := by omega
      have hp : 2^(t+1) ≤ 2^D := Nat.pow_le_pow_right (by decide) (by omega)
      have hb := run_bounds q S t
      have hpos : 1 ≤ run q S t := (Nat.one_le_pow t 2 (by decide)).trans hb.1
      have hv := ht S (run q S t) hpos (by omega)
      rw [ih (by omega), hv]
      by_cases hq : q (run q S t) ∈ S <;> simp [run, hq]
  exact (descend D le_rfl).trans (hl S _ (run_bounds q S D).1 (run_bounds q S D).2)

theorem term_preserves {n D : ℕ} (q : ℕ → Fin n) (lb : ℕ → Prop)
    (val : Finset (Fin n) → ℕ → Prop)
    (ht : ∀ S j, 1 ≤ j → j < 2^D →
      (val S j ↔ ((q j ∈ S ∧ val S (2*j+1)) ∨ (q j ∉ S ∧ val S (2*j)))))
    (hl : ∀ S j, 2^D ≤ j → j < 2^(D+1) → (val S j ↔ lb j))
    (x s : Finset (Fin n)) (hx : val x 1)
    (hp : positive q (path D q x) ⊆ s) (hn : Disjoint (negative q (path D q x)) s) : val s 1 := by
  rw [tree_leaf q lb val ht hl] at hx ⊢
  rw [term_node q _ s hp hn D le_rfl, node_path q x D le_rfl]
  exact hx
end PEqualNP.Outside.L_clb_738

namespace PEqualNP.Outside.L_clb_738

theorem encoder_exists (n : ℕ) : ∃ enc : ZMod (n+1) → (Fin (Nat.clog 2 (n+1)) → Bool),
    Function.Injective enc := by
  classical
  let k := Nat.clog 2 (n+1)
  have h : Fintype.card (ZMod (n+1)) ≤ Fintype.card (Fin k → Bool) := by
    simpa [k] using Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  let e := (Fintype.equivFin (ZMod (n+1))).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin (Fin k → Bool)).symm.toEmbedding)
  exact ⟨e, e.injective⟩

noncomputable def asFin {n : ℕ} (hn : 1 ≤ n) (z : ZMod (n+1)) : Fin n :=
  if h : z.val < n then ⟨z.val,h⟩ else ⟨0,by omega⟩

theorem asFin_cast {n : ℕ} (hn : 1 ≤ n) (a : Fin n) : asFin hn (a.val : ZMod (n+1)) = a := by
  have h : a.val < n+1 := by omega
  simp [asFin, ZMod.val_natCast_of_lt h, a.isLt]

noncomputable def answer {n D : ℕ} (hn : 1 ≤ n) (q : ℕ → Fin n)
    (w : Fin D → Bool) (y : Finset (Fin n)) (z : ZMod (n+1)) : Fin n :=
  if h : (positive q w \ y).Nonempty then h.choose
  else asFin hn (z - checksum (y \ negative q w))

theorem answer_correct {n l g D : ℕ} (hn : 1 ≤ n) (f : Finset (Fin n) → Prop)
    (q : ℕ → Fin n) (lb : ℕ → Prop) (val : Finset (Fin n) → ℕ → Prop)
    (hm : ∀ s s', s ⊆ s' → l ≤ s.card → s'.card ≤ l+g → f s → f s')
    (ht : ∀ S j, 1 ≤ j → j < 2^D →
      (val S j ↔ ((q j ∈ S ∧ val S (2*j+1)) ∨ (q j ∉ S ∧ val S (2*j)))))
    (hl : ∀ S j, 2^D ≤ j → j < 2^(D+1) → (val S j ↔ lb j))
    (hf : ∀ S, l ≤ S.card → S.card ≤ l+g → (val S 1 ↔ f S))
    (x y : Finset (Fin n)) (hx : x.card=l) (hy : y.card=l+g)
    (hfx : f x) (hfy : ¬ f y) (hxy : (x \ y).card=1) :
    answer hn q (path D q x) y (checksum x) ∈ x ∧
      answer hn q (path D q x) y (checksum x) ∉ y := by
  classical
  unfold answer
  split
  · rename_i h
    have hh := h.choose_spec
    exact ⟨path_positive q x (Finset.mem_sdiff.mp hh).1, (Finset.mem_sdiff.mp hh).2⟩
  · rename_i h
    have hpy : positive q (path D q x) ⊆ y := by
      intro i hi
      by_contra hiy
      exact h ⟨i, Finset.mem_sdiff.mpr ⟨hi,hiy⟩⟩
    have he := swap_core f hm x y (positive q (path D q x)) (negative q (path D q x))
      hx hy hxy hfy (path_positive q x) (path_negative q x) hpy (by
        intro s hp hn hs
        apply (hf s (by omega) (by omega)).mp
        exact term_preserves q lb val ht hl x s ((hf x (by omega) (by omega)).mpr hfx) hp hn)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hxy
    rw [he, checksum_recover x y a ha, asFin_cast]
    have hmem : a ∈ x \ y := by rw [ha]; simp
    exact Finset.mem_sdiff.mp hmem

noncomputable def transcript {n D k : ℕ}
    (enc : ZMod (n+1) → Fin k → Bool) (hn : 1 ≤ n) (q : ℕ → Fin n)
    (x y : Finset (Fin n)) (t : Fin (D+k+k)) : Bool :=
  if h : t.val < D then path D q x ⟨t.val,h⟩
  else if h' : t.val < D+k then enc (checksum x) ⟨t.val-D,by omega⟩
  else enc ((answer hn q (path D q x) y (checksum x)).val : ZMod (n+1)) ⟨t.val-(D+k),by omega⟩

noncomputable def output {n D k : ℕ} (enc : ZMod (n+1) → Fin k → Bool)
    (hn : 1 ≤ n) (w : Fin (D+k+k) → Bool) : Fin n :=
  asFin hn (Function.invFun enc (fun i => w ⟨D+k+i.val,by omega⟩))

theorem output_transcript {n D k : ℕ} (enc : ZMod (n+1) → Fin k → Bool)
    (he : Function.Injective enc) (hn : 1 ≤ n) (q : ℕ → Fin n) (x y : Finset (Fin n)) :
    output enc hn (transcript (D:=D) enc hn q x y) = answer hn q (path D q x) y (checksum x) := by
  have hd : (fun i : Fin k => transcript (D:=D) enc hn q x y ⟨D+k+i.val,by omega⟩) =
      enc ((answer hn q (path D q x) y (checksum x)).val : ZMod (n+1)) := by
    funext i
    have h1 : ¬ D+k+i.val < D := by omega
    have h2 : ¬ D+k+i.val < D+k := by omega
    simp [transcript, h1, h2]
  unfold output
  rw [hd, Function.leftInverse_invFun he]
  exact asFin_cast hn _

theorem protocol {n D k : ℕ} (enc : ZMod (n+1) → Fin k → Bool)
    (he : Function.Injective enc) (hn : 1 ≤ n) (q : ℕ → Fin n) :
    ∀ t : Fin (D+k+k), ∀ w : Fin (D+k+k) → Bool,
    (∀ x y y' : Finset (Fin n), (∀ u < t, transcript enc hn q x y u = w u) →
      (∀ u < t, transcript enc hn q x y' u = w u) → transcript enc hn q x y t = transcript enc hn q x y' t) ∨
    (∀ x x' y : Finset (Fin n), (∀ u < t, transcript enc hn q x y u = w u) →
      (∀ u < t, transcript enc hn q x' y u = w u) → transcript enc hn q x y t = transcript enc hn q x' y t) := by
  intro t w
  by_cases hfirst : t.val < D+k
  · left
    intro x y y' _ _
    by_cases h : t.val < D <;> simp [transcript, h, hfirst]
  · right
    intro x x' y hx hx'
    have hp : path D q x = path D q x' := by
      funext i
      let u : Fin (D+k+k) := ⟨i.val,by omega⟩
      have hu : u < t := by dsimp [u]; change i.val < t.val; omega
      have hh := (hx u hu).trans (hx' u hu).symm
      simpa [transcript, u, i.isLt] using hh
    have hc : checksum x = checksum x' := by
      apply he
      funext i
      let u : Fin (D+k+k) := ⟨D+i.val,by omega⟩
      have hu : u < t := by dsimp [u]; change D+i.val < t.val; omega
      have hh := (hx u hu).trans (hx' u hu).symm
      have h1 : ¬ D+i.val < D := by omega
      have h2 : D+i.val < D+k := by omega
      simpa [transcript, u, h1, h2] using hh
    have hD : ¬ t.val < D := by omega
    simp [transcript, hD, hfirst, hp, hc]
end PEqualNP.Outside.L_clb_738

theorem PEqualNP.Outside.L_clb_738 : (∀ (n l g D : ℕ) (f : Finset (Fin n) → Prop) (q : ℕ → Fin n) (lb : ℕ → Prop)
    (val : Finset (Fin n) → ℕ → Prop), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((q j ∈ S ∧ val S (2 * j + 1)) ∨ (q j ∉ S ∧ val S (2 * j))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ lb j)) →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ D + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y) := by
  intro n l g D f q lb val hn hg hm ht hl hf
  obtain ⟨enc, he⟩ := PEqualNP.Outside.L_clb_738.encoder_exists n
  refine ⟨D + Nat.clog 2 (n+1) + Nat.clog 2 (n+1),
    PEqualNP.Outside.L_clb_738.transcript (D:=D) enc hn q,
    PEqualNP.Outside.L_clb_738.output enc hn, by omega,
    PEqualNP.Outside.L_clb_738.protocol enc he hn q, ?_⟩
  intro x y hx hy hfx hfy hxy
  rw [PEqualNP.Outside.L_clb_738.output_transcript enc he hn q]
  exact PEqualNP.Outside.L_clb_738.answer_correct hn f q lb val hm ht hl hf x y hx hy hfx hfy hxy
