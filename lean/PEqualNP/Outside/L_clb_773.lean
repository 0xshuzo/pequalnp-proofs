import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_773_aux

open Finset

theorem bch_core {F : Type*} [Field F] [CharP F 2] [DecidableEq F] (t : ℕ) (T : Finset F)
    (h0 : (0 : F) ∉ T) (hc : T.card ≤ 2 * t)
    (hs : ∀ i < t, ∑ v ∈ T, v ^ (2 * i + 1) = 0) : T = ∅ := by
  have hall : ∀ j, 1 ≤ j → j ≤ 2 * t → ∑ v ∈ T, v ^ j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hj2
      rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hi1 : 1 ≤ i := by omega
        have h1 := ih i (by omega) hi1 (by omega)
        have : ∑ v ∈ T, v ^ j = (∑ v ∈ T, v ^ i) ^ 2 := by
          rw [sum_pow_char]
          refine sum_congr rfl fun v _ => ?_
          rw [← pow_mul, hi]; ring_nf
        rw [this, h1]; ring
      · exact hi ▸ hs i (by omega)
  by_contra hne
  have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  set c := T.card
  let e : T ≃ Fin c := T.equivFin
  let f : Fin c → F := fun i => (e.symm i).1
  have hf : Function.Injective f := by
    intro a b hab
    exact e.symm.injective (Subtype.ext hab)
  have hz : f = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have := hall (i + 1) (by omega) (by omega)
    rw [← this, ← Finset.sum_coe_sort T]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, pow_succ, mul_comm]
  have : f ⟨0, hpos⟩ ∈ T := (e.symm ⟨0, hpos⟩).2
  rw [hz] at this
  exact h0 this

theorem code_exists {α : Type*} [DecidableEq α] (k t : ℕ) (N : Finset α) (hN : N.card ≤ k) :
    ∃ h : Finset α → (Fin (t * Nat.clog 2 (k + 1)) → Bool), ∀ A A' : Finset α, A ⊆ N → A' ⊆ N →
      (symmDiff A A').card ≤ 2 * t → h A = h A' → A = A' := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨fun _ _ => false, fun A A' hA hA' _ _ => ?_⟩
    have : N = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    rw [Finset.subset_empty.mp hA, Finset.subset_empty.mp hA']
  set m := Nat.clog 2 (k + 1) with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (k + 1)
    rw [← hm, h0] at this
    simp at this; omega
  have hkm : k + 1 ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) _
  let F := GaloisField 2 m
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 m hm0

  have hlab : ∃ lab : α → F, (∀ a ∈ N, lab a ≠ 0) ∧ Set.InjOn lab N := by
    have hle : Fintype.card N ≤ Fintype.card {v : F // v ≠ 0} := by
      rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun a => if ha : a ∈ N then (emb ⟨a, ha⟩).1 else 0, ?_, ?_⟩
    · intro a ha; show (if ha : a ∈ N then _ else _) ≠ 0; rw [dif_pos ha]; exact (emb ⟨a, ha⟩).2
    · intro a ha b hb hab
      have ha' : a ∈ N := ha
      have hb' : b ∈ N := hb
      change (if ha : a ∈ N then _ else _) = (if hb : b ∈ N then _ else _) at hab
      rw [dif_pos ha', dif_pos hb'] at hab
      have := emb.injective (Subtype.ext hab)
      simpa using this
  obtain ⟨lab, hlab0, hlabi⟩ := hlab
  let syn : Finset α → (Fin t → F) := fun A i => ∑ a ∈ A, lab a ^ (2 * (i : ℕ) + 1)
  have hcardeq : Fintype.card (Fin t → F) = Fintype.card (Fin (t * m) → Bool) := by
    simp [hcard, ← pow_mul, mul_comm]
  let enc : (Fin t → F) ≃ (Fin (t * m) → Bool) := Fintype.equivOfCardEq hcardeq
  refine ⟨fun A => enc (syn A), fun A A' hA hA' hd heq => ?_⟩
  have hs : syn A = syn A' := enc.injective heq

  have hT : ∀ i < t, ∑ v ∈ (symmDiff A A').image lab, v ^ (2 * i + 1) = 0 := by
    intro i hi
    have hinj : Set.InjOn lab (symmDiff A A' : Finset α) := by
      intro a ha b hb
      have hsub : symmDiff A A' ⊆ N := by
        intro z hz
        rcases Finset.mem_symmDiff.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hA h1
        · exact hA' h1
      exact hlabi (hsub ha) (hsub hb)
    rw [Finset.sum_image hinj]
    have e1 := congrFun hs ⟨i, hi⟩
    simp only [syn] at e1
    have hsplitA := Finset.sum_sdiff (s₁ := A ∩ A') (s₂ := A) (f := fun a => lab a ^ (2 * i + 1))
      Finset.inter_subset_left
    have hsplitA' := Finset.sum_sdiff (s₁ := A ∩ A') (s₂ := A') (f := fun a => lab a ^ (2 * i + 1))
      Finset.inter_subset_right
    have hdisj : Disjoint (A \ (A ∩ A')) (A' \ (A ∩ A')) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2
      exact h1.2 ⟨h1.1, h2.1⟩
    have hsd : symmDiff A A' = (A \ (A ∩ A')) ∪ (A' \ (A ∩ A')) := by
      ext z; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsd, Finset.sum_union hdisj]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have key : ∀ u : F, u + u = 0 := fun u => by rw [← two_mul, h2, zero_mul]
    have : (∑ x ∈ A \ (A ∩ A'), lab x ^ (2 * i + 1)) + (∑ x ∈ A' \ (A ∩ A'), lab x ^ (2 * i + 1))
        + ((∑ x ∈ A ∩ A', lab x ^ (2 * i + 1)) + (∑ x ∈ A ∩ A', lab x ^ (2 * i + 1))) = 0 := by
      have : (∑ x ∈ A \ (A ∩ A'), lab x ^ (2 * i + 1)) + (∑ x ∈ A ∩ A', lab x ^ (2 * i + 1))
          + ((∑ x ∈ A' \ (A ∩ A'), lab x ^ (2 * i + 1)) + (∑ x ∈ A ∩ A', lab x ^ (2 * i + 1)))
          = 0 := by
        rw [hsplitA, hsplitA', e1, key]
      rw [← this]; ring
    rwa [key, add_zero] at this
  have h0 : (0 : F) ∉ (symmDiff A A').image lab := by
    intro hm
    obtain ⟨z, hz, hz0⟩ := Finset.mem_image.mp hm
    rcases Finset.mem_symmDiff.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hlab0 z (hA h1) hz0
    · exact hlab0 z (hA' h1) hz0
  have hc : ((symmDiff A A').image lab).card ≤ 2 * t := le_trans Finset.card_image_le hd
  have hemp := bch_core t _ h0 hc hT
  rw [Finset.image_eq_empty, Finset.symmDiff_eq_empty] at hemp
  exact hemp

structure Par (n : ℕ) where
  g : ℕ
  d1 : ℕ
  d2 : ℕ
  S : ℕ
  c : ℕ
  op : ℕ → Prop
  val : Finset (Fin (n + 1)) → ℕ → Prop
  lit : ℕ → Fin (n + 1)
  Nf : ℕ → Finset (Fin (n + 1))
  cd : ℕ → Finset (Fin (n + 1)) → Fin S → Bool
  e : Fin (n + 1) → (Fin c → Bool)

def rd (w : List Bool) (u : ℕ) : Bool := w.getD u false

def walkNode (r : ℕ) (b : ℕ → Bool) : ℕ → ℕ
  | 0 => r
  | s + 1 => 2 * walkNode r b s + (if b s then 1 else 0)

theorem walkNode_congr (r : ℕ) (b b' : ℕ → Bool) (s : ℕ) (h : ∀ i < s, b i = b' i) :
    walkNode r b s = walkNode r b' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [walkNode]
    rw [ih (fun i hi => h i (by omega)), h s (by omega)]

theorem walkNode_bounds (r : ℕ) (b : ℕ → Bool) (s : ℕ) :
    r * 2 ^ s ≤ walkNode r b s ∧ walkNode r b s < (r + 1) * 2 ^ s := by
  induction s with
  | zero => simp [walkNode]
  | succ s ih =>
    simp only [walkNode, pow_succ]
    split <;> constructor <;> nlinarith [ih.1, ih.2]

theorem walkNode_inv (r : ℕ) (b : ℕ → Bool) (m : ℕ) (Q : ℕ → ℕ → Prop) (h0 : Q 0 r)
    (hs : ∀ s < m, Q s (walkNode r b s) →
      Q (s + 1) (2 * walkNode r b s + (if b s then 1 else 0))) : Q m (walkNode r b m) := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    exact hs m (by omega) (ih fun s hs' => hs s (by omega))

noncomputable section
open Classical

def sig {n : ℕ} (s : Finset (Fin (n + 1))) : Fin (n + 1) := ∑ i ∈ s, i
def topNode (w : List Bool) : ℕ := walkNode 1 (rd w) w.length

namespace Par
variable {n : ℕ} (P : Par n)

def P2 : ℕ := P.d1 + P.S
def P3 : ℕ := P.d1 + P.S + 1
def P4 : ℕ := P.d1 + P.S + 1 + P.d2
def P5 : ℕ := P.d1 + P.S + 1 + P.d2 + P.c
def dd : ℕ := P.d1 + P.S + 1 + P.d2 + P.c + P.c

def rootOf (w : List Bool) : ℕ := walkNode 1 (rd w) P.d1
def synOf (w : List Bool) : Fin P.S → Bool := fun i => rd w (P.d1 + i)
def codeN (r : ℕ) (A : Finset (Fin (n + 1))) (i : ℕ) : Bool :=
  if h : i < P.S then P.cd r A ⟨i, h⟩ else false
def encN (v : Fin (n + 1)) (i : ℕ) : Bool := if h : i < P.c then P.e v ⟨i, h⟩ else false
def decN (b : ℕ → Bool) : Fin (n + 1) := Function.invFun P.e (fun i : Fin P.c => b i)

def decA (r : ℕ) (msg : Fin P.S → Bool) (y : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Classical.epsilon (fun A' => A' ⊆ P.Nf r ∧ P.cd r A' = msg ∧ (A' \ (y ∩ P.Nf r)).card ≤ 1 ∧
    ((y ∩ P.Nf r) \ A').card ≤ P.g + 1)
def decB (r : ℕ) (msg : Fin P.S → Bool) (x : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Classical.epsilon (fun B' => B' ⊆ P.Nf r ∧ P.cd r B' = msg ∧ ((x ∩ P.Nf r) \ B').card ≤ 1 ∧
    (B' \ (x ∩ P.Nf r)).card ≤ P.g + 1)
def DBg (r : ℕ) (msg : Fin P.S → Bool) (y : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  (y ∩ P.Nf r) \ P.decA r msg y
def DAg (r : ℕ) (msg : Fin P.S → Bool) (x : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  P.decB r msg x \ (x ∩ P.Nf r)
def XAg (r : ℕ) (msg : Fin P.S → Bool) (x : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  if P.op 1 then x ∪ P.DAg r msg x else x
def YBg (r : ℕ) (msg : Fin P.S → Bool) (y : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  if P.op 1 then y else y \ P.DBg r msg y

def subNode (w : List Bool) : ℕ :=
  walkNode (P.rootOf w) (fun i => rd w (P.P3 + i)) (w.length - P.P3)

def spk (w : List Bool) : Bool :=
  if w.length < P.d1 then !decide (P.op (topNode w))
  else if w.length < P.P2 then !decide (P.op 1)
  else if w.length = P.P2 then decide (P.op 1)
  else if w.length < P.P4 then !decide (P.op (P.subNode w))
  else if w.length < P.P5 then !decide (P.op 1)
  else decide (P.op 1)

def mA (w : List Bool) (x : Finset (Fin (n + 1))) : Bool :=
  if w.length < P.d1 then decide (¬ P.val x (2 * topNode w))
  else if w.length < P.P2 then P.codeN (P.rootOf w) (x ∩ P.Nf (P.rootOf w)) (w.length - P.d1)
  else if w.length = P.P2 then decide ((P.DAg (P.rootOf w) (P.synOf w) x).card = P.g + 1)
  else if w.length < P.P4 then
    decide (¬ P.val (P.XAg (P.rootOf w) (P.synOf w) x) (2 * P.subNode w))
  else if w.length < P.P5 then P.encN (sig x) (w.length - P.P4)
  else P.encN (sig x - (P.decN (fun i => rd w (P.P4 + i)) -
    sig (P.DAg (P.rootOf w) (P.synOf w) x))) (w.length - P.P5)

def mB (w : List Bool) (y : Finset (Fin (n + 1))) : Bool :=
  if w.length < P.d1 then decide (P.val y (2 * topNode w))
  else if w.length < P.P2 then P.codeN (P.rootOf w) (y ∩ P.Nf (P.rootOf w)) (w.length - P.d1)
  else if w.length = P.P2 then decide ((P.DBg (P.rootOf w) (P.synOf w) y).card = P.g + 1)
  else if w.length < P.P4 then
    decide (P.val (P.YBg (P.rootOf w) (P.synOf w) y) (2 * P.subNode w))
  else if w.length < P.P5 then P.encN (sig y) (w.length - P.P4)
  else P.encN (P.decN (fun i => rd w (P.P4 + i)) -
    sig (y \ P.DBg (P.rootOf w) (P.synOf w) y)) (w.length - P.P5)

def step (w : List Bool) (x y : Finset (Fin (n + 1))) : Bool :=
  if P.spk w then P.mA w x else P.mB w y

def runP (Q : Par n) (x y : Finset (Fin (n + 1))) : ℕ → List Bool
  | 0 => []
  | t + 1 => runP Q x y t ++ [Q.step (runP Q x y t) x y]

def tau (x y : Finset (Fin (n + 1))) (t : ℕ) : Bool := P.step (P.runP x y t) x y

def out (v : List Bool) : Fin (n + 1) :=
  if rd v P.P2 then P.decN (fun i => rd v (P.P5 + i))
  else P.lit (walkNode (P.rootOf v) (fun i => rd v (P.P3 + i)) P.d2)

theorem runP_eq (x y : Finset (Fin (n + 1))) (t : ℕ) :
    P.runP x y t = List.ofFn (fun u : Fin t => P.tau x y u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.ofFn_succ_last, runP]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [← ih]; rfl

theorem runP_length (x y : Finset (Fin (n + 1))) (t : ℕ) : (P.runP x y t).length = t := by
  rw [runP_eq]; simp

theorem rd_ofFn {t : ℕ} (f : Fin t → Bool) (u : ℕ) (hu : u < t) :
    rd (List.ofFn f) u = f ⟨u, hu⟩ := by
  simp [rd, List.getD_eq_getElem?_getD, hu]

theorem rd_runP (x y : Finset (Fin (n + 1))) (t u : ℕ) (hu : u < t) :
    rd (P.runP x y t) u = P.tau x y u := by
  rw [runP_eq, rd_ofFn _ _ hu]

section blocks
variable (x y : Finset (Fin (n + 1)))

theorem eP2 : P.P2 = P.d1 + P.S := rfl
theorem eP3 : P.P3 = P.d1 + P.S + 1 := rfl
theorem eP4 : P.P4 = P.d1 + P.S + 1 + P.d2 := rfl
theorem eP5 : P.P5 = P.d1 + P.S + 1 + P.d2 + P.c := rfl
theorem edd : P.dd = P.d1 + P.S + 1 + P.d2 + P.c + P.c := rfl

theorem topNode_runP (t : ℕ) : topNode (P.runP x y t) = walkNode 1 (P.tau x y) t := by
  unfold topNode; rw [P.runP_length]
  exact walkNode_congr _ _ _ _ (fun i hi => P.rd_runP x y t i hi)

theorem rootOf_runP (t : ℕ) (ht : P.d1 ≤ t) :
    P.rootOf (P.runP x y t) = walkNode 1 (P.tau x y) P.d1 := by
  unfold rootOf
  exact walkNode_congr _ _ _ _ (fun i hi => P.rd_runP x y t i (by omega))

theorem synOf_runP (t : ℕ) (ht : P.d1 + P.S ≤ t) :
    P.synOf (P.runP x y t) = fun i : Fin P.S => P.tau x y (P.d1 + i) := by
  funext i; unfold synOf; exact P.rd_runP x y t _ (by omega)

theorem subNode_runP (t : ℕ) (ht : P.P3 ≤ t) :
    P.subNode (P.runP x y t) = walkNode (walkNode 1 (P.tau x y) P.d1)
      (fun i => P.tau x y (P.P3 + i)) (t - P.P3) := by
  unfold subNode
  rw [P.rootOf_runP x y t (by rw [eP3] at ht; omega), P.runP_length]
  exact walkNode_congr _ _ _ _ (fun i hi => P.rd_runP x y t _ (by omega))

theorem decN_runP (t : ℕ) (ht : P.P4 + P.c ≤ t) :
    P.decN (fun i => rd (P.runP x y t) (P.P4 + i)) = P.decN (fun i => P.tau x y (P.P4 + i)) := by
  unfold decN
  congr 1; funext i
  exact P.rd_runP x y t _ (by have := i.2; omega)

theorem tau_top (t : ℕ) (ht : t < P.d1) :
    P.tau x y t = if P.op (walkNode 1 (P.tau x y) t) then
      decide (P.val y (2 * walkNode 1 (P.tau x y) t))
      else decide (¬ P.val x (2 * walkNode 1 (P.tau x y) t)) := by
  rw [show P.tau x y _ = P.step (P.runP x y _) x y from rfl]
  unfold step spk mA mB
  simp only [P.runP_length, if_pos ht, P.topNode_runP]
  by_cases h : P.op (walkNode 1 (P.tau x y) t) <;> simp [h]

theorem tau_syn (i : ℕ) (hi : i < P.S) :
    P.tau x y (P.d1 + i) = if P.op 1 then
      P.codeN (walkNode 1 (P.tau x y) P.d1) (y ∩ P.Nf (walkNode 1 (P.tau x y) P.d1)) i
      else P.codeN (walkNode 1 (P.tau x y) P.d1) (x ∩ P.Nf (walkNode 1 (P.tau x y) P.d1)) i := by
  have h1 : ¬ (P.d1 + i < P.d1) := by omega
  have h2 : P.d1 + i < P.P2 := by rw [eP2]; omega
  rw [show P.tau x y _ = P.step (P.runP x y _) x y from rfl]
  unfold step spk mA mB
  simp only [P.runP_length, if_neg h1, if_pos h2, P.rootOf_runP x y _ (by omega : P.d1 ≤ P.d1 + i),
    Nat.add_sub_cancel_left]
  by_cases h : P.op 1 <;> simp [h]

theorem tau_flag :
    P.tau x y P.P2 = if P.op 1 then
      decide ((P.DAg (walkNode 1 (P.tau x y) P.d1) (fun i : Fin P.S => P.tau x y (P.d1 + i)) x).card = P.g + 1)
      else decide ((P.DBg (walkNode 1 (P.tau x y) P.d1) (fun i : Fin P.S => P.tau x y (P.d1 + i)) y).card
        = P.g + 1) := by
  have h1 : ¬ (P.P2 < P.d1) := by rw [eP2]; omega
  have h2 : ¬ (P.P2 < P.P2) := by omega
  rw [show P.tau x y _ = P.step (P.runP x y _) x y from rfl]
  unfold step spk mA mB
  simp only [P.runP_length, if_neg h1, if_neg h2, if_true,
    P.rootOf_runP x y _ (by rw [eP2]; omega : P.d1 ≤ P.P2),
    P.synOf_runP x y _ (by rw [eP2] : P.d1 + P.S ≤ P.P2)]
  by_cases h : P.op 1 <;> simp [h]

theorem tau_sub (s : ℕ) (hs : s < P.d2) :
    P.tau x y (P.P3 + s) =
      if P.op (walkNode (walkNode 1 (P.tau x y) P.d1) (fun i => P.tau x y (P.P3 + i)) s) then
      decide (P.val (P.YBg (walkNode 1 (P.tau x y) P.d1) (fun i : Fin P.S => P.tau x y (P.d1 + i)) y)
        (2 * walkNode (walkNode 1 (P.tau x y) P.d1) (fun i => P.tau x y (P.P3 + i)) s))
      else decide (¬ P.val (P.XAg (walkNode 1 (P.tau x y) P.d1) (fun i : Fin P.S => P.tau x y (P.d1 + i)) x)
        (2 * walkNode (walkNode 1 (P.tau x y) P.d1) (fun i => P.tau x y (P.P3 + i)) s)) := by
  have h1 : ¬ (P.P3 + s < P.d1) := by rw [eP3]; omega
  have h2 : ¬ (P.P3 + s < P.P2) := by rw [eP3, eP2]; omega
  have h3 : ¬ (P.P3 + s = P.P2) := by rw [eP3, eP2]; omega
  have h4 : P.P3 + s < P.P4 := by rw [eP3, eP4]; omega
  have hsub := P.subNode_runP x y (P.P3 + s) (by omega)
  rw [Nat.add_sub_cancel_left] at hsub
  rw [show P.tau x y _ = P.step (P.runP x y _) x y from rfl]
  unfold step spk mA mB
  simp only [P.runP_length, if_neg h1, if_neg h2, if_neg h3, if_pos h4, hsub,
    P.rootOf_runP x y _ (by rw [eP3]; omega : P.d1 ≤ P.P3 + s),
    P.synOf_runP x y _ (by rw [eP3]; omega : P.d1 + P.S ≤ P.P3 + s)]
  split <;> simp_all

theorem tau_sig (i : ℕ) (hi : i < P.c) :
    P.tau x y (P.P4 + i) = if P.op 1 then P.encN (sig y) i else P.encN (sig x) i := by
  have h1 : ¬ (P.P4 + i < P.d1) := by rw [eP4]; omega
  have h2 : ¬ (P.P4 + i < P.P2) := by rw [eP4, eP2]; omega
  have h3 : ¬ (P.P4 + i = P.P2) := by rw [eP4, eP2]; omega
  have h4 : ¬ (P.P4 + i < P.P4) := by omega
  have h5 : P.P4 + i < P.P5 := by rw [eP4, eP5]; omega
  rw [show P.tau x y _ = P.step (P.runP x y _) x y from rfl]
  unfold step spk mA mB
  simp only [P.runP_length, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5,
    Nat.add_sub_cancel_left]
  by_cases h : P.op 1 <;> simp [h]

theorem tau_a (i : ℕ) (hi : i < P.c) :
    P.tau x y (P.P5 + i) = if P.op 1 then
      P.encN (sig x - (P.decN (fun i => P.tau x y (P.P4 + i)) -
        sig (P.DAg (walkNode 1 (P.tau x y) P.d1) (fun i : Fin P.S => P.tau x y (P.d1 + i)) x))) i
      else P.encN (P.decN (fun i => P.tau x y (P.P4 + i)) -
        sig (y \ P.DBg (walkNode 1 (P.tau x y) P.d1) (fun i : Fin P.S => P.tau x y (P.d1 + i)) y)) i := by
  have h1 : ¬ (P.P5 + i < P.d1) := by rw [eP5]; omega
  have h2 : ¬ (P.P5 + i < P.P2) := by rw [eP5, eP2]; omega
  have h3 : ¬ (P.P5 + i = P.P2) := by rw [eP5, eP2]; omega
  have h4 : ¬ (P.P5 + i < P.P4) := by rw [eP5, eP4]; omega
  have h5 : ¬ (P.P5 + i < P.P5) := by omega
  rw [show P.tau x y _ = P.step (P.runP x y _) x y from rfl]
  unfold step spk mA mB
  simp only [P.runP_length, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
    Nat.add_sub_cancel_left,
    P.rootOf_runP x y _ (by rw [eP5]; omega : P.d1 ≤ P.P5 + i),
    P.synOf_runP x y _ (by rw [eP5]; omega : P.d1 + P.S ≤ P.P5 + i),
    P.decN_runP x y _ (by rw [eP5, eP4]; omega : P.P4 + P.c ≤ P.P5 + i)]
  by_cases h : P.op 1 <;> simp [h]

theorem out_eq :
    P.out (List.ofFn (fun u : Fin P.dd => P.tau x y u)) =
      if P.tau x y P.P2 then P.decN (fun i => P.tau x y (P.P5 + i))
      else P.lit (walkNode (walkNode 1 (P.tau x y) P.d1) (fun i => P.tau x y (P.P3 + i)) P.d2) := by
  have hr : ∀ u (hu : u < P.dd), rd (List.ofFn (fun u : Fin P.dd => P.tau x y u)) u = P.tau x y u :=
    fun u hu => rd_ofFn _ u hu
  unfold out rootOf decN
  rw [hr _ (by rw [eP2, edd]; omega)]
  congr 1
  · congr 1; funext i; exact hr _ (by have := i.2; rw [eP5, edd]; omega)
  · rw [walkNode_congr 1 _ (P.tau x y) P.d1 (fun i hi => hr i (by rw [edd]; omega))]
    congr 1
    exact walkNode_congr _ _ _ _ (fun i hi => hr _ (by rw [eP3, edd]; omega))

end blocks

theorem speaker (d : ℕ) (t : Fin d) (w : Fin d → Bool) :
    (∀ x y y' : Finset (Fin (n + 1)), (∀ u < t, P.tau x y u = w u) → (∀ u < t, P.tau x y' u = w u) →
      P.tau x y t = P.tau x y' t) ∨
    (∀ x x' y : Finset (Fin (n + 1)), (∀ u < t, P.tau x y u = w u) → (∀ u < t, P.tau x' y u = w u) →
      P.tau x y t = P.tau x' y t) := by
  have key : ∀ x y : Finset (Fin (n + 1)), (∀ u < t, P.tau x y u = w u) →
      P.runP x y t = List.ofFn (fun u : Fin t.val => w ⟨u, by omega⟩) := by
    intro x y h
    rw [P.runP_eq]
    congr 1; funext u
    exact h ⟨u, by omega⟩ (by show (u : ℕ) < t; exact u.2)
  by_cases hs : P.spk (List.ofFn (fun u : Fin t.val => w ⟨u, by omega⟩))
  · left
    intro x y y' h1 h2
    show P.step (P.runP x y t) x y = P.step (P.runP x y' t) x y'
    rw [key x y h1, key x y' h2]
    simp [step, hs]
  · right
    intro x x' y h1 h2
    show P.step (P.runP x y t) x y = P.step (P.runP x' y t) x' y
    rw [key x y h1, key x' y h2]
    simp [step, hs]

theorem dec_enc (he : Function.Injective P.e) (v : Fin (n + 1)) (b : ℕ → Bool)
    (hb : ∀ i < P.c, b i = P.encN v i) : P.decN b = v := by
  unfold decN
  have : (fun i : Fin P.c => b i) = P.e v := by
    funext i; rw [hb i i.2]; simp [encN, i.2]
  rw [this]; exact Function.leftInverse_invFun he v

end Par
end

theorem sig_sdiff {n : ℕ} (x y : Finset (Fin (n + 1))) : sig x = sig (x \ y) + sig (x ∩ y) := by
  unfold sig
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter x y), Finset.sdiff_union_inter]

theorem symmDiff_bound {α : Type*} [DecidableEq α] (A A' B : Finset α) (g : ℕ)
    (h1 : (A \ B).card + (B \ A).card ≤ g + 2)
    (h2 : (A' \ B).card + (B \ A').card ≤ g + 2) : (symmDiff A A').card ≤ 2 * (g + 2) := by
  have hsub : symmDiff A A' ⊆ ((A \ B) ∪ (B \ A')) ∪ ((A' \ B) ∪ (B \ A)) := by
    intro z hz
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff] at hz ⊢
    by_cases hb : z ∈ B <;> tauto
  calc (symmDiff A A').card ≤ (((A \ B) ∪ (B \ A')) ∪ ((A' \ B) ∪ (B \ A))).card :=
        Finset.card_le_card hsub
    _ ≤ ((A \ B) ∪ (B \ A')).card + ((A' \ B) ∪ (B \ A)).card := Finset.card_union_le _ _
    _ ≤ ((A \ B).card + (B \ A').card) + ((A' \ B).card + (B \ A).card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ 2 * (g + 2) := by omega

open Classical in
theorem sub_step {n d : ℕ} (op : ℕ → Prop) (val : Finset (Fin (n + 1)) → ℕ → Prop)
    (hint : ∀ S : Finset (Fin (n + 1)), ∀ j : ℕ, 1 ≤ j → j < 2 ^ d →
      (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
        (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1))))))
    (X Y : Finset (Fin (n + 1))) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < 2 ^ d) (b : Bool)
    (hb : b = if op j then decide (val Y (2 * j)) else decide (¬ val X (2 * j)))
    (h : val X j ∧ ¬ val Y j) :
    val X (2 * j + if b then 1 else 0) ∧ ¬ val Y (2 * j + if b then 1 else 0) := by
  have hX := hint X j hj1 hj2
  have hY := hint Y j hj1 hj2
  by_cases ho : op j
  · rw [if_pos ho] at hb
    have hx : val X (2 * j) ∧ val X (2 * j + 1) := by tauto
    by_cases hy : val Y (2 * j)
    · have : b = true := by simp [hb, hy]
      subst this; simp only [if_true]
      exact ⟨hx.2, fun h' => h.2 (hY.mpr (Or.inl ⟨ho, hy, h'⟩))⟩
    · have : b = false := by simp [hb, hy]
      subst this; simpa using ⟨hx.1, hy⟩
  · rw [if_neg ho] at hb
    have hy : ¬ val Y (2 * j) ∧ ¬ val Y (2 * j + 1) := by tauto
    by_cases hx : val X (2 * j)
    · have : b = false := by simp [hb, hx]
      subst this; simpa using ⟨hx, hy.1⟩
    · have : b = true := by simp [hb, hx]
      subst this; simp only [if_true]
      have : val X (2 * j) ∨ val X (2 * j + 1) := by tauto
      exact ⟨this.resolve_left hx, hy.2⟩

theorem lvl_bounds (d s r : ℕ) (b : ℕ → Bool) (hr1 : 2 ^ d ≤ r) (hr2 : r < 2 ^ (d + 1)) :
    2 ^ (d + s) ≤ walkNode r b s ∧ walkNode r b s < 2 ^ (d + s + 1) ∧ walkNode r b s / 2 ^ s = r := by
  obtain ⟨h1, h2⟩ := walkNode_bounds r b s
  have hp : 0 < 2 ^ s := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc 2 ^ (d + s) = 2 ^ d * 2 ^ s := pow_add _ _ _
      _ ≤ r * 2 ^ s := Nat.mul_le_mul_right _ hr1
      _ ≤ _ := h1
  · calc walkNode r b s < (r + 1) * 2 ^ s := h2
      _ ≤ 2 ^ (d + 1) * 2 ^ s := Nat.mul_le_mul_right _ hr2
      _ = 2 ^ (d + s + 1) := by rw [← pow_add]; ring_nf
  · exact Nat.div_eq_of_lt_le h1 h2
open Classical in
theorem main_core {n : ℕ} (P : Par n) (l : ℕ) (f : Finset (Fin (n + 1)) → Prop) (sgn : ℕ → Prop)
    (hmono : ∀ s s' : Finset (Fin (n + 1)), s ⊆ s' → l ≤ s.card → s'.card ≤ l + P.g → f s → f s')
    (hint : ∀ S : Finset (Fin (n + 1)), ∀ j : ℕ, 1 ≤ j → j < 2 ^ (P.d1 + P.d2) →
      (P.val S j ↔ ((P.op j ∧ P.val S (2 * j) ∧ P.val S (2 * j + 1)) ∨
        (¬ P.op j ∧ (P.val S (2 * j) ∨ P.val S (2 * j + 1))))))
    (hleaf : ∀ S : Finset (Fin (n + 1)), ∀ j : ℕ, 2 ^ (P.d1 + P.d2) ≤ j →
      j < 2 ^ (P.d1 + P.d2 + 1) → (P.val S j ↔ (P.lit j ∈ S ↔ sgn j)))
    (hroot : ∀ S : Finset (Fin (n + 1)), l ≤ S.card → S.card ≤ l + P.g → (P.val S 1 ↔ f S))
    (htop : ∀ j : ℕ, 1 ≤ j → j < 2 ^ P.d1 → (P.op j ↔ P.op 1))
    (hNf : ∀ r : ℕ, 2 ^ P.d1 ≤ r → r < 2 ^ (P.d1 + 1) → ∀ j : ℕ, 2 ^ (P.d1 + P.d2) ≤ j →
      j < 2 ^ (P.d1 + P.d2 + 1) → j / 2 ^ P.d2 = r → ¬ sgn j → P.lit j ∈ P.Nf r)
    (hcd : ∀ r (A A' : Finset (Fin (n + 1))), A ⊆ P.Nf r → A' ⊆ P.Nf r →
      (symmDiff A A').card ≤ 2 * (P.g + 2) → P.cd r A = P.cd r A' → A = A')
    (he : Function.Injective P.e)
    (x y : Finset (Fin (n + 1))) (hx : x.card = l) (hy : y.card = l + P.g) (hfx : f x)
    (hfy : ¬ f y) (hxy : (x \ y).card = 1) :
    P.out (List.ofFn (fun u : Fin P.dd => P.tau x y u)) ∈ x ∧
      P.out (List.ofFn (fun u : Fin P.dd => P.tau x y u)) ∉ y := by
  rw [P.out_eq x y]
  set T := P.tau x y with hT
  set R := walkNode 1 T P.d1 with hR
  set msg : Fin P.S → Bool := fun i => T (P.d1 + i) with hmsg
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hxy
  have hax : a ∈ x := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
  have hay : a ∉ y := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
  have hcyx : (y \ x).card = P.g + 1 := by
    have e1 := Finset.card_sdiff_add_card_inter x y
    have e2 := Finset.card_sdiff_add_card_inter y x
    rw [Finset.inter_comm] at e2
    omega
  have hcxy : (x \ y).card ≤ 1 := by omega
  have hR1 : 2 ^ P.d1 ≤ R ∧ R < 2 ^ (P.d1 + 1) := by
    have := lvl_bounds 0 P.d1 1 T (by simp) (by simp)
    simp only [zero_add] at this
    exact ⟨this.1, this.2.1⟩
  have hmsgv : msg = P.cd R (if P.op 1 then y ∩ P.Nf R else x ∩ P.Nf R) := by
    funext i
    simp only [hmsg]
    have h := P.tau_syn x y i i.2
    rw [← hT, ← hR] at h
    rw [h]
    by_cases h : P.op 1 <;> simp [h, Par.codeN, i.2]
  have hsig_a : sig x - sig (x ∩ y) = a := by
    rw [sig_sdiff x y, ha]; simp [sig]
  have hsplit_y : sig y - sig (y \ x) = sig (x ∩ y) := by
    rw [sig_sdiff y x, Finset.inter_comm]; abel
  have htopb : ∀ s < P.d1, 1 ≤ walkNode 1 T s ∧ walkNode 1 T s < 2 ^ P.d1 ∧
      walkNode 1 T s < 2 ^ (P.d1 + P.d2) := by
    intro s hs
    have := lvl_bounds 0 s 1 T (by simp) (by simp)
    simp only [zero_add] at this
    have h1 : 2 ^ (s + 1) ≤ 2 ^ P.d1 := Nat.pow_le_pow_right (by norm_num) hs
    have h2 : 2 ^ P.d1 ≤ 2 ^ (P.d1 + P.d2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  have hsubb : ∀ s < P.d2, 1 ≤ walkNode R (fun i => T (P.P3 + i)) s ∧
      walkNode R (fun i => T (P.P3 + i)) s < 2 ^ (P.d1 + P.d2) := by
    intro s hs
    have := lvl_bounds P.d1 s R (fun i => T (P.P3 + i)) hR1.1 hR1.2
    have h1 : 2 ^ (P.d1 + s + 1) ≤ 2 ^ (P.d1 + P.d2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 2 ^ (P.d1 + s) := Nat.one_le_two_pow
    omega
  have hJb := lvl_bounds P.d1 P.d2 R (fun i => T (P.P3 + i)) hR1.1 hR1.2
  set J := walkNode R (fun i => T (P.P3 + i)) P.d2 with hJ
  have hdec4 : ∀ v, (∀ i < P.c, T (P.P4 + i) = P.encN v i) → P.decN (fun i => T (P.P4 + i)) = v :=
    fun v h => P.dec_enc he v _ h
  have hdec5 : ∀ v, (∀ i < P.c, T (P.P5 + i) = P.encN v i) → P.decN (fun i => T (P.P5 + i)) = v :=
    fun v h => P.dec_enc he v _ h
  have hAB : (x ∩ P.Nf R) \ (y ∩ P.Nf R) ⊆ x \ y := by
    intro z hz; simp only [Finset.mem_sdiff, Finset.mem_inter] at hz ⊢; tauto
  have hBA : (y ∩ P.Nf R) \ (x ∩ P.Nf R) ⊆ y \ x := by
    intro z hz; simp only [Finset.mem_sdiff, Finset.mem_inter] at hz ⊢; tauto
  have hcAB := Finset.card_le_card hAB
  have hcBA := Finset.card_le_card hBA
  by_cases hop : P.op 1
  ·
    have hinv := walkNode_inv 1 T P.d1 (fun _ j => ¬ P.val y j ∧ ∀ Z : Finset (Fin (n + 1)),
        l ≤ Z.card → Z.card ≤ l + P.g → f Z → P.val Z j)
      ⟨fun h => hfy ((hroot y (by omega) (by omega)).mp h), fun Z h1 h2 hf => (hroot Z h1 h2).mpr hf⟩
      (by
        intro s hs ⟨hny, hall⟩
        obtain ⟨hj1, hj2, hj3⟩ := htopb s hs
        have hoj : P.op (walkNode 1 T s) := (htop _ hj1 hj2).mpr hop
        have hb := P.tau_top x y s hs
        rw [← hT] at hb
        rw [if_pos hoj] at hb
        refine ⟨?_, fun Z h1 h2 hf => ?_⟩
        · have hY := hint y _ hj1 hj3
          by_cases hv : P.val y (2 * walkNode 1 T s)
          · have : T s = true := by rw [hb]; simp [hv]
            rw [this]; simp only [if_true]
            intro h'; exact hny (hY.mpr (Or.inl ⟨hoj, hv, h'⟩))
          · have : T s = false := by rw [hb]; simp [hv]
            rw [this]; simpa using hv
        · have hZ := (hint Z _ hj1 hj3).mp (hall Z h1 h2 hf)
          have hZ' : P.val Z (2 * walkNode 1 T s) ∧ P.val Z (2 * walkNode 1 T s + 1) := by tauto
          split
          · exact hZ'.2
          · simpa using hZ'.1)
    obtain ⟨hnyR, hallR⟩ := hinv
    have hmsgB : msg = P.cd R (y ∩ P.Nf R) := by rw [hmsgv, if_pos hop]
    have hdec : P.decB R msg x = y ∩ P.Nf R := by
      have hex : ∃ B', B' ⊆ P.Nf R ∧ P.cd R B' = msg ∧ ((x ∩ P.Nf R) \ B').card ≤ 1 ∧
          (B' \ (x ∩ P.Nf R)).card ≤ P.g + 1 :=
        ⟨y ∩ P.Nf R, Finset.inter_subset_right, hmsgB.symm, by omega, by omega⟩
      have hspec : P.decB R msg x ⊆ P.Nf R ∧ P.cd R (P.decB R msg x) = msg ∧
          ((x ∩ P.Nf R) \ P.decB R msg x).card ≤ 1 ∧
          (P.decB R msg x \ (x ∩ P.Nf R)).card ≤ P.g + 1 := Classical.epsilon_spec hex
      obtain ⟨h1, h2, h3, h4⟩ := hspec
      refine hcd R _ _ h1 Finset.inter_subset_right ?_ (h2.trans hmsgB)
      exact symmDiff_bound _ _ (x ∩ P.Nf R) P.g (by omega) (by omega)
    have hD : P.DAg R msg x = (y ∩ P.Nf R) \ (x ∩ P.Nf R) := by
      simp only [Par.DAg, hdec]
    have hflag := P.tau_flag x y
    rw [if_pos hop] at hflag
    change T P.P2 = decide ((P.DAg R msg x).card = P.g + 1) at hflag
    rw [hD] at hflag
    by_cases hc : ((y ∩ P.Nf R) \ (x ∩ P.Nf R)).card = P.g + 1
    · have hDe : (y ∩ P.Nf R) \ (x ∩ P.Nf R) = y \ x :=
        Finset.eq_of_subset_of_card_le hBA (by omega)
      have hf1 : T P.P2 = true := by rw [hflag]; simp [hc]
      rw [if_pos hf1]
      have h4 : P.decN (fun i => T (P.P4 + i)) = sig y := by
        apply hdec4; intro i hi
        rw [hT, P.tau_sig x y i hi, if_pos hop]
      have h5 : P.decN (fun i => T (P.P5 + i)) = a := by
        apply hdec5; intro i hi
        have := P.tau_a x y i hi
        rw [if_pos hop] at this
        change T (P.P5 + i) = P.encN (sig x - (P.decN (fun i => T (P.P4 + i)) -
          sig (P.DAg R msg x))) i at this
        rw [this, h4, hD, hDe, hsplit_y, hsig_a]
      rw [h5]; exact ⟨hax, hay⟩
    · have hf0 : T P.P2 = false := by rw [hflag]; simp [hc]
      rw [if_neg (by simp [hf0])]
      set D := (y ∩ P.Nf R) \ (x ∩ P.Nf R) with hDdef
      have hDle : D.card ≤ P.g := by omega
      set X' := x ∪ D with hX'
      have hX'c1 : l ≤ X'.card := hx ▸ Finset.card_le_card Finset.subset_union_left
      have hX'c2 : X'.card ≤ l + P.g := by
        have := Finset.card_union_le x D; rw [← hX'] at this; omega
      have hfX' : f X' := hmono x X' Finset.subset_union_left (by omega) hX'c2 hfx
      have hwalk := walkNode_inv R (fun i => T (P.P3 + i)) P.d2
        (fun _ j => P.val X' j ∧ ¬ P.val y j) ⟨hallR X' hX'c1 hX'c2 hfX', hnyR⟩
        (by
          intro s hs h
          obtain ⟨hj1, hj2⟩ := hsubb s hs
          refine sub_step P.op P.val hint X' y _ hj1 hj2 (T (P.P3 + s)) ?_ h
          rw [hT, P.tau_sub x y s hs]
          change (if _ then decide (P.val (P.YBg R msg y) _) else
            decide (¬ P.val (P.XAg R msg x) _)) = _
          simp only [Par.YBg, Par.XAg, if_pos hop, hD]; rfl)
      obtain ⟨hvX, hvy⟩ := hwalk
      have hlX := hleaf X' J hJb.1 hJb.2.1
      have hly := hleaf y J hJb.1 hJb.2.1
      by_cases hs : sgn J
      · have h1 : P.lit J ∈ X' := by tauto
        have h2 : P.lit J ∉ y := by tauto
        refine ⟨?_, h2⟩
        rcases Finset.mem_union.mp h1 with h | h
        · exact h
        · exact absurd (Finset.mem_sdiff.mp (hBA h)).1 h2
      · have h1 : P.lit J ∉ X' := by tauto
        have h2 : P.lit J ∈ y := by tauto
        have hN := hNf R hR1.1 hR1.2 J hJb.1 hJb.2.1 hJb.2.2 hs
        exfalso; apply h1
        by_cases hxJ : P.lit J ∈ x
        · exact Finset.mem_union_left _ hxJ
        · apply Finset.mem_union_right
          simp only [hDdef, Finset.mem_sdiff, Finset.mem_inter]
          tauto
  ·
    have hinv := walkNode_inv 1 T P.d1 (fun _ j => P.val x j ∧ ∀ Z : Finset (Fin (n + 1)),
        l ≤ Z.card → Z.card ≤ l + P.g → ¬ f Z → ¬ P.val Z j)
      ⟨(hroot x (by omega) (by omega)).mpr hfx, fun Z h1 h2 hf h => hf ((hroot Z h1 h2).mp h)⟩
      (by
        intro s hs ⟨hvx, hall⟩
        obtain ⟨hj1, hj2, hj3⟩ := htopb s hs
        have hoj : ¬ P.op (walkNode 1 T s) := fun h => hop ((htop _ hj1 hj2).mp h)
        have hb := P.tau_top x y s hs
        rw [← hT] at hb
        rw [if_neg hoj] at hb
        refine ⟨?_, fun Z h1 h2 hf => ?_⟩
        · have hX := (hint x _ hj1 hj3).mp hvx
          by_cases hv : P.val x (2 * walkNode 1 T s)
          · have : T s = false := by rw [hb]; simp [hv]
            rw [this]; simpa using hv
          · have : T s = true := by rw [hb]; simp [hv]
            rw [this]; simp only [if_true]
            tauto
        · have hZ : ¬ P.val Z (2 * walkNode 1 T s) ∧ ¬ P.val Z (2 * walkNode 1 T s + 1) := by
            have := hint Z _ hj1 hj3; have := hall Z h1 h2 hf; tauto
          split
          · exact hZ.2
          · simpa using hZ.1)
    obtain ⟨hvxR, hallR⟩ := hinv
    have hmsgA : msg = P.cd R (x ∩ P.Nf R) := by rw [hmsgv, if_neg hop]
    have hdec : P.decA R msg y = x ∩ P.Nf R := by
      have hex : ∃ A', A' ⊆ P.Nf R ∧ P.cd R A' = msg ∧ (A' \ (y ∩ P.Nf R)).card ≤ 1 ∧
          ((y ∩ P.Nf R) \ A').card ≤ P.g + 1 :=
        ⟨x ∩ P.Nf R, Finset.inter_subset_right, hmsgA.symm, by omega, by omega⟩
      have hspec : P.decA R msg y ⊆ P.Nf R ∧ P.cd R (P.decA R msg y) = msg ∧
          (P.decA R msg y \ (y ∩ P.Nf R)).card ≤ 1 ∧
          ((y ∩ P.Nf R) \ P.decA R msg y).card ≤ P.g + 1 := Classical.epsilon_spec hex
      obtain ⟨h1, h2, h3, h4⟩ := hspec
      refine hcd R _ _ h1 Finset.inter_subset_right ?_ (h2.trans hmsgA)
      exact symmDiff_bound _ _ (y ∩ P.Nf R) P.g (by omega) (by omega)
    have hD : P.DBg R msg y = (y ∩ P.Nf R) \ (x ∩ P.Nf R) := by
      simp only [Par.DBg, hdec]
    have hflag := P.tau_flag x y
    rw [if_neg hop] at hflag
    change T P.P2 = decide ((P.DBg R msg y).card = P.g + 1) at hflag
    rw [hD] at hflag
    by_cases hc : ((y ∩ P.Nf R) \ (x ∩ P.Nf R)).card = P.g + 1
    · have hDe : (y ∩ P.Nf R) \ (x ∩ P.Nf R) = y \ x :=
        Finset.eq_of_subset_of_card_le hBA (by omega)
      have hf1 : T P.P2 = true := by rw [hflag]; simp [hc]
      rw [if_pos hf1]
      have h4 : P.decN (fun i => T (P.P4 + i)) = sig x := by
        apply hdec4; intro i hi
        rw [hT, P.tau_sig x y i hi, if_neg hop]
      have h5 : P.decN (fun i => T (P.P5 + i)) = a := by
        apply hdec5; intro i hi
        have := P.tau_a x y i hi
        rw [if_neg hop] at this
        change T (P.P5 + i) = P.encN (P.decN (fun i => T (P.P4 + i)) -
          sig (y \ P.DBg R msg y)) i at this
        rw [this, h4, hD, hDe, sdiff_sdiff_right_self, Finset.inf_eq_inter,
          Finset.inter_comm, hsig_a]
      rw [h5]; exact ⟨hax, hay⟩
    · have hf0 : T P.P2 = false := by rw [hflag]; simp [hc]
      rw [if_neg (by simp [hf0])]
      set D := (y ∩ P.Nf R) \ (x ∩ P.Nf R) with hDdef
      have hDle : D.card ≤ P.g := by omega
      have hDy : D ⊆ y := fun z hz => (Finset.mem_sdiff.mp (hBA hz)).1
      set Y' := y \ D with hY'
      have hY'c : Y'.card = l + P.g - D.card := by
        rw [hY', Finset.card_sdiff_of_subset hDy, hy]
      have hY'c1 : l ≤ Y'.card := by omega
      have hY'c2 : Y'.card ≤ l + P.g := by omega
      have hfY' : ¬ f Y' := fun h => hfy (hmono Y' y Finset.sdiff_subset hY'c1 (by omega) h)
      have hwalk := walkNode_inv R (fun i => T (P.P3 + i)) P.d2
        (fun _ j => P.val x j ∧ ¬ P.val Y' j) ⟨hvxR, hallR Y' hY'c1 hY'c2 hfY'⟩
        (by
          intro s hs h
          obtain ⟨hj1, hj2⟩ := hsubb s hs
          refine sub_step P.op P.val hint x Y' _ hj1 hj2 (T (P.P3 + s)) ?_ h
          rw [hT, P.tau_sub x y s hs]
          change (if _ then decide (P.val (P.YBg R msg y) _) else
            decide (¬ P.val (P.XAg R msg x) _)) = _
          simp only [Par.YBg, Par.XAg, if_neg hop, hD]; rfl)
      obtain ⟨hvx, hvY⟩ := hwalk
      have hlx := hleaf x J hJb.1 hJb.2.1
      have hlY := hleaf Y' J hJb.1 hJb.2.1
      by_cases hs : sgn J
      · have h1 : P.lit J ∈ x := by tauto
        have h2 : P.lit J ∉ Y' := by tauto
        refine ⟨h1, fun hy' => h2 ?_⟩
        rw [hY', Finset.mem_sdiff]
        refine ⟨hy', fun hd => ?_⟩
        exact (Finset.mem_sdiff.mp (hBA hd)).2 h1
      · have h1 : P.lit J ∉ x := by tauto
        have h2 : P.lit J ∈ Y' := by tauto
        have hN := hNf R hR1.1 hR1.2 J hJb.1 hJb.2.1 hJb.2.2 hs
        exfalso
        rw [hY', Finset.mem_sdiff] at h2
        apply h2.2
        simp only [hDdef, Finset.mem_sdiff, Finset.mem_inter]
        tauto
end PEqualNP.Outside.L_clb_773_aux

theorem PEqualNP.Outside.L_clb_773 : ∀ (n l g d₁ d₂ k : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop), 1 ≤ n → 1 ≤ g →
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ (d₁ + d₂) →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ (d₁ + d₂) ≤ j → j < 2 ^ (d₁ + d₂ + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) →
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) →
  (∀ j : ℕ, 1 ≤ j → j < 2 ^ d₁ → (op j ↔ op 1)) →
  (∀ r : ℕ, 2 ^ d₁ ≤ r → r < 2 ^ (d₁ + 1) → ∃ N : Finset (Fin n), N.card ≤ k ∧
    ∀ j : ℕ, 2 ^ (d₁ + d₂) ≤ j → j < 2 ^ (d₁ + d₂ + 1) → j / 2 ^ d₂ = r → ¬ sgn j → lit j ∈ N) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ d₁ + d₂ + (g + 2) * Nat.clog 2 (k + 1) + 2 * Nat.clog 2 (n + 1) + 1 ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
      o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  intro n l g d₁ d₂ k f op sgn lit val hn hg hmono hint hleaf hroot htop hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  let Nf : ℕ → Finset (Fin (m + 1)) := fun r =>
    if h : 2 ^ d₁ ≤ r ∧ r < 2 ^ (d₁ + 1) then Classical.choose (hN r h.1 h.2) else ∅
  have hNfk : ∀ r, (Nf r).card ≤ k := by
    intro r
    by_cases h : 2 ^ d₁ ≤ r ∧ r < 2 ^ (d₁ + 1)
    · simp only [Nf, dif_pos h]; exact (Classical.choose_spec (hN r h.1 h.2)).1
    · simp only [Nf, dif_neg h]; simp
  have hNfm : ∀ r : ℕ, 2 ^ d₁ ≤ r → r < 2 ^ (d₁ + 1) → ∀ j : ℕ, 2 ^ (d₁ + d₂) ≤ j →
      j < 2 ^ (d₁ + d₂ + 1) → j / 2 ^ d₂ = r → ¬ sgn j → lit j ∈ Nf r := by
    intro r h1 h2 j hj1 hj2 hj3 hs
    simp only [Nf, dif_pos (And.intro h1 h2)]
    exact (Classical.choose_spec (hN r h1 h2)).2 j hj1 hj2 hj3 hs
  have hcode := fun r => L_clb_773_aux.code_exists k (g + 2) (Nf r) (hNfk r)
  choose cd hcd using hcode
  have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card (Fin (Nat.clog 2 (m + 1 + 1)) → Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1 + 1)
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let P : L_clb_773_aux.Par m :=
    ⟨g, d₁, d₂, (g + 2) * Nat.clog 2 (k + 1), Nat.clog 2 (m + 1 + 1), op, val, lit, Nf, cd, e⟩
  refine ⟨P.dd, fun x y t => P.tau x y t, fun v => P.out (List.ofFn v), ?_, ?_, ?_⟩
  · show d₁ + (g + 2) * Nat.clog 2 (k + 1) + 1 + d₂ + Nat.clog 2 (m + 1 + 1) +
      Nat.clog 2 (m + 1 + 1) ≤ _
    omega
  · intro t w
    exact P.speaker P.dd t w
  · intro x y hx hy hfx hfy hxy
    exact L_clb_773_aux.main_core P l f sgn hmono hint hleaf hroot htop hNfm hcd e.injective
      x y hx hy hfx hfy hxy
