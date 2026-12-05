import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24641_aux
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          simp [h3, h1]

/-! digit arithmetic -/

theorem qA {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hij : j < i) :
    (L + n ^ i * Y) / n ^ j % n = L / n ^ j % n := by
  have hp : n ^ i = n ^ j * (n * n ^ (i - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hn j), mul_assoc,
    Nat.add_mul_mod_self_left]

theorem qB {n L i : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) :
    (L + n ^ i * Y) / n ^ i = Y := by
  rw [Nat.add_mul_div_left _ _ (pow_pos hn i), Nat.div_eq_of_lt hL, zero_add]

theorem qC {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) (hij : i < j) :
    (L + n ^ i * Y) / n ^ j = Y / n / n ^ (j - i - 1) := by
  have hp : n ^ j = n ^ i * n * n ^ (j - i - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, qB Y hn hL]

theorem setDig_spec {n t r a v : Nat} (hn : 0 < n) (ht : t < n ^ r) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) :
    setDig n t a v < n ^ r ∧ dig n (setDig n t a v) a = v ∧
    ∀ b, 1 ≤ b → b ≠ a → dig n (setDig n t a v) b = dig n t b := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hL : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hform : setDig n t a v =
      t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / n ^ (a - 1) / n)) := by
    have h1 := Nat.mod_add_div t (n ^ (a - 1))
    have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
    unfold setDig dig
    rw [← h2, mul_add] at h1
    rw [mul_add, mul_comm (t / n ^ (a - 1) % n) (n ^ (a - 1)), mul_comm v (n ^ (a - 1))]
    generalize n ^ (a - 1) * (t / n ^ (a - 1) % n) = X at h1 ⊢
    generalize n ^ (a - 1) * (n * (t / n ^ (a - 1) / n)) = Z at h1 ⊢
    generalize n ^ (a - 1) * v = W at h1 ⊢
    generalize t % n ^ (a - 1) = L at h1 ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hra : a - 1 < r := by omega
    have e1 : setDig n t a v / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      rw [hform, qC _ hn hL hra, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
    have e2 : t / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      conv_lhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL hra]
    have e3 : t / n ^ r = 0 := Nat.div_eq_of_lt ht
    by_contra hc
    push_neg at hc
    have := Nat.div_pos hc (pow_pos hn r)
    omega
  · unfold dig
    rw [hform, qB _ hn hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · intro b hb1 hba
    unfold dig
    rw [hform]
    have hne : b - 1 ≠ a - 1 := by omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [qA _ hn h]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qA _ hn h]
    · rw [qC _ hn hL h, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL h]

theorem exists_digits {n r : Nat} (hn : 0 < n) (c : Nat → Nat)
    (hc : ∀ b, 1 ≤ b → b ≤ r → c b < n) :
    ∀ s, s ≤ r → ∃ t, t < n ^ r ∧ ∀ b, 1 ≤ b → b ≤ s → dig n t b = c b
  | 0, _ => ⟨0, pow_pos hn r, fun b h1 h2 => by omega⟩
  | s + 1, hs => by
    obtain ⟨t, ht, htd⟩ := exists_digits hn c hc s (by omega)
    obtain ⟨h1, h2, h3⟩ :=
      setDig_spec (v := c (s + 1)) hn ht (by omega) hs (hc _ (by omega) hs)
    refine ⟨_, h1, fun b hb1 hb2 => ?_⟩
    rcases Nat.lt_or_ge b (s + 1) with h | h
    · rw [h3 b hb1 (by omega), htd b hb1 (by omega)]
    · have : b = s + 1 := by omega
      subst this
      exact h2

/-! equality patterns -/

def SP (r : Nat) (f g : Nat → Nat) : Prop :=
  ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r → (f a = f b ↔ g a = g b)

abbrev Pred := (Nat → Nat) → Prop

def Inv (r : Nat) (P : Pred) : Prop := ∀ f g, SP r f g → (P f ↔ P g)

theorem SP_symm {r : Nat} {f g : Nat → Nat} (h : SP r f g) : SP r g f :=
  fun a b h1 h2 h3 h4 => (h a b h1 h2 h3 h4).symm

theorem agree_SP {r : Nat} {f g : Nat → Nat} (h : ∀ b, 1 ≤ b → b ≤ r → f b = g b) : SP r f g := by
  intro a b ha1 har hb1 hbr
  rw [h a ha1 har, h b hb1 hbr]

theorem upd_SP {r : Nat} {f g : Nat → Nat} {a v w : Nat} (h : SP r f g)
    (hm : ∀ b, 1 ≤ b → b ≤ r → b ≠ a → (v = f b ↔ w = g b)) :
    SP r (Function.update f a v) (Function.update g a w) := by
  intro c d hc1 hcr hd1 hdr
  simp only [Function.update_apply]
  by_cases hca : c = a <;> by_cases hda : d = a
  · simp [hca, hda]
  · simp only [hca, hda, ite_true, ite_false]
    exact hm d hd1 hdr hda
  · simp only [hca, hda, ite_true, ite_false]
    rw [eq_comm, eq_comm (a := g c)]
    exact hm c hc1 hcr hca
  · simp only [hca, hda, ite_false]
    exact h c d hc1 hcr hd1 hdr

theorem match_val {r : Nat} {f g : Nat → Nat} {a : Nat} (v : Nat) (A : Nat → Prop) (h : SP r f g)
    (hA : ∀ b, 1 ≤ b → b ≤ r → A (g b))
    (hfresh : ∃ u, A u ∧ ∀ b, 1 ≤ b → b ≤ r → b ≠ a → g b ≠ u) :
    ∃ w, A w ∧ ∀ b, 1 ≤ b → b ≤ r → b ≠ a → (v = f b ↔ w = g b) := by
  by_cases hv : ∃ b, 1 ≤ b ∧ b ≤ r ∧ b ≠ a ∧ v = f b
  · obtain ⟨b0, h1, h2, h3, h4⟩ := hv
    refine ⟨g b0, hA b0 h1 h2, fun b hb1 hb2 hb3 => ?_⟩
    rw [h4]
    exact h b0 b h1 h2 hb1 hb2
  · obtain ⟨u, hu, hu2⟩ := hfresh
    refine ⟨u, hu, fun b hb1 hb2 hb3 => ?_⟩
    constructor
    · intro e
      exact absurd ⟨b, hb1, hb2, hb3, e⟩ hv
    · intro e
      exact absurd e.symm (hu2 b hb1 hb2 hb3)

theorem ex_inv {r a : Nat} {P : Pred} (hI : Inv r P) :
    Inv r (fun f => ∃ v, P (Function.update f a v)) := by
  have key : ∀ f g, SP r f g → (∃ v, P (Function.update f a v)) →
      ∃ v, P (Function.update g a v) := by
    intro f g h hx
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, -, hm⟩ := match_val (a := a) v (fun _ => True) h (fun _ _ _ => trivial)
      ⟨(Finset.range (r + 1)).sup g + 1, trivial, fun b _ hb _ e => by
        have := Finset.le_sup (f := g) (Finset.mem_range.2 (by omega : b < r + 1))
        omega⟩
    exact ⟨w, (hI _ _ (upd_SP h hm)).1 hv⟩
  intro f g h
  exact ⟨key f g h, key g f (SP_symm h)⟩

theorem fresh_lt (f : Nat → Nat) {n r a : Nat} (ha1 : 1 ≤ a) (har : a ≤ r) (hrn : r ≤ n) :
    ∃ u, u < n ∧ ∀ b, 1 ≤ b → b ≤ r → b ≠ a → f b ≠ u := by
  classical
  have hcard : (((Finset.Icc 1 r).erase a).image f).card < (Finset.range n).card := by
    calc (((Finset.Icc 1 r).erase a).image f).card ≤ ((Finset.Icc 1 r).erase a).card :=
          Finset.card_image_le
      _ = r - 1 := by
          rw [Finset.card_erase_of_mem (by simp; omega), Nat.card_Icc]
          omega
      _ < n := by omega
      _ = (Finset.range n).card := (Finset.card_range n).symm
  obtain ⟨u, hu, hu2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨u, Finset.mem_range.1 hu, fun b hb1 hb2 hba e => hu2 ?_⟩
  exact Finset.mem_image.2 ⟨b, by simp; omega, e⟩

theorem exists_tuple {n r : Nat} (hn : 0 < n) (hrn : r ≤ n) (f : Nat → Nat) :
    ∃ t, t < n ^ r ∧ SP r (fun a => dig n t a) f := by
  classical
  let c : Nat → Nat := fun b => if h : ∃ b', f (b' + 1) = f b then Nat.find h else 0
  have hex : ∀ b, 1 ≤ b → ∃ b', f (b' + 1) = f b :=
    fun b hb => ⟨b - 1, by rw [Nat.sub_add_cancel hb]⟩
  have hc_spec : ∀ b, 1 ≤ b → f (c b + 1) = f b ∧ c b ≤ b - 1 := by
    intro b hb
    have h := hex b hb
    simp only [c, dif_pos h]
    exact ⟨Nat.find_spec h, Nat.find_min' h (by rw [Nat.sub_add_cancel hb])⟩
  have hc_eq : ∀ a b, 1 ≤ a → 1 ≤ b → (c a = c b ↔ f a = f b) := by
    intro a b ha hb
    constructor
    · intro e
      rw [← (hc_spec a ha).1, ← (hc_spec b hb).1, e]
    · intro e
      have ha' := hex a ha
      have hb' := hex b hb
      simp only [c, dif_pos ha', dif_pos hb']
      apply le_antisymm
      · apply Nat.find_min' ha'
        rw [e]
        exact Nat.find_spec hb'
      · apply Nat.find_min' hb'
        rw [← e]
        exact Nat.find_spec ha'
  obtain ⟨t, ht, htd⟩ := exists_digits hn c
    (fun b h1 h2 => by have := (hc_spec b h1).2; omega) r le_rfl
  refine ⟨t, ht, fun a b ha1 har hb1 hbr => ?_⟩
  simp only
  rw [htd a ha1 har, htd b hb1 hbr]
  exact hc_eq a b ha1 hb1

/-! the abstract (size-free) run on the edgeless graph -/

def agetRel (l : List Pred) (i : Nat) : Pred := l.getD (i - 1) (fun _ => False)

def aRule (prv cur : List Pred) : Rule → Pred
  | .E _ _ => fun _ => False
  | .eq a b => fun f => f a = f b
  | .lt _ _ => fun _ => False
  | .and i k => fun f => agetRel cur i f ∧ agetRel cur k f
  | .or i k => fun f => agetRel cur i f ∨ agetRel cur k f
  | .not i => fun f => ¬ agetRel cur i f
  | .ex a i => fun f => ∃ v, agetRel cur i (Function.update f a v)
  | .prev i => agetRel prv i

def around (rules : List Rule) (prv : List Pred) : List Pred :=
  rules.foldl (fun cur rl => cur ++ [aRule prv cur rl]) []

def aiter (rules : List Rule) : Nat → List Pred → List Pred
  | 0, s => s
  | k + 1, s => aiter rules k (around rules s)

def R (n r : Nat) (w : Nat) (P : Pred) : Prop :=
  Inv r P ∧ ∀ t, w.testBit t = true ↔ t < n ^ r ∧ P (fun a => dig n t a)

theorem R0 (n r : Nat) : R n r 0 (fun _ => False) :=
  ⟨fun _ _ _ => Iff.rfl, fun t => by simp⟩

def vok (r : Nat) : Rule → Prop
  | .eq a b => 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

theorem wf_vok (r d : Nat) : ∀ (T : List Rule) (j : Nat), wfAux r d false j T = true →
    ∀ rl ∈ T, vok r rl
  | [], _, _ => by simp
  | rl :: rest, j, h => by
    simp only [wfAux, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · cases x <;> simp_all [vok]
    · exact wf_vok r d rest (j + 1) h2 x hx

theorem f2_concat {α β : Type} {Rl : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ Rl l1 l2 → ∀ {a b}, Rl a b →
      List.Forall₂ Rl (l1 ++ [a]) (l2 ++ [b])
  | _, _, .nil, _, _, hab => .cons hab .nil
  | _, _, .cons h1 h2, _, _, hab => .cons h1 (f2_concat h2 hab)

theorem f2_getD {α β : Type} {Rl : α → β → Prop} {d1 : α} {d2 : β} (hd : Rl d1 d2) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ Rl l1 l2 → ∀ i, Rl (l1.getD i d1) (l2.getD i d2)
  | _, _, .nil, i => by simpa using hd
  | _, _, .cons h1 _, 0 => by simpa using h1
  | _, _, .cons _ h2, i + 1 => by simpa using f2_getD hd h2 i

theorem getRel_ok {n r : Nat} {l : List Nat} {Ps : List Pred} (h : List.Forall₂ (R n r) l Ps)
    (i : Nat) : R n r (getRel l i) (agetRel Ps i) :=
  f2_getD (R0 n r) h (i - 1)

theorem rule_ok {n r : Nat} (hn : 0 < n) (hrn : r ≤ n) (prv cur : List Nat) (Pp Pc : List Pred)
    (hp : List.Forall₂ (R n r) prv Pp) (hc : List.Forall₂ (R n r) cur Pc) (rl : Rule)
    (hv : vok r rl) : R n r (evalRule n r 0 prv cur rl) (aRule Pp Pc rl) := by
  cases rl with
  | E a b =>
    refine ⟨fun _ _ _ => Iff.rfl, fun t => ?_⟩
    simp [evalRule, aRule, tb_maskOf, adj]
  | eq a b =>
    obtain ⟨ha1, har, hb1, hbr⟩ := hv
    refine ⟨fun f g h => h a b ha1 har hb1 hbr, fun t => ?_⟩
    simp [evalRule, aRule, tb_maskOf]
  | lt a b => exact hv.elim
  | and i k =>
    obtain ⟨hi1, hi2⟩ := getRel_ok hc i
    obtain ⟨hk1, hk2⟩ := getRel_ok hc k
    refine ⟨fun f g h => and_congr (hi1 f g h) (hk1 f g h), fun t => ?_⟩
    simp only [evalRule, aRule, Nat.testBit_and, Bool.and_eq_true, hi2, hk2]
    tauto
  | or i k =>
    obtain ⟨hi1, hi2⟩ := getRel_ok hc i
    obtain ⟨hk1, hk2⟩ := getRel_ok hc k
    refine ⟨fun f g h => or_congr (hi1 f g h) (hk1 f g h), fun t => ?_⟩
    simp only [evalRule, aRule, Nat.testBit_or, Bool.or_eq_true, hi2, hk2]
    tauto
  | not i =>
    obtain ⟨hi1, hi2⟩ := getRel_ok hc i
    refine ⟨fun f g h => not_congr (hi1 f g h), fun t => ?_⟩
    simp only [evalRule, aRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have := hi2 t
    by_cases ht : t < n ^ r <;> cases hb : (getRel cur i).testBit t <;> simp_all
  | ex a i =>
    obtain ⟨ha1, har⟩ := hv
    obtain ⟨hI, hB⟩ := getRel_ok hc i
    refine ⟨ex_inv hI, fun t => ?_⟩
    simp only [evalRule, aRule, tb_maskOf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range]
    constructor
    · rintro ⟨ht, v, hv, hbit⟩
      refine ⟨ht, v, ?_⟩
      obtain ⟨_, hP⟩ := (hB _).1 hbit
      obtain ⟨_, h2, h3⟩ := setDig_spec hn ht ha1 har hv
      refine (hI _ _ (agree_SP fun b hb1 hbr => ?_)).1 hP
      rw [Function.update_apply]
      split_ifs with hba
      · subst hba; exact h2
      · exact h3 b hb1 hba
    · rintro ⟨ht, v, hP⟩
      obtain ⟨w, hw, hm⟩ := match_val (a := a) v (fun u => u < n)
        (agree_SP (f := fun b => dig n t b) (g := fun b => dig n t b) fun _ _ _ => rfl)
        (fun b _ _ => Nat.mod_lt _ hn) (fresh_lt (fun b => dig n t b) ha1 har hrn)
      obtain ⟨h1, h2, h3⟩ := setDig_spec hn ht ha1 har hw
      refine ⟨ht, w, hw, (hB _).2 ⟨h1, ?_⟩⟩
      have hPw := (hI _ _ (upd_SP (agree_SP (f := fun b => dig n t b)
        (g := fun b => dig n t b) fun _ _ _ => rfl) hm)).1 hP
      refine (hI _ _ (agree_SP fun b hb1 hbr => ?_)).2 hPw
      rw [Function.update_apply]
      split_ifs with hba
      · subst hba; exact h2
      · exact h3 b hb1 hba
  | prev i => exact getRel_ok hp i

theorem round_ok {n r : Nat} (hn : 0 < n) (hrn : r ≤ n) (prv : List Nat) (Pp : List Pred)
    (hp : List.Forall₂ (R n r) prv Pp) :
    ∀ (rules : List Rule), (∀ rl ∈ rules, vok r rl) → ∀ (cur : List Nat) (Pc : List Pred),
      List.Forall₂ (R n r) cur Pc →
      List.Forall₂ (R n r) (rules.foldl (fun cur rl => cur ++ [evalRule n r 0 prv cur rl]) cur)
        (rules.foldl (fun cur rl => cur ++ [aRule Pp cur rl]) Pc)
  | [], _, _, _, h => h
  | rl :: rest, hv, cur, Pc, h => by
    simp only [List.foldl_cons]
    exact round_ok hn hrn prv Pp hp rest (fun x hx => hv x (List.mem_cons_of_mem _ hx)) _ _
      (f2_concat h (rule_ok hn hrn prv cur Pp Pc hp h rl (hv rl (by simp))))

theorem iter_ok {n r : Nat} (hn : 0 < n) (hrn : r ≤ n) (T : List Rule) (hv : ∀ rl ∈ T, vok r rl) :
    ∀ (k : Nat) (s : List Nat) (Ps : List Pred), List.Forall₂ (R n r) s Ps →
      List.Forall₂ (R n r) (iter n r 0 T k s) (aiter T k Ps)
  | 0, _, _, h => h
  | k + 1, s, Ps, h => by
    show List.Forall₂ (R n r) (iter n r 0 T k (round n r 0 T s)) (aiter T k (around T Ps))
    exact iter_ok hn hrn T hv k _ _ (round_ok hn hrn s Ps h T hv [] [] .nil)

theorem init_ok (n r : Nat) : ∀ (T : List Rule),
    List.Forall₂ (R n r) (T.map fun _ => 0) (T.map fun _ => (fun _ => False : Pred))
  | [] => .nil
  | _ :: T => .cons (R0 n r) (init_ok n r T)

open Classical in
theorem full_iff {n r : Nat} (hn : 0 < n) (hrn : r ≤ n) {w : Nat} {P : Pred} (h : R n r w P) :
    (w == 2 ^ (n ^ r) - 1) = decide (∀ f, P f) := by
  obtain ⟨hI, hB⟩ := h
  by_cases hall : ∀ f, P f
  · have hw : w = 2 ^ (n ^ r) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      have := hB t
      cases hb : w.testBit t <;> simp_all
    simp [hw, hall]
  · rw [decide_eq_false hall]
    push_neg at hall
    obtain ⟨f, hf⟩ := hall
    obtain ⟨t, ht, hsp⟩ := exists_tuple hn hrn f
    have hnot : w.testBit t = false := by
      cases hb : w.testBit t
      · rfl
      · exact absurd ((hI _ _ hsp).1 ((hB t).1 hb).2) hf
    have hne : w ≠ 2 ^ (n ^ r) - 1 := by
      intro e
      rw [e, Nat.testBit_two_pow_sub_one] at hnot
      simp [ht] at hnot
    simp [hne]

open Classical in
theorem bit_eq (r : Nat) (T : List Rule) (hT : WellFormed r false T = true) (n k : Nat)
    (hn : 1 ≤ n) (hrn : r ≤ n) :
    (getRel (iter n r 0 T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) =
      decide (∀ f, agetRel (aiter T k (T.map fun _ => (fun _ => False : Pred))) T.length f) := by
  have hv : ∀ rl ∈ T, vok r rl := by
    simp only [WellFormed, Bool.and_eq_true] at hT
    exact wf_vok r T.length T 0 hT.2
  exact full_iff hn hrn (getRel_ok (iter_ok hn hrn T hv k _ _ (init_ok n r T)) _)

end PEqualNP.Outside.L_lib_24641_aux

theorem PEqualNP.Outside.L_lib_24641 : ∀ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r false T = true →
  let steady : ℕ → ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun w n m X =>
  ∀ k : ℕ, X.length * n ^ w ≤ k →
    (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n w m X k (X.map fun _ => 0)) X.length == 2 ^ (n ^ w) - 1) = PEqualNP.UniformTemplate.answer n w m X;
  ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → r ≤ n → r ≤ n' → steady r n 0 T → steady r n' 0 T →
    PEqualNP.UniformTemplate.answer n r 0 T = PEqualNP.UniformTemplate.answer n' r 0 T := by
  intro r T hT steady n n' hn hn' hr hr' hs hs'
  have e1 : (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r 0 T
      (T.length * n ^ r + T.length * n' ^ r) (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) =
      PEqualNP.UniformTemplate.answer n r 0 T := hs _ (Nat.le_add_right _ _)
  have e2 : (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r 0 T
      (T.length * n ^ r + T.length * n' ^ r) (T.map fun _ => 0)) T.length == 2 ^ (n' ^ r) - 1) =
      PEqualNP.UniformTemplate.answer n' r 0 T := hs' _ (Nat.le_add_left _ _)
  rw [← e1, ← e2, PEqualNP.Outside.L_lib_24641_aux.bit_eq r T hT n _ hn hr,
    PEqualNP.Outside.L_lib_24641_aux.bit_eq r T hT n' _ hn' hr']
