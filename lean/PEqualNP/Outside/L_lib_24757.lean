import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24757

open PEqualNP.UniformTemplate

def C : ℕ → ℕ
  | 0 => 2
  | a + 1 => 2 * C a + 4

theorem C_eq (a : ℕ) : C a + 4 = 6 * 2 ^ a := by
  induction a with
  | zero => simp [C]
  | succ a ih => simp only [C, pow_succ]; omega

theorem C_pos (a : ℕ) : 2 ≤ C a := by
  induction a with
  | zero => simp [C]
  | succ a ih => simp only [C]; omega

theorem C_le (a : ℕ) : C a ≤ (2 * a + 1) * 2 ^ a + 2 := by
  match a with
  | 0 => simp [C]
  | 1 => simp [C]
  | 2 => simp [C]
  | a + 3 =>
    have h := C_eq (a + 3)
    have : 6 * 2 ^ (a + 3) ≤ (2 * (a + 3) + 1) * 2 ^ (a + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

def gen : (a : ℕ) → ℕ → (Fin a → ℕ) → ((Fin a → Bool) → Bool) → List Rule
  | 0, p, _, f => [.not 1, if f (fun j => j.elim0) then .or 1 (p + 1) else .and 1 (p + 1)]
  | a + 1, p, idx, f =>
      gen a p (fun j => idx j.succ) (fun τ => f (Fin.cons true τ)) ++
      gen a (p + C a) (fun j => idx j.succ) (fun τ => f (Fin.cons false τ)) ++
      [.and (idx 0) (p + C a), .not (idx 0), .and (p + 2 * C a + 2) (p + 2 * C a),
        .or (p + 2 * C a + 1) (p + 2 * C a + 3)]

theorem gen_length (a : ℕ) : ∀ p idx f, (gen a p idx f).length = C a := by
  induction a with
  | zero => intro p idx f; simp [gen, C]
  | succ a ih => intro p idx f; simp [gen, C, ih]; omega

def bval (c : List Bool) : Rule → Bool
  | .and i k => c.getD (i - 1) false && c.getD (k - 1) false
  | .or i k => c.getD (i - 1) false || c.getD (k - 1) false
  | .not i => !c.getD (i - 1) false
  | _ => false

def bfold (c : List Bool) (B : List Rule) : List Bool :=
  B.foldl (fun cur rl => cur ++ [bval cur rl]) c

def IsBool : Rule → Prop
  | .and _ _ => True
  | .or _ _ => True
  | .not _ => True
  | _ => False

theorem gen_bool (a : ℕ) : ∀ p idx f, ∀ rl ∈ gen a p idx f, IsBool rl := by
  induction a with
  | zero =>
    intro p idx f rl h
    simp only [gen, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · trivial
    · split <;> trivial
  | succ a ih =>
    intro p idx f rl h
    simp only [gen, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with (h | h) | h | h | h | h
    · exact ih _ _ _ rl h
    · exact ih _ _ _ rl h
    all_goals (subst h; trivial)

theorem getD_map_tb (l : List ℕ) (i t : ℕ) :
    (l.map fun x => Nat.testBit x t).getD i false = Nat.testBit (l.getD i 0) t := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem map_fold (n r m : ℕ) (prv : List ℕ) (t : ℕ) (ht : t < n ^ r) :
    ∀ (B : List Rule) (cur : List ℕ), (∀ rl ∈ B, IsBool rl) →
      (B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).map
        (fun x => Nat.testBit x t) = bfold (cur.map fun x => Nat.testBit x t) B := by
  intro B
  induction B with
  | nil => intro cur _; simp [bfold]
  | cons rl B ih =>
    intro cur hB
    simp only [List.foldl_cons, bfold]
    rw [ih _ (fun x hx => hB x (List.mem_cons_of_mem _ hx))]
    unfold bfold
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    congr 2
    have hb := hB rl List.mem_cons_self
    cases rl <;> simp only [IsBool] at hb <;>
      simp only [evalRule, bval, getRel, getD_map_tb, Nat.testBit_and, Nat.testBit_or,
        Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_xor]

theorem bfold_app (c : List Bool) (B : List Rule) :
    ∃ Z, bfold c B = c ++ Z ∧ Z.length = B.length := by
  induction B generalizing c with
  | nil => exact ⟨[], by simp [bfold], rfl⟩
  | cons rl B ih =>
    obtain ⟨Z, h1, h2⟩ := ih (c ++ [bval c rl])
    refine ⟨bval c rl :: Z, ?_, by simp [h2]⟩
    simp only [bfold, List.foldl_cons] at h1 ⊢
    rw [h1]; simp

theorem bfold_append (c : List Bool) (X Y : List Rule) :
    bfold c (X ++ Y) = bfold (bfold c X) Y := by
  simp [bfold, List.foldl_append]

theorem getD_pre (c Z : List Bool) (i : ℕ) (h : i < c.length) :
    (c ++ Z).getD i false = c.getD i false := List.getD_append _ _ _ _ h

theorem gen_sem (a : ℕ) : ∀ p idx f (cur : List Bool), cur.length = p → 1 ≤ p →
    (∀ j, 1 ≤ idx j ∧ idx j ≤ p) →
    (bfold cur (gen a p idx f)).getD (p + C a - 1) false =
      f (fun j => cur.getD (idx j - 1) false) := by
  induction a with
  | zero =>
    intro p idx f cur hl hp hidx
    have hf : (fun j : Fin 0 => cur.getD (idx j - 1) false) = fun j => j.elim0 :=
      funext fun j => j.elim0
    rw [hf]
    obtain ⟨c0, cs, rfl⟩ : ∃ c0 cs, cur = c0 :: cs := by
      cases cur with
      | nil => simp at hl; omega
      | cons c0 cs => exact ⟨c0, cs, rfl⟩
    simp only [List.length_cons] at hl
    subst hl
    simp only [gen, C]
    by_cases h : f (fun j => j.elim0) <;> simp [h, bfold, bval]
  | succ a ih =>
    intro p idx f cur hl hp hidx
    have hidx' : ∀ j : Fin a, 1 ≤ idx j.succ ∧ idx j.succ ≤ p := fun j => hidx j.succ
    simp only [gen, bfold_append]
    obtain ⟨Z1, hZ1, hZ1l⟩ := bfold_app cur (gen a p (fun j => idx j.succ) fun τ => f (Fin.cons true τ))
    set c1 := bfold cur (gen a p (fun j => idx j.succ) fun τ => f (Fin.cons true τ)) with hc1
    rw [gen_length] at hZ1l
    have v1 := ih p _ (fun τ => f (Fin.cons true τ)) cur hl hp hidx'
    rw [← hc1] at v1
    have hc1l : c1.length = p + C a := by rw [hZ1]; simp [hl, hZ1l]
    have hc1pre : ∀ i < p, c1.getD i false = cur.getD i false := by
      intro i hi; rw [hZ1]; exact getD_pre _ _ _ (by omega)
    obtain ⟨Z0, hZ0, hZ0l⟩ :=
      bfold_app c1 (gen a (p + C a) (fun j => idx j.succ) fun τ => f (Fin.cons false τ))
    set c0 := bfold c1 (gen a (p + C a) (fun j => idx j.succ) fun τ => f (Fin.cons false τ))
      with hc0
    rw [gen_length] at hZ0l
    have hCp := C_pos a
    have v0 := ih (p + C a) _ (fun τ => f (Fin.cons false τ)) c1 hc1l (by omega)
      (fun j => ⟨(hidx' j).1, by have := (hidx' j).2; omega⟩)
    rw [← hc0] at v0
    have hc0l : c0.length = p + 2 * C a := by rw [hZ0]; simp [hc1l, hZ0l]; omega
    have hc0pre : ∀ i < p + C a, c0.getD i false = c1.getD i false := by
      intro i hi; rw [hZ0]; exact getD_pre _ _ _ (by omega)

    have ex : ∀ j : Fin a, c1.getD (idx j.succ - 1) false = cur.getD (idx j.succ - 1) false :=
      fun j => hc1pre _ (by have := hidx' j; omega)
    simp only [ex] at v0
    have hx : c0.getD (idx 0 - 1) false = cur.getD (idx 0 - 1) false := by
      have := hidx 0
      rw [hc0pre _ (by omega), hc1pre _ (by omega)]
    have hf1 : c0.getD (p + C a - 1) false =
        f (Fin.cons true fun j => cur.getD (idx j.succ - 1) false) := by
      rw [hc0pre _ (by omega), v1]
    have hf0 : c0.getD (p + 2 * C a - 1) false =
        f (Fin.cons false fun j => cur.getD (idx j.succ - 1) false) := by
      rw [← v0]; congr 1; omega
    have hσ : (fun j => cur.getD (idx j - 1) false) =
        Fin.cons (cur.getD (idx 0 - 1) false) (fun j : Fin a => cur.getD (idx j.succ - 1) false) := by
      funext j
      refine Fin.cases ?_ ?_ j <;> simp
    rw [hσ]
    have h0 : 1 ≤ idx 0 ∧ idx 0 ≤ p := hidx 0

    simp only [bfold, List.foldl_cons, List.foldl_nil, bval]
    have e1 : p + (2 * C a + 4) - 1 = c0.length + 3 := by omega
    rw [show C (a + 1) = 2 * C a + 4 from rfl, e1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getD_cons_succ, List.getD_cons_zero]
    have g1 : ∀ (Z : List Bool) (i : ℕ), i < c0.length → (c0 ++ Z).getD i false = c0.getD i false :=
      fun Z i hi => getD_pre _ _ _ hi
    rw [show p + 2 * C a + 1 - 1 = c0.length by omega, show p + 2 * C a + 3 - 1 = c0.length + 2 by omega,
      show p + 2 * C a + 2 - 1 = c0.length + 1 by omega, show p + 2 * C a - 1 = p + 2 * C a - 1 from rfl]
    simp only [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self, List.getD_cons_zero]
    have g2 : ∀ Z : List Bool, (c0 ++ Z).getD (idx 0 - 1) false = c0.getD (idx 0 - 1) false :=
      fun Z => g1 Z _ (by omega)
    have g4 : ∀ (l : List Bool) (k : ℕ), (c0 ++ l).getD (c0.length + k) false = l.getD k false := by
      intro l k; rw [List.getD_append_right _ _ _ _ (by omega)]; simp
    have g3 : ∀ Z : List Bool, (c0 ++ Z).getD (p + 2 * C a - 1) false =
        c0.getD (p + 2 * C a - 1) false := fun Z => g1 Z _ (by omega)
    simp only [g2, g3, g4, List.getD_cons_succ, List.getD_cons_zero]
    rw [hx, hf1, hf0]
    cases cur.getD (idx 0 - 1) false <;> simp

theorem wfAux_append (r d : ℕ) (o : Bool) (X Y : List Rule) : ∀ j,
    wfAux r d o j (X ++ Y) = (wfAux r d o j X && wfAux r d o (j + X.length) Y) := by
  induction X with
  | nil => intro j; simp [wfAux]
  | cons rl X ih =>
    intro j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    congr 3; omega

theorem gen_wf (r d : ℕ) (o : Bool) (a : ℕ) : ∀ p idx f, 1 ≤ p → (∀ j, 1 ≤ idx j ∧ idx j ≤ p) →
    wfAux r d o p (gen a p idx f) = true := by
  induction a with
  | zero =>
    intro p idx f hp _
    simp only [gen]
    split <;> simp [wfAux] <;> omega
  | succ a ih =>
    intro p idx f hp hidx
    have hCp := C_pos a
    have h0 := hidx 0
    simp only [gen, wfAux_append, gen_length, Bool.and_eq_true]
    refine ⟨⟨ih _ _ _ hp fun j => hidx j.succ, ih _ _ _ (by omega) fun j =>
      ⟨(hidx j.succ).1, by have := (hidx j.succ).2; omega⟩⟩, ?_⟩
    simp [wfAux, gen_length]
    omega

theorem foldl_len {α β : Type} (g : List α → β → α) :
    ∀ (B : List β) (c : List α), (B.foldl (fun cur rl => cur ++ [g cur rl]) c).length =
      c.length + B.length := by
  intro B
  induction B with
  | nil => intro c; simp
  | cons b B ih => intro c; simp [ih]; omega

end PEqualNP.Outside.L_lib_24757

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24757 in
theorem PEqualNP.Outside.L_lib_24757 : ∀ (r a : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (idx : Fin a → ℕ) (f : (Fin a → Bool) → Bool), A ≠ [] →
  (∀ j : Fin a, 1 ≤ idx j ∧ idx j ≤ A.length) →
  ∃ Bk : List PEqualNP.UniformTemplate.Rule, Bk ≠ [] ∧ Bk.length ≤ (2 * a + 1) * 2 ^ a + 2 ∧
    (∀ o : Bool, PEqualNP.UniformTemplate.wfAux r (A ++ Bk).length o A.length Bk = true) ∧
    ∀ (n m : ℕ) (prv : List ℕ) (t : ℕ), t < n ^ r →
      Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (A ++ Bk).length) t =
        f (fun j => Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (idx j)) t) := by
  intro r a A idx f hA hidx
  have hp : 1 ≤ A.length := List.length_pos_of_ne_nil hA
  have hCp := C_pos a
  refine ⟨gen a A.length idx f, ?_, ?_, ?_, ?_⟩
  · intro h
    have := gen_length a A.length idx f
    rw [h] at this; simp at this; omega
  · rw [gen_length]; exact C_le a
  · intro o; exact gen_wf _ _ _ _ _ _ _ hp hidx
  · intro n m prv t ht
    set Bk := gen a A.length idx f with hBk
    set cur := (PEqualNP.UniformTemplate.round n r m A prv).map fun x => Nat.testBit x t with hcur
    have hcl : cur.length = A.length := by
      rw [hcur, List.length_map, PEqualNP.UniformTemplate.round, foldl_len]; simp
    have key : ∀ i, Nat.testBit (getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) i) t =
        (bfold cur Bk).getD (i - 1) false := by
      intro i
      rw [getRel, ← getD_map_tb, hcur, ← map_fold n r m prv t ht Bk _ (gen_bool _ _ _ _)]
      simp only [PEqualNP.UniformTemplate.round, List.foldl_append]
    simp only [key]
    obtain ⟨Z, hZ, _⟩ := bfold_app cur Bk
    have hpre : ∀ j, (bfold cur Bk).getD (idx j - 1) false = cur.getD (idx j - 1) false := by
      intro j; rw [hZ]; exact getD_pre _ _ _ (by have := hidx j; omega)
    simp only [hpre]
    rw [List.length_append, hBk, gen_length]
    exact gen_sem a A.length idx f cur hcl hp hidx
