import PEqualNP.Defs
import Mathlib.Data.Nat.Bits

namespace PEqualNP.Outside.L_lib_3031

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

structure Net (N : ℕ) where
  gs : List Gate
  ok : ∀ (j : ℕ) (h : j < gs.length), gs[j].op = .and ∧
    gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < N + j

abbrev Pred (N : ℕ) := (Fin N → Bool) → Prop

def vals {N} (A : Net N) (x : Fin N → Bool) :=
  (Circuit.mk A.gs 0).wires (List.ofFn x)

def Has {N} (A : Net N) (P : Pred N) :=
  ∃ i < N + A.gs.length, ∀ x, (vals A x).getD i false = true ↔ P x

def Ext {N} (A B : Net N) (k : ℕ) :=
  B.gs.length ≤ A.gs.length + k ∧ ∀ P, Has A P → Has B P

lemma andStep {N} {A : Net N} {P Q : Pred N} (hp : Has A P) (hq : Has A Q) :
    ∃ B, Ext A B 1 ∧ Has B (fun x => P x ∧ Q x) := by
  obtain ⟨i, hi, vi⟩ := hp
  obtain ⟨j, hj, vj⟩ := hq
  let g : Gate := ⟨.and, [i,j]⟩
  let B : Net N := ⟨A.gs ++ [g], by
    intro t ht
    by_cases h : t < A.gs.length
    · simpa [List.getElem_append_left h] using A.ok t h
    · have et : t = A.gs.length := by simp at ht; omega
      subst t
      simp [g, hi, hj]⟩
  have len (x : Fin N → Bool) : (vals A x).length = N + A.gs.length := by
    have aux (gs : List Gate) (w : List Bool) :
        ((Circuit.mk gs 0).wires w).length = w.length + gs.length := by
      induction gs generalizing w with
      | nil => simp [Circuit.wires]
      | cons a l ih =>
        change ((Circuit.mk l 0).wires (_ ++ [_])).length = _
        rw [ih]; simp; omega
    simpa [vals] using aux A.gs (List.ofFn x)
  have valB (x : Fin N → Bool) : vals B x = vals A x ++
      [(vals A x).getD i false && (vals A x).getD j false] := by
    simp [vals, B, Circuit.wires, List.foldl_append, g, GateOp.eval]
  refine ⟨B, ⟨by simp [B], ?_⟩, N + A.gs.length, by simp [B], ?_⟩
  · rintro R ⟨t, ht, vt⟩
    refine ⟨t, by simp [B]; omega, fun x => ?_⟩
    have h : t < (vals A x).length := by rwa [len]
    simpa [valB, List.getD_eq_getElem?_getD, List.getElem?_append_left h] using vt x
  · intro x
    rw [valB, ← len x]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Bool.and_eq_true] using
      and_congr (vi x) (vj x)

lemma andBank {N} (m : ℕ) (A : Net N) (P Q : Fin m → Pred N)
    (hp : ∀ i, Has A (P i)) (hq : ∀ i, Has A (Q i)) :
    ∃ B, Ext A B m ∧ ∀ i, Has B (fun x => P i x ∧ Q i x) := by
  induction m with
  | zero => exact ⟨A, ⟨by simp, fun _ h => h⟩, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨B, e, hb⟩ := ih (P ∘ Fin.succ) (Q ∘ Fin.succ) (fun i => hp i.succ)
      (fun i => hq i.succ)
    obtain ⟨C, f, hc⟩ := andStep (e.2 _ (hp 0)) (e.2 _ (hq 0))
    refine ⟨C, ⟨by have := e.1; have := f.1; omega, fun _ h => f.2 _ (e.2 _ h)⟩, ?_⟩
    exact Fin.cases hc (fun i => f.2 _ (hb i))

def child {n} (d : Bool) (i : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨Nat.bit d i.val, by have := i.isLt; cases d <;> simp [Nat.bit_val, pow_succ] <;> omega⟩

lemma child_all {n} (i : Fin (2^(n+1))) : ∃ d j, i = child d j := by
  have h : i.val < 2^n * 2 := lt_of_lt_of_eq i.isLt (pow_succ ..)
  refine ⟨i.val.bodd, ⟨i.val / 2, by omega⟩, Fin.ext ?_⟩
  exact (Nat.bit_bodd_div2 _).symm

def tailSet {n} (S : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.succ ∈ S)

lemma tailBound {n} (S : Finset (Fin (n+1))) :
    (tailSet S).card ≤ (S.erase 0).card := by
  rw [← Finset.card_image_of_injective (tailSet S) (Fin.succ_injective n)]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  simp_all [tailSet]

def fits {n} (S : Finset (Fin n)) (b : Fin n → Bool) (i : Fin (2^n)) :=
  ∀ j ∈ S, i.val.testBit j.val = b j

lemma child_match {n} (S : Finset (Fin (n+1))) (b : Fin (n+1) → Bool)
    (d : Bool) (i : Fin (2^n)) :
    fits S b (child d i) ↔ (0 ∈ S → d = b 0) ∧ fits (tailSet S) (b ∘ Fin.succ) i := by
  have hz : (child d i).val.testBit 0 = d := Nat.bodd_bit _ _
  have hs (j : Fin n) : (child d i).val.testBit j.succ.val = i.val.testBit j.val :=
    Nat.testBit_bit_succ _ _ _
  constructor
  · intro h
    exact ⟨fun h0 => hz.symm.trans (h 0 h0), fun j hj => (hs j).symm.trans
      (h j.succ (by simpa [tailSet] using hj))⟩
  · rintro ⟨h0, ht⟩
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact fun h => hz.trans (h0 h)
    · exact fun hj => (hs j).trans (ht j (by simpa [tailSet] using hj))

def cube {N n} (F : Fin (2^n) → Pred N) (S : Finset (Fin n)) (b : Fin n → Bool) : Pred N :=
  fun x => ∀ i, fits S b i → F i x

lemma splitCube {N n} (F : Fin (2^(n+1)) → Pred N) (S : Finset (Fin (n+1)))
    (b : Fin (n+1) → Bool) (x : Fin N → Bool) :
    cube F S b x ↔ ∀ d, (0 ∈ S → d = b 0) →
      cube (F ∘ child d) (tailSet S) (b ∘ Fin.succ) x := by
  constructor
  · intro h d hd i hi
    exact h _ ((child_match ..).2 ⟨hd,hi⟩)
  · intro h i hi
    obtain ⟨d, j, rfl⟩ := child_all i
    obtain ⟨hd, hj⟩ := (child_match ..).1 hi
    exact h d hd j hj

def cost (n p : ℕ) := 2^n * (2^(p+1) - 1)

lemma budget (n p : ℕ) : 2^n + cost n (p+1) + cost n p + cost n p ≤ cost (n+1) (p+1) := by
  simp only [cost, pow_succ 2 (p+1), pow_succ 2 n, Nat.mul_assoc]
  have h : 0 < (2:ℕ)^(p+1) := by positivity
  generalize (2:ℕ)^(p+1) = a at h ⊢
  cases a with
  | zero => omega
  | succ a =>
    simp only [Nat.succ_mul, Nat.succ_sub_one]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    omega

lemma build {N} (n p : ℕ) (A : Net N) (F : Fin (2^n) → Pred N) (hf : ∀ i, Has A (F i)) :
    ∃ B, Ext A B (cost n p) ∧
      ∀ (S : Finset (Fin n)) b, S.card ≤ p → Has B (cube F S b) := by
  classical
  induction n generalizing p A with
  | zero =>
    refine ⟨A, ⟨by omega, fun _ h => h⟩, ?_⟩
    intro S b _
    have he : cube F S b = F 0 := by
      funext x
      apply propext
      constructor
      · exact fun h => h 0 (fun j => j.elim0)
      · intro h i _
        have : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
        rwa [this]
    rw [he]; exact hf 0
  | succ n ih =>
    let G (i : Fin (2^n)) : Pred N := fun x => F (child false i) x ∧ F (child true i) x
    obtain ⟨B, e, hg⟩ := andBank (2^n) A (F ∘ child false) (F ∘ child true)
      (fun i => hf _) (fun i => hf _)
    obtain ⟨C, f, hfree⟩ := ih p B G hg
    have free (S : Finset (Fin (n+1))) (b : Fin (n+1) → Bool) (hs : S.card ≤ p)
        (hz : 0 ∉ S) : Has C (cube F S b) := by
      have ht := tailBound S
      rw [Finset.erase_eq_of_notMem hz] at ht
      have he : cube F S b = cube G (tailSet S) (b ∘ Fin.succ) := by
        funext x; apply propext
        rw [splitCube]
        constructor
        · intro h i hi
          exact ⟨h false (by simp [hz]) i hi, h true (by simp [hz]) i hi⟩
        · intro h d _ i hi
          cases d
          · exact (h i hi).1
          · exact (h i hi).2
      rw [he]; exact hfree _ _ (le_trans ht hs)
    cases p with
    | zero =>
      refine ⟨C, ⟨?_, fun _ h => f.2 _ (e.2 _ h)⟩, ?_⟩
      · have h := f.1
        have h' := e.1
        simp [cost, pow_succ] at h ⊢
        omega
      · intro S b hs
        apply free S b hs
        have : S = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [this]
    | succ p =>
      obtain ⟨D, g, h0⟩ := ih p C (F ∘ child false) (fun i => f.2 _ (e.2 _ (hf _)))
      obtain ⟨E, t, h1⟩ := ih p D (F ∘ child true) (fun i => g.2 _ (f.2 _ (e.2 _ (hf _))))
      refine ⟨E, ⟨?_, fun _ h => t.2 _ (g.2 _ (f.2 _ (e.2 _ h)))⟩, ?_⟩
      · have := e.1; have := f.1; have := g.1; have := t.1; have := budget n p
        omega
      · intro S b hs
        by_cases hz : 0 ∈ S
        · have ht := tailBound S
          rw [Finset.card_erase_of_mem hz] at ht
          have he : cube F S b = cube (F ∘ child (b 0)) (tailSet S) (b ∘ Fin.succ) := by
            funext x; apply propext; rw [splitCube]; simp [hz]
          rw [he]
          cases b 0
          · exact t.2 _ (h0 _ _ (by omega))
          · exact h1 _ _ (by omega)
        · exact t.2 _ (g.2 _ (free S b hs hz))

end PEqualNP.Outside.L_lib_3031

open PEqualNP.Outside.L_lib_3031 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.L_lib_3031 : (∀ n p : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  ∃ out : Finset (Fin n) → (Fin n → Bool) → ℕ,
    (∀ g ∈ C.gates, g.op = .and ∧ g.inputs.length = 2) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2^n) C ∧
    C.size ≤ 2^n * (2^(p+1) - 1) ∧
    ∀ (S : Finset (Fin n)) (b : Fin n → Bool), S.card ≤ p →
      out S b < 2^n + C.size ∧
      ∀ x : Fin (2^n) → Bool,
        ((C.wires (List.ofFn x)).getD (out S b) false = true ↔
          ∀ i : Fin (2^n), (∀ j ∈ S, i.val.testBit j.val = b j) → x i = true)) := by
  classical
  intro n p
  let A : Net (2^n) := ⟨[], by simp⟩
  let F (i : Fin (2^n)) : Pred (2^n) := fun x => x i = true
  have hf (i) : Has A (F i) := by
    refine ⟨i.val, by simp [A], fun x => ?_⟩
    simp [vals, A, Circuit.wires, List.getD_eq_getElem?_getD, F]
  obtain ⟨B, e, hb⟩ := build n p A F hf
  let C : Circuit := ⟨B.gs, 0⟩
  let out (S : Finset (Fin n)) (b : Fin n → Bool) :=
    if h : S.card ≤ p then (hb S b h).choose else 0
  refine ⟨C, out, ?_, ?_, ?_, ?_⟩
  · intro g h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨(B.ok j hj).1, (B.ok j hj).2.1⟩
  · intro j hj i hi
    have h : j < B.gs.length := hj
    exact (B.ok j h).2.2 i (by simpa [gateAt, C, List.getD_eq_getElem?_getD, h] using hi)
  · simpa [C, Circuit.size, A, cost] using e.1
  · intro S b hs
    simpa only [out, dite_eq_left hs, C, Circuit.size, vals, cube, fits, F] using
      (hb S b hs).choose_spec
