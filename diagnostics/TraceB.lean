import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_613_aux


def colF {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * a) % 3).toNat)

def offsetL (r : ℕ) (w : List (Fin r × Bool)) (t : ℕ) (v : Fin r) : ℤ :=
  ((w.take t).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum

lemma colF_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : colF f v 0 = f v := by
  ext
  simp only [colF, Fin.val_ofNat]
  have hv := (f v).isLt
  omega

lemma colF_eq_iff {n : ℕ} (f : Fin n → Fin 3) (u v : Fin n) (a b : ℤ) :
    colF f u a = colF f v b ↔
      (((f u).val : ℤ) + 2 * a) % 3 = (((f v).val : ℤ) + 2 * b) % 3 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [colF, Fin.val_ofNat] at hv
    omega
  · intro h
    ext
    simp only [colF, Fin.val_ofNat, h]

lemma offsetL_zero (r : ℕ) (w : List (Fin r × Bool)) (v : Fin r) :
    offsetL r w 0 v = 0 := by
  simp [offsetL]

lemma offsetL_succ {r : ℕ} (w : List (Fin r × Bool)) {t : ℕ} (ht : t < w.length) (v : Fin r) :
    offsetL r w (t + 1) v =
      offsetL r w t v + if (w[t]).1 = v then (if (w[t]).2 then (1 : ℤ) else -1) else 0 := by
  unfold offsetL
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

lemma offsetL_append_left {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) {t : ℕ}
    (ht : t ≤ u₁.length) (v : Fin r) :
    offsetL r (u₁ ++ u₂) t v = offsetL r u₁ t v := by
  unfold offsetL
  rw [List.take_append_of_le_length ht]

lemma offsetL_append_right {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) (t : ℕ) (v : Fin r) :
    offsetL r (u₁ ++ u₂) (u₁.length + t) v = offsetL r u₁ u₁.length v + offsetL r u₂ t v := by
  unfold offsetL
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_append, List.sum_append]
  simp

end PEqualNP.Outside.L_pcx_613_aux
namespace PEqualNP.Outside.L_pcx_613_aux

def Changed {n : ℕ} (a b : Fin n → Fin 3) :=
  ∃ v, a v ≠ b v ∧ ∀ u,u ≠ v → a u=b u

lemma neighbors {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (z : ℤ) :
    colF f v z ≠ colF f v (z+1) ∧ colF f v z ≠ colF f v (z-1) ∧
    colF f v (z+1) ≠ colF f v (z-1) := by
  simp only [ne_eq,colF_eq_iff]
  omega

lemma liftStep {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (z : ℤ) (c : Fin 3)
    (diff : colF f v z ≠ c) : ∃ s : Bool,colF f v (z+(if s then 1 else -1))=c := by
  have ⟨hp,hm,hpm⟩ := neighbors f v z
  by_cases ep : colF f v (z+1)=c
  · exact ⟨true,ep⟩
  refine ⟨false,?_⟩
  change colF f v (z-1)=c
  have three (a b c d : Fin 3) (ab : a≠b) (ac : a≠c) (bc : b≠c) (ad : a≠d) (bd : b≠d) : c=d := by
    omega
  exact three _ _ _ _ hp hm hpm diff ep

lemma liftTrace {n : ℕ} (f : Fin n → Fin 3) (g : ℕ → Fin n → Fin 3) (start : g 0=f) :
    ∀ m,(∀ t < m,Changed (g t) (g (t+1))) →
    ∃ u : List (Fin n × Bool),u.length=m ∧ ∀ t ≤ m,∀ v,colF f v (offsetL n u t v)=g t v := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨[],rfl,?_⟩
    intro t ht v
    have e : t=0 := by omega
    subst t
    rw [offsetL_zero,colF_zero,start]
  | succ m ih =>
    intro changes
    obtain ⟨u,ulen,rep⟩ := ih (fun t ht=>changes t (by omega))
    obtain ⟨v,hv,others⟩ := changes m (by omega)
    obtain ⟨s,hs⟩ := liftStep f v (offsetL n u m v) (g (m+1) v) (by rwa [rep m (by omega)])
    refine ⟨u++[(v,s)],by simp [ulen],?_⟩
    intro t ht a
    by_cases earlier : t ≤ m
    · rw [offsetL_append_left _ _ (by omega)]
      exact rep t earlier a
    · have eq : t=u.length+1 := by omega
      rw [eq,offsetL_append_right,ulen]
      by_cases av : a=v
      · subst a
        simpa [offsetL,ulen] using hs
      · have va := Ne.symm av
        simpa [offsetL,va] using (rep m (by omega) a).trans (others a av)

lemma stepsTrace {n : ℕ} (f : Fin n → Fin 3) (u : List (Fin n × Bool)) :
    ∀ t < u.length,Changed (fun v=>colF f v (offsetL n u t v)) (fun v=>colF f v (offsetL n u (t+1) v)) := by
  intro t ht
  let v := (u[t]).1
  refine ⟨v,?_,?_⟩
  · change colF f v (offsetL n u t v) ≠ colF f v (offsetL n u (t+1) v)
    rw [offsetL_succ u ht]
    have h := neighbors f v (offsetL n u t v)
    simp only [v,if_true]
    cases hs : (u[t]).2 <;> simp [hs,v] at * <;> tauto
  · intro a ne
    change colF f a (offsetL n u t a) = colF f a (offsetL n u (t+1) a)
    rw [offsetL_succ u ht]
    have diff : (u[t]).1 ≠ a := Ne.symm ne
    simp [diff]

end PEqualNP.Outside.L_pcx_613_aux
