import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28873_aux

def N0 : List (List ℕ) := [[1, 2, 4], [0, 2, 3], [3, 4], [0, 2, 4], [1, 2, 3]]

def memB (xs : List ℕ) (v : ℕ) : Bool := xs.any (fun x => x == v)
def subB (xs ys : List ℕ) : Bool := xs.all (fun x => memB ys x)

theorem mem_of_memB {xs : List ℕ} {v : ℕ} (h : memB xs v = true) : v ∈ xs := by
  simp only [memB, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨y, hy, hyv⟩ := h
  exact hyv ▸ hy

def InWalk (w : ℕ → ℕ) (xs : List ℕ) : Prop := ∀ x, x ∈ xs → ∃ i, w i = x

theorem inWalk_sub {w : ℕ → ℕ} {xs ys : List ℕ} (h : subB xs ys = true) (hw : InWalk w ys) : InWalk w xs := by
  intro x hx
  simp only [subB, List.all_eq_true] at h
  exact hw x (mem_of_memB (h x hx))

theorem inWalk_cons {w : ℕ → ℕ} {xs : List ℕ} {z : ℕ} (hw : InWalk w xs) (hz : ∃ i, w i = z) :
    InWalk w (z :: xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · subst h; exact hz
  · exact hw x h

def Ref (P Q : List ℕ) : Prop :=
  ∀ p q : ℕ → ℕ, (∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) []) →
    (∀ i j : ℕ, p i ≠ q j) → InWalk p P → InWalk q Q → False

def AllRef (done : List (List ℕ × List ℕ)) : Prop := ∀ pq, pq ∈ done → Ref pq.1 pq.2

def nth : List (List ℕ × List ℕ) → ℕ → Option (List ℕ × List ℕ)
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, k + 1 => nth l k

theorem nth_mem : ∀ (l : List (List ℕ × List ℕ)) (k : ℕ) (a : List ℕ × List ℕ), nth l k = some a → a ∈ l
  | [], _, _, h => by simp [nth] at h
  | b :: l, 0, a, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      exact List.mem_cons.mpr (Or.inl rfl)
  | _ :: l, k + 1, a, h => List.mem_cons.mpr (Or.inr (nth_mem l k a h))

def kidP (done : List (List ℕ × List ℕ)) (P Q : List ℕ) (z : ℕ) : ℕ → Bool
  | 0 => memB Q z
  | k + 1 => match nth done k with
    | some pq => subB pq.1 (z :: P) && subB pq.2 Q
    | none => false

def kidQ (done : List (List ℕ × List ℕ)) (P Q : List ℕ) (z : ℕ) : ℕ → Bool
  | 0 => memB P z
  | k + 1 => match nth done k with
    | some pq => subB pq.1 P && subB pq.2 (z :: Q)
    | none => false

def kidsOk (f : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], [] => true
  | z :: zs, k :: ks => f z k && kidsOk f zs ks
  | _, _ => false

theorem kidsOk_mem (f : ℕ → ℕ → Bool) :
    ∀ (zs ks : List ℕ), kidsOk f zs ks = true → ∀ z, z ∈ zs → ∃ k, f z k = true
  | [], [], _, _, hz => by cases hz
  | [], _ :: _, h, _, _ => by simp [kidsOk] at h
  | _ :: _, [], h, _, _ => by simp [kidsOk] at h
  | z0 :: zs, k :: ks, h, z, hz => by
      simp only [kidsOk, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hz with e | e
      · subst e; exact ⟨k, h.1⟩
      · exact kidsOk_mem f zs ks h.2 z e

inductive Ent where
  | sp (x : ℕ) (P Q : List ℕ) (kids : List ℕ) : Ent
  | sq (x : ℕ) (P Q : List ℕ) (kids : List ℕ) : Ent

def Ent.pq : Ent → List ℕ × List ℕ
  | .sp _ P Q _ => (P, Q)
  | .sq _ P Q _ => (P, Q)

def entOk (done : List (List ℕ × List ℕ)) : Ent → Bool
  | .sp x P Q kids => memB P x && kidsOk (kidP done P Q) (N0.getD x []) kids
  | .sq x P Q kids => memB Q x && kidsOk (kidQ done P Q) (N0.getD x []) kids

theorem kidP_sound (done : List (List ℕ × List ℕ)) (hd : AllRef done) (P Q : List ℕ) (p q : ℕ → ℕ)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) (hP : InWalk p P) (hQ : InWalk q Q) (z k : ℕ)
    (hz : ∃ i, p i = z) (h : kidP done P Q z k = true) : False := by
  cases k with
  | zero =>
    simp only [kidP] at h
    obtain ⟨i, hi⟩ := hz
    obtain ⟨j, hj⟩ := hQ z (mem_of_memB h)
    exact hdisj i j (hi.trans hj.symm)
  | succ k =>
    cases hn : nth done k with
    | none => simp [kidP, hn] at h
    | some pq =>
      simp only [kidP, hn, Bool.and_eq_true] at h
      exact hd pq (nth_mem done k pq hn) p q hstep hdisj (inWalk_sub h.1 (inWalk_cons hP hz)) (inWalk_sub h.2 hQ)

theorem kidQ_sound (done : List (List ℕ × List ℕ)) (hd : AllRef done) (P Q : List ℕ) (p q : ℕ → ℕ)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) (hP : InWalk p P) (hQ : InWalk q Q) (z k : ℕ)
    (hz : ∃ j, q j = z) (h : kidQ done P Q z k = true) : False := by
  cases k with
  | zero =>
    simp only [kidQ] at h
    obtain ⟨j, hj⟩ := hz
    obtain ⟨i, hi⟩ := hP z (mem_of_memB h)
    exact hdisj i j (hi.trans hj.symm)
  | succ k =>
    cases hn : nth done k with
    | none => simp [kidQ, hn] at h
    | some pq =>
      simp only [kidQ, hn, Bool.and_eq_true] at h
      exact hd pq (nth_mem done k pq hn) p q hstep hdisj (inWalk_sub h.1 hP) (inWalk_sub h.2 (inWalk_cons hQ hz))

theorem entry_sound (done : List (List ℕ × List ℕ)) (hd : AllRef done) (e : Ent)
    (h : entOk done e = true) : Ref e.pq.1 e.pq.2 := by
  cases e with
  | sp x P Q kids =>
    simp only [entOk, Bool.and_eq_true] at h
    show Ref P Q
    intro p q hstep hdisj hP hQ
    obtain ⟨i, hi⟩ := hP x (mem_of_memB h.1)
    have hm : p (i + 1) ∈ N0.getD x [] := by rw [← hi]; exact (hstep i).1
    obtain ⟨k, hk⟩ := kidsOk_mem _ _ _ h.2 _ hm
    exact kidP_sound done hd P Q p q hstep hdisj hP hQ _ k ⟨i + 1, rfl⟩ hk
  | sq x P Q kids =>
    simp only [entOk, Bool.and_eq_true] at h
    show Ref P Q
    intro p q hstep hdisj hP hQ
    obtain ⟨j, hj⟩ := hQ x (mem_of_memB h.1)
    have hm : q (j + 1) ∈ N0.getD x [] := by rw [← hj]; exact (hstep j).2
    obtain ⟨k, hk⟩ := kidsOk_mem _ _ _ h.2 _ hm
    exact kidQ_sound done hd P Q p q hstep hdisj hP hQ _ k ⟨j + 1, rfl⟩ hk

def allOk : List (List ℕ × List ℕ) → List Ent → Bool
  | _, [] => true
  | done, e :: es => entOk done e && allOk (done ++ [e.pq]) es

theorem allOk_sound : ∀ (es : List Ent) (done : List (List ℕ × List ℕ)), AllRef done →
    allOk done es = true → ∀ e, e ∈ es → Ref e.pq.1 e.pq.2
  | [], _, _, _, _, he => by cases he
  | e0 :: es, done, hd, h, e, he => by
      simp only [allOk, Bool.and_eq_true] at h
      have h0 := entry_sound done hd e0 h.1
      have hd' : AllRef (done ++ [e0.pq]) := by
        intro pq hpq
        rcases List.mem_append.mp hpq with h1 | h1
        · exact hd pq h1
        · rw [List.mem_singleton] at h1
          subst h1
          exact h0
      rcases List.mem_cons.mp he with h2 | h2
      · subst h2; exact h0
      · exact allOk_sound es (done ++ [e0.pq]) hd' h.2 e h2

def cert : List Ent := [
  .sq 3 [0, 2, 4] [3] [0, 0, 0],
  .sp 2 [0, 2] [3] [0, 1],
  .sq 1 [0, 2] [1] [0, 0, 2],
  .sq 2 [3, 4] [2] [0, 0],
  .sq 1 [0, 3, 4] [1] [0, 4, 0],
  .sp 4 [0, 4] [1] [0, 3, 5],
  .sp 0 [0] [1] [0, 3, 6]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_cert : allOk [] cert = true := by decide +kernel

theorem h_root : cert.any (fun e => subB e.pq.1 [0] && subB e.pq.2 [1]) = true := by decide +kernel

theorem main_aux :
    let N : List (List ℕ) := N0
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  obtain ⟨e, he, hr⟩ := List.any_eq_true.mp h_root
  simp only [Bool.and_eq_true] at hr
  have hR := allOk_sound cert [] (fun pq h => by cases h) h_cert e he
  have hPa : InWalk p [0] := fun x hx => ⟨0, by rw [List.mem_singleton.mp hx]; exact hp0⟩
  have hQb : InWalk q [1] := fun x hx => ⟨0, by rw [List.mem_singleton.mp hx]; exact hq0⟩
  exact hR p q hstep hdisj (inWalk_sub hr.1 hPa) (inWalk_sub hr.2 hQb)

end PEqualNP.Outside.L_lib_28873_aux

theorem PEqualNP.Outside.L_lib_28873 : (
  let N : List (List ℕ) := [[1, 2, 4], [0, 2, 3], [3, 4], [0, 2, 4], [1, 2, 3]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
       (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
       (∀ i j : ℕ, p i ≠ q j))
  ) := by
  exact PEqualNP.Outside.L_lib_28873_aux.main_aux
