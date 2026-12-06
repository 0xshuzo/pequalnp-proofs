import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28773_aux

private def base : List (List ℕ) := [[2, 6], [3, 7], [1, 8], [7, 9], [0, 5], [0, 2], [1, 2], [4, 10], [1, 3], [4, 7], [4, 5]]
private def n : ℕ := 11
private def s : ℕ := 2
private def t : ℕ := 7
private abbrev Arcs := List (ℕ × ℕ)
private abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v<n → (∀ w∈base.getD v [], w∈M.getD v []) ∧
    (∀ w∈M.getD v [], w<n ∧ w≠v) ∧ 3≤(M.getD v []).toFinset.card
private abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0=s ∧ q 0=t ∧
    (∀ i, (p (i+1)∈M.getD (p i) [] ∧ q (i+1)∈M.getD (q i) [])) ∧
    (∀ i j, p i≠q j)

private def edgeOk (extra : Arcs) (v w : ℕ) : Bool :=
  (decide (v<n) && (base.getD v []).contains w) || extra.contains (v,w)
private def enables (extra : Arcs) (p q : List ℕ) : Bool :=
  (p.contains s && q.contains t) &&
    (p.all (fun v => !(q.contains v) && p.any (edgeOk extra v)) &&
     q.all (fun v => q.any (edgeOk extra v)))

private theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a∈P)
    (next : ∀ v∈P, ∃ w∈P, w∈M.getD v []) :
    ∃ p : ℕ → ℕ, p 0=a ∧ (∀ i,p i∈P) ∧ (∀ i,p (i+1)∈M.getD (p i) []) := by
  let f (x : {v : ℕ // v∈P}) : {v : ℕ // v∈P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v∈P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val,rfl,fun i => (p i).prop,?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

private theorem enabled (M : List (List ℕ)) (hM : Extends M) (extra : Arcs)
    (yes : ∀ v w,(v,w)∈extra → w∈M.getD v [])
    (P Q : List ℕ) (h : enables extra P Q=true) : Win M := by
  have parts := Bool.and_eq_true_iff.mp h
  have start := Bool.and_eq_true_iff.mp parts.1
  have okay := Bool.and_eq_true_iff.mp parts.2
  have take (v w : ℕ) (e : edgeOk extra v w=true) : w∈M.getD v [] := by
    rcases Bool.or_eq_true_iff.mp e with h | h
    · have a := Bool.and_eq_true_iff.mp h
      exact (hM v (of_decide_eq_true a.1)).1 w (List.contains_iff_mem.mp a.2)
    · exact yes v w (List.contains_iff_mem.mp h)
  have hP (v : ℕ) (hv : v∈P) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp okay.1 _ hv)
  have stepP (v : ℕ) (hv : v∈P) : ∃ w∈P,w∈M.getD v [] := by
    obtain ⟨w,hw,e⟩ := List.any_eq_true.mp (hP v hv).2
    exact ⟨w,hw,take v w e⟩
  have stepQ (v : ℕ) (hv : v∈Q) : ∃ w∈Q,w∈M.getD v [] := by
    obtain ⟨w,hw,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp okay.2 _ hv)
    exact ⟨w,hw,take v w e⟩
  obtain ⟨p,hp,pin,pm⟩ := chain M P s (List.contains_iff_mem.mp start.1) stepP
  obtain ⟨q,hq,qin,qm⟩ := chain M Q t (List.contains_iff_mem.mp start.2) stepQ
  refine ⟨p,q,hp,hq,fun i => ⟨pm i,qm i⟩,?_⟩
  intro i j eq
  have no : p i∉Q := by simpa using (hP (p i) (pin i)).1
  exact no (by rw [eq]; exact qin j)

private def cannot (blocked : Arcs) (v : ℕ) : Bool :=
  (decide (v<n) && decide ((base.getD v []).toFinset.card<3)) &&
    (List.range n).all (fun w => (w==v) || ((base.getD v []).contains w || blocked.contains (v,w)))

private theorem impossible (M : List (List ℕ)) (hM : Extends M) (blocked : Arcs)
    (no : ∀ v w,(v,w)∈blocked → w∉M.getD v [])
    (v : ℕ) (h : cannot blocked v=true) : False := by
  have top := Bool.and_eq_true_iff.mp h
  have sizes := Bool.and_eq_true_iff.mp top.1
  have valid := hM v (of_decide_eq_true sizes.1)
  have subset : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨lt,neq⟩ := valid.2.1 w hw
    have cover := List.all_eq_true.mp top.2 w (List.mem_range.mpr lt)
    rcases Bool.or_eq_true_iff.mp cover with eq | e
    · exact (neq (beq_iff_eq.mp eq)).elim
    · rcases Bool.or_eq_true_iff.mp e with e | e
      · exact List.contains_iff_mem.mp e
      · exact (no v w (List.contains_iff_mem.mp e) hw).elim
  have card := Finset.card_le_card subset
  have lower := valid.2.2
  have upper : (base.getD v []).toFinset.card<3 := of_decide_eq_true sizes.2
  omega

private inductive Cert where
  | good (p q : List ℕ)
  | bad (v : ℕ)
  | test (v w : ℕ) (yes no : Cert)

private def valid : Cert → Arcs → Arcs → Bool
  | .good p q, A, _ => enables A p q
  | .bad v, _, B => cannot B v
  | .test v w p q, A, B => valid p ((v,w)::A) B && valid q A ((v,w)::B)

private theorem sound (M : List (List ℕ)) (hM : Extends M)
    (c : Cert) (A B : Arcs) (yes : ∀ v w,(v,w)∈A → w∈M.getD v [])
    (no : ∀ v w,(v,w)∈B → w∉M.getD v []) (h : valid c A B=true) : Win M := by
  induction c generalizing A B with
  | good p q => exact enabled M hM A yes p q h
  | bad v => exact (impossible M hM B no v h).elim
  | test v w u z ihu ihz =>
    change (valid u ((v,w)::A) B && valid z A ((v,w)::B))=true at h
    have H := Bool.and_eq_true_iff.mp h
    by_cases hw : w∈M.getD v []
    · refine ihu ((v,w)::A) B (fun x y hx => ?_) no H.1
      rcases List.mem_cons.mp hx with e | e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact hw
      · exact yes x y e
    · refine ihz A ((v,w)::B) yes (fun x y hx => ?_) H.2
      rcases List.mem_cons.mp hx with e | e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact hw
      · exact no x y e

private def piece0 : Cert :=
  (.test 4 1 (.good [0, 2, 3, 8, 9] [1, 4, 6, 7, 10]) (.test 4 2 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 3 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 6 (.good [0, 2, 3, 8, 9] [1, 4, 6, 7, 10]) (.test 4 7 (.good [0, 2, 3, 8, 9] [1, 4, 6, 7, 10]) (.test 4 8 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 9 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 10 (.good [0, 2, 3, 8, 9] [1, 4, 6, 7, 10]) (.bad 4)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece0_ok : valid piece0 [(9,0)] []=true := by
  decide +kernel

private def piece2 : Cert :=
  (.test 4 1 (.test 3 0 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 1 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.test 8 0 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 2 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 4 (.good [0, 2, 4, 8, 9] [1, 3, 5, 6, 7, 10]) (.test 8 5 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 6 (.good [2, 6, 8] [1, 3, 4, 5, 7, 9, 10]) (.test 8 7 (.test 6 0 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10]) (.test 6 3 (.test 1 0 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 2 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 4 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 5 (.good [1, 2, 5, 10] [0, 3, 4, 6, 7, 8, 9]) (.test 1 6 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10]) (.test 1 8 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 9 (.good [1, 2, 9] [0, 3, 4, 5, 6, 7, 8, 10]) (.test 1 10 (.good [1, 2, 5, 10] [0, 3, 4, 6, 7, 8, 9]) (.bad 1))))))))) (.test 6 4 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10]) (.test 6 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.test 6 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.test 6 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.test 6 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.test 6 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.bad 6))))))))) (.test 8 9 (.good [0, 2, 4, 8, 9] [1, 3, 5, 6, 7, 10]) (.test 8 10 (.good [2, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 8))))))))) (.test 5 4 (.good [0, 1, 2, 3] [4, 5, 7, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.test 8 0 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 2 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 4 (.good [0, 1, 2, 3] [4, 5, 7, 8, 9, 10]) (.test 8 5 (.good [0, 1, 2, 3] [4, 5, 7, 8, 9, 10]) (.test 8 6 (.good [2, 6, 8] [1, 3, 4, 7, 9, 10]) (.test 8 7 (.good [0, 1, 2, 3, 4] [5, 7, 8, 9, 10]) (.test 8 9 (.good [0, 1, 2, 3, 4] [5, 7, 8, 9, 10]) (.test 8 10 (.good [0, 1, 2, 3, 4] [5, 7, 8, 9, 10]) (.bad 8))))))))) (.test 5 9 (.good [1, 2, 3, 4, 6] [5, 7, 9, 10]) (.test 5 10 (.good [1, 2, 3, 4, 6] [5, 7, 9, 10]) (.bad 5))))))))) (.test 3 2 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 4 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.test 8 0 (.good [0, 2, 4, 8] [3, 5, 7, 9, 10]) (.test 8 2 (.good [0, 2, 4, 8] [3, 5, 7, 9, 10]) (.test 8 4 (.good [0, 2, 4, 8] [3, 5, 7, 9, 10]) (.test 8 5 (.good [2, 5, 8, 10] [0, 1, 4, 6, 7]) (.test 8 6 (.good [2, 6, 8] [1, 4, 7, 9, 10]) (.test 8 7 (.test 6 0 (.good [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 10]) (.test 6 3 (.test 1 0 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 2 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 4 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 5 (.good [1, 2, 5, 10] [0, 3, 4, 6, 7, 8, 9]) (.test 1 6 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10]) (.test 1 8 (.good [0, 1, 2, 4, 8] [3, 5, 6, 7, 9, 10]) (.test 1 9 (.good [1, 2, 9] [0, 3, 4, 5, 6, 7, 8, 10]) (.test 1 10 (.good [1, 2, 5, 10] [0, 3, 4, 6, 7, 8, 9]) (.bad 1))))))))) (.test 6 4 (.good [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 10]) (.test 6 5 (.good [1, 2, 3, 4, 8] [0, 5, 6, 7, 9, 10]) (.test 6 7 (.good [1, 2, 3, 4, 8] [0, 5, 6, 7, 9, 10]) (.test 6 8 (.good [1, 2, 3, 5, 9] [0, 4, 6, 7, 8, 10]) (.test 6 9 (.good [1, 2, 3, 4, 8] [0, 5, 6, 7, 9, 10]) (.test 6 10 (.good [1, 2, 3, 4, 8] [0, 5, 6, 7, 9, 10]) (.bad 6))))))))) (.test 8 9 (.good [0, 2, 4, 8, 9] [1, 3, 5, 6, 7, 10]) (.test 8 10 (.good [2, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 8))))))))) (.test 5 4 (.good [0, 1, 2, 3, 9] [4, 5, 7, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8] [1, 5, 6, 7, 9, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8] [1, 5, 6, 7, 9, 10]) (.test 5 8 (.test 8 0 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 2 (.good [0, 2, 5, 8] [1, 3, 4, 6, 7, 9, 10]) (.test 8 4 (.good [0, 1, 2, 3, 9] [4, 5, 7, 8, 10]) (.test 8 5 (.good [0, 1, 2, 3, 9] [4, 5, 7, 8, 10]) (.test 8 6 (.good [2, 6, 8] [1, 4, 7, 9, 10]) (.test 8 7 (.good [1, 2, 3, 4, 9] [5, 7, 8, 10]) (.test 8 9 (.good [1, 2, 3, 4, 6] [5, 7, 8, 9, 10]) (.test 8 10 (.good [1, 2, 3, 4, 6] [5, 7, 8, 9, 10]) (.bad 8))))))))) (.test 5 9 (.good [0, 2, 3, 4, 8] [1, 5, 6, 7, 9, 10]) (.test 5 10 (.good [0, 2, 3, 4, 8] [1, 5, 6, 7, 9, 10]) (.bad 5))))))))) (.test 3 5 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 6 (.good [2, 3, 6, 8] [1, 4, 7, 9, 10]) (.test 3 8 (.good [2, 3, 6, 8] [1, 4, 7, 9, 10]) (.test 3 10 (.good [2, 3, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 3))))))))) (.test 4 2 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 3 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 6 (.test 0 1 (.good [2, 3, 4, 6, 8, 9] [0, 1, 5, 7, 10]) (.test 0 3 (.test 1 0 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10]) (.test 5 4 (.good [0, 1, 2] [4, 5, 7, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10]) (.test 5 9 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10]) (.test 5 10 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10]) (.bad 5))))))))) (.test 1 2 (.good [1, 2, 5] [0, 3, 4, 7, 8, 9, 10]) (.test 1 4 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 5 (.good [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10]) (.test 1 6 (.good [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10]) (.test 1 8 (.good [1, 2, 5, 8] [0, 3, 4, 7, 9, 10]) (.test 1 9 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10]) (.test 1 10 (.good [1, 2, 5, 10] [0, 3, 4, 7, 8, 9]) (.bad 1))))))))) (.test 0 4 (.good [1, 2, 3, 9] [0, 4, 5, 7, 10]) (.test 0 5 (.good [1, 2, 3, 9] [0, 4, 5, 7, 10]) (.test 0 7 (.good [1, 2, 3, 9] [0, 4, 5, 7, 10]) (.test 0 8 (.test 2 0 (.good [0, 2, 5] [1, 4, 6, 7, 8, 9, 10]) (.test 2 3 (.good [2, 3, 4, 6, 9] [0, 1, 5, 7, 8, 10]) (.test 2 4 (.good [2, 3, 4, 6, 9] [0, 1, 5, 7, 8, 10]) (.test 2 5 (.good [2, 5, 10] [0, 1, 4, 6, 7]) (.test 2 6 (.good [2, 6] [0, 1, 4, 5, 7, 8, 10]) (.test 2 7 (.test 1 0 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 4 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 9 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 10 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.bad 5))))))))) (.test 1 2 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10]) (.test 1 4 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 5 (.good [1, 2, 5] [0, 3, 4, 7, 8, 9, 10]) (.test 1 6 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 8 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.good [0, 1, 2, 8] [3, 4, 5, 7, 9, 10]) (.test 5 4 (.good [0, 1, 2, 8] [3, 4, 5, 7, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.test 6 0 (.good [1, 2, 3, 9] [0, 5, 6, 7, 10]) (.test 6 3 (.good [0, 1, 2, 8] [3, 4, 6, 7, 9, 10]) (.test 6 4 (.good [0, 1, 2, 8] [3, 4, 6, 7, 9, 10]) (.test 6 5 (.good [1, 2, 3, 9] [0, 5, 6, 7, 10]) (.test 6 7 (.good [1, 2, 3, 9] [0, 5, 6, 7, 10]) (.test 6 8 (.test 8 0 (.good [1, 2, 3, 9] [0, 5, 6, 7, 8, 10]) (.test 8 2 (.good [2, 8] [0, 1, 5, 6, 7, 10]) (.test 8 4 (.good [1, 2, 3, 5, 6, 9] [0, 4, 7, 8, 10]) (.test 8 5 (.good [1, 2, 3, 9] [0, 5, 6, 7, 8, 10]) (.test 8 6 (.good [1, 2, 3, 9] [0, 5, 6, 7, 8, 10]) (.test 8 7 (.good [1, 2, 3, 9] [0, 5, 6, 7, 8, 10]) (.test 8 9 (.test 3 0 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) (.test 3 1 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) (.test 3 2 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) (.test 3 4 (.good [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10]) (.test 3 5 (.good [2, 3, 5, 8, 10] [0, 1, 4, 6, 7]) (.test 3 6 (.good [1, 2, 3, 4, 6] [0, 5, 7, 8, 9, 10]) (.test 3 8 (.good [2, 3, 8] [0, 1, 5, 6, 7, 10]) (.test 3 10 (.good [2, 3, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 3))))))))) (.test 8 10 (.good [1, 2, 3, 9] [0, 5, 6, 7, 8, 10]) (.bad 8))))))))) (.test 6 9 (.good [0, 1, 2, 8] [3, 4, 6, 7, 9, 10]) (.test 6 10 (.good [0, 1, 2, 8] [3, 4, 6, 7, 9, 10]) (.bad 6))))))))) (.test 5 9 (.good [1, 2, 8] [4, 5, 7, 9, 10]) (.test 5 10 (.good [1, 2, 8] [4, 5, 7, 9, 10]) (.bad 5))))))))) (.test 1 9 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10]) (.test 1 10 (.good [1, 2, 5, 10] [0, 3, 4, 7, 8, 9]) (.bad 1))))))))) (.test 2 9 (.good [2, 3, 4, 6, 9] [0, 1, 5, 7, 8, 10]) (.test 2 10 (.good [2, 5, 10] [0, 1, 4, 6, 7]) (.bad 2))))))))) (.test 0 9 (.test 3 0 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 1 (.good [1, 2, 3, 8] [0, 4, 5, 7, 9, 10]) (.test 3 2 (.good [1, 2, 3, 8] [0, 4, 5, 7, 9, 10]) (.test 3 4 (.good [1, 2, 3, 4, 6] [0, 5, 7, 9, 10]) (.test 3 5 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 6 (.good [1, 2, 3, 4, 6] [0, 5, 7, 9, 10]) (.test 3 8 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 10 (.good [2, 3, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 3))))))))) (.test 0 10 (.good [1, 2, 3, 9] [0, 4, 5, 7, 10]) (.bad 0))))))))) (.test 4 7 (.good [1, 2, 3, 9] [4, 7, 10]) (.test 4 8 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 9 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 10 (.good [1, 2, 3, 9] [4, 7, 10]) (.bad 4)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece2_ok : valid piece2 [(9,1)] [(9,0)]=true := by
  decide +kernel

private def piece3 : Cert :=
  (.test 9 2 (.good [2, 3, 8, 9] [0, 1, 4, 5, 6, 7, 10]) (.test 9 3 (.good [2, 3, 8, 9] [0, 1, 4, 5, 6, 7, 10]) (.test 9 5 (.good [2, 3, 5, 8, 9] [0, 1, 4, 6, 7, 10]) (.test 9 6 (.test 4 1 (.good [2, 3, 6, 8, 9] [1, 4, 7, 10]) (.test 4 2 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 3 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 6 (.test 0 1 (.good [2, 3, 6, 8, 9] [0, 1, 4, 5, 7, 10]) (.test 0 3 (.test 1 0 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 4 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 9 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 10 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.bad 5))))))))) (.test 1 2 (.good [1, 2] [0, 3, 5, 7, 8, 9, 10]) (.test 1 4 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 5 (.good [1, 2, 5] [0, 3, 4, 7, 8, 9, 10]) (.test 1 6 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 8 (.good [1, 2, 8] [0, 3, 5, 7, 9, 10]) (.test 1 9 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10]) (.test 1 10 (.good [1, 2, 5, 10] [0, 3, 4, 7, 8, 9]) (.bad 1))))))))) (.test 0 4 (.good [2, 3, 6, 8, 9] [0, 1, 4, 5, 7, 10]) (.test 0 5 (.good [2, 3, 6, 8, 9] [0, 1, 4, 5, 7, 10]) (.test 0 7 (.good [2, 3, 6, 8, 9] [0, 1, 4, 5, 7, 10]) (.test 0 8 (.test 2 0 (.good [0, 2] [1, 4, 6, 7, 8, 9, 10]) (.test 2 3 (.good [2, 3, 6, 9] [0, 1, 4, 5, 7, 8, 10]) (.test 2 4 (.good [2, 4, 6] [0, 1, 3, 5, 7, 8, 9, 10]) (.test 2 5 (.good [2, 5, 10] [0, 1, 4, 6, 7]) (.test 2 6 (.good [2, 4, 6] [0, 1, 3, 5, 7, 8, 9, 10]) (.test 2 7 (.test 1 0 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 4 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 9 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.test 5 10 (.good [0, 1, 2] [3, 4, 5, 7, 8, 9, 10]) (.bad 5))))))))) (.test 1 2 (.good [1, 2, 5, 10] [0, 3, 4, 7, 8, 9]) (.test 1 4 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 5 (.good [1, 2, 5] [0, 3, 4, 7, 8, 9, 10]) (.test 1 6 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10]) (.test 1 8 (.test 5 1 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 3 (.good [0, 1, 2, 8] [3, 4, 5, 7, 9, 10]) (.test 5 4 (.good [0, 1, 2, 8] [3, 4, 5, 7, 9, 10]) (.test 5 6 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 7 (.good [0, 2, 3, 4, 8, 9] [1, 5, 6, 7, 10]) (.test 5 8 (.test 6 0 (.good [1, 2, 8] [0, 4, 5, 6, 7, 9, 10]) (.test 6 3 (.good [0, 1, 2, 8] [3, 4, 6, 7, 9, 10]) (.test 6 4 (.good [0, 1, 2, 8] [3, 4, 6, 7, 9, 10]) (.test 6 5 (.good [1, 2, 8] [0, 4, 5, 6, 7, 9, 10]) (.test 6 7 (.good [1, 2, 8] [0, 4, 5, 6, 7, 9, 10]) (.test 6 8 (.test 8 0 (.good [1, 2, 3, 5, 6, 9] [0, 4, 7, 8, 10]) (.test 8 2 (.good [2, 5, 8, 10] [0, 1, 4, 6, 7]) (.test 8 4 (.good [1, 2, 3, 5, 6, 9] [0, 4, 7, 8, 10]) (.test 8 5 (.good [2, 5, 8, 10] [0, 1, 4, 6, 7]) (.test 8 6 (.good [0, 1, 2, 3, 4, 9] [5, 6, 7, 8, 10]) (.test 8 7 (.good [0, 1, 2, 3, 4, 9] [5, 6, 7, 8, 10]) (.test 8 9 (.test 3 0 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) (.test 3 1 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) (.test 3 2 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10]) (.test 3 4 (.good [1, 2, 3, 4, 6] [0, 5, 7, 8, 9, 10]) (.test 3 5 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10]) (.test 3 6 (.good [1, 2, 3, 4, 6] [0, 5, 7, 8, 9, 10]) (.test 3 8 (.good [0, 2, 3, 5, 8] [1, 4, 6, 7, 9, 10]) (.test 3 10 (.good [2, 3, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 3))))))))) (.test 8 10 (.good [0, 1, 2, 3, 4, 9] [5, 6, 7, 8, 10]) (.bad 8))))))))) (.test 6 9 (.good [1, 2, 8] [0, 4, 5, 6, 7, 9, 10]) (.test 6 10 (.good [1, 2, 8] [0, 4, 5, 6, 7, 9, 10]) (.bad 6))))))))) (.test 5 9 (.good [0, 1, 2, 8] [3, 4, 5, 7, 9, 10]) (.test 5 10 (.good [0, 1, 2, 8] [3, 4, 5, 7, 9, 10]) (.bad 5))))))))) (.test 1 9 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10]) (.test 1 10 (.good [1, 2, 5, 10] [0, 3, 4, 7, 8, 9]) (.bad 1))))))))) (.test 2 9 (.good [2, 3, 6, 9] [0, 1, 4, 5, 7, 8, 10]) (.test 2 10 (.good [2, 5, 10] [0, 1, 4, 6, 7]) (.bad 2))))))))) (.test 0 9 (.test 3 0 (.good [0, 2, 3, 8] [1, 4, 6, 7, 9, 10]) (.test 3 1 (.good [1, 2, 3] [0, 4, 5, 7, 9, 10]) (.test 3 2 (.good [1, 2, 3] [0, 4, 5, 7, 9, 10]) (.test 3 4 (.good [1, 2, 3, 4, 6] [0, 5, 7, 9, 10]) (.test 3 5 (.good [1, 2, 3, 5] [0, 4, 7, 9, 10]) (.test 3 6 (.good [1, 2, 3, 4, 6] [0, 5, 7, 9, 10]) (.test 3 8 (.good [0, 2, 3, 8] [1, 4, 6, 7, 9, 10]) (.test 3 10 (.good [2, 3, 5, 8, 10] [0, 1, 4, 6, 7]) (.bad 3))))))))) (.test 0 10 (.good [2, 3, 6, 8, 9] [0, 1, 4, 5, 7, 10]) (.bad 0))))))))) (.test 4 7 (.good [1, 2, 3, 6, 9] [4, 7, 10]) (.test 4 8 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 9 (.good [2, 3, 4, 8, 9] [0, 1, 5, 6, 7, 10]) (.test 4 10 (.good [1, 2, 3, 6, 9] [4, 7, 10]) (.bad 4))))))))) (.test 9 8 (.good [2, 3, 5, 8, 9] [0, 1, 4, 6, 7, 10]) (.test 9 10 (.good [2, 3, 5, 8, 9, 10] [0, 1, 4, 6, 7]) (.bad 9)))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece3_ok : valid piece3 [] [(9,1), (9,0)]=true := by
  decide +kernel

private def piece1 : Cert :=
  .test 9 1 piece2 piece3

private theorem piece1_ok : valid piece1 [] [(9,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece2_ok,piece3_ok⟩

private def cert : Cert :=
  .test 9 0 piece0 piece1

private theorem cert_ok : valid cert [] []=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece0_ok,piece1_ok⟩

theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M :=
  sound M hM cert [] [] (by simp) (by simp) cert_ok

end PEqualNP.Outside.L_lib_28773_aux

theorem PEqualNP.Outside.L_lib_28773 :
    let N : List (List ℕ) := [[2, 6], [3, 7], [1, 8], [7, 9], [0, 5], [0, 2], [1, 2], [4, 10], [1, 3], [4, 7], [4, 5]]
    ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_28773_aux.verified M hM
