import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28780_aux

private def base : List (List ℕ) := [[1, 3], [2, 8], [0, 10], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 2], [0, 11], [0, 1]]
private def n : ℕ := 12
private def s : ℕ := 1
private def t : ℕ := 10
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
  (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece0_ok : valid piece0 [(11,2)] []=true := by
  decide +kernel

private def piece2 : Cert :=
  (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece2_ok : valid piece2 [(11,3)] [(11,2)]=true := by
  decide +kernel

private def piece4 : Cert :=
  (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece4_ok : valid piece4 [(11,4)] [(11,3), (11,2)]=true := by
  decide +kernel

private def piece6 : Cert :=
  (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece6_ok : valid piece6 [(11,5)] [(11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece8 : Cert :=
  (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece8_ok : valid piece8 [(11,6)] [(11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece10 : Cert :=
  (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece10_ok : valid piece10 [(11,7)] [(11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece13 : Cert :=
  (.good [0, 1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece13_ok : valid piece13 [(1,0), (11,8)] [(11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece15 : Cert :=
  (.good [1, 3, 6, 7] [2, 4, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece15_ok : valid piece15 [(1,3), (11,8)] [(1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece17 : Cert :=
  (.good [1, 3, 4, 5] [2, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece17_ok : valid piece17 [(1,4), (11,8)] [(1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece19 : Cert :=
  (.good [1, 3, 4, 5] [2, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece19_ok : valid piece19 [(1,5), (11,8)] [(1,4), (1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece21 : Cert :=
  (.good [1, 5, 6, 7] [0, 2, 3, 4, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece21_ok : valid piece21 [(1,6), (11,8)] [(1,5), (1,4), (1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece22 : Cert :=
  (.test 1 7 (.good [1, 5, 6, 7] [0, 2, 3, 4, 10, 11]) (.test 1 9 (.good [0, 1, 9] [2, 3, 4, 5, 6, 7, 8, 10, 11]) (.test 1 10 (.test 9 1 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 3 (.test 7 0 (.test 0 2 (.good [1, 3, 8, 9] [0, 2, 5, 6, 7, 10, 11]) (.test 0 4 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 5 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 6 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 7 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 4 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 0 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.good [1, 2, 3, 8] [0, 4, 5, 6, 7, 9, 10, 11]) (.test 2 4 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 3, 8] [0, 4, 5, 6, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 0 10 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 11 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.bad 0)))))))))) (.test 7 3 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 4 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 5 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 6 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 8 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 9 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 10 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 11 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 7)))))))))) (.test 9 4 (.test 7 0 (.test 6 0 (.test 3 0 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 3 (.good [0, 1, 2] [3, 4, 8, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 3 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 4 (.good [0, 1, 2] [3, 4, 5, 8, 9, 10, 11]) (.test 5 7 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 10, 11]) (.test 2 7 (.good [1, 2, 7, 9] [0, 3, 4, 5, 6, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 5 8 (.good [0, 1, 2] [3, 4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2] [3, 4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2] [3, 4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2] [3, 4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2] [3, 4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2] [3, 4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 11 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 6 1 (.test 3 0 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 6, 9] [0, 3, 4, 7, 10, 11]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 3 (.good [0, 1, 2] [3, 4, 8, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 3 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 4 (.good [0, 1, 2] [3, 4, 5, 8, 9, 10, 11]) (.test 5 7 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 8 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2] [3, 4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2] [3, 4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 5 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 6 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 7 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 5, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 5, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 5, 6, 8] [0, 3, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 11 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 6 3 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.test 6 4 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.test 6 5 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.test 6 8 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.test 6 9 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.test 6 10 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.test 6 11 (.good [0, 1, 2] [3, 4, 5, 6, 8, 9, 10, 11]) (.bad 6)))))))))) (.test 7 3 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 4 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 5 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 6 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 8 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 9 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 10 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 11 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 7)))))))))) (.test 9 5 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 6 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 7 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 8 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 10 (.good [0, 1, 2] [8, 9, 10, 11]) (.test 9 11 (.good [0, 1, 2] [8, 9, 10, 11]) (.bad 9)))))))))) (.test 1 11 (.good [1, 11] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 1)))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece22_ok : valid piece22 [(11,8)] [(1,6), (1,5), (1,4), (1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece20 : Cert :=
  .test 1 6 piece21 piece22

private theorem piece20_ok : valid piece20 [(11,8)] [(1,5), (1,4), (1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece21_ok,piece22_ok⟩

private def piece18 : Cert :=
  .test 1 5 piece19 piece20

private theorem piece18_ok : valid piece18 [(11,8)] [(1,4), (1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece19_ok,piece20_ok⟩

private def piece16 : Cert :=
  .test 1 4 piece17 piece18

private theorem piece16_ok : valid piece16 [(11,8)] [(1,3), (1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece17_ok,piece18_ok⟩

private def piece14 : Cert :=
  .test 1 3 piece15 piece16

private theorem piece14_ok : valid piece14 [(11,8)] [(1,0), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece15_ok,piece16_ok⟩

private def piece12 : Cert :=
  .test 1 0 piece13 piece14

private theorem piece12_ok : valid piece12 [(11,8)] [(11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece13_ok,piece14_ok⟩

private def piece25 : Cert :=
  (.good [0, 1, 8] [2, 3, 4, 5, 6, 7, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece25_ok : valid piece25 [(8,0), (11,9)] [(11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece27 : Cert :=
  (.good [0, 1, 8] [2, 3, 4, 5, 6, 7, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece27_ok : valid piece27 [(8,1), (11,9)] [(8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece29 : Cert :=
  (.good [1, 3, 8] [2, 4, 5, 6, 7, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece29_ok : valid piece29 [(8,3), (11,9)] [(8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece31 : Cert :=
  (.good [1, 4, 5, 8] [2, 6, 7, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece31_ok : valid piece31 [(8,4), (11,9)] [(8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece33 : Cert :=
  (.good [1, 4, 5, 8] [2, 6, 7, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece33_ok : valid piece33 [(8,5), (11,9)] [(8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece35 : Cert :=
  (.good [0, 1, 6, 7, 8] [2, 3, 4, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece35_ok : valid piece35 [(8,6), (11,9)] [(8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece37 : Cert :=
  (.good [0, 1, 6, 7, 8] [2, 3, 4, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece37_ok : valid piece37 [(8,7), (11,9)] [(8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece40 : Cert :=
  (.good [0, 1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece40_ok : valid piece40 [(1,0), (8,10), (11,9)] [(8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece42 : Cert :=
  (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece42_ok : valid piece42 [(1,3), (8,10), (11,9)] [(1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece44 : Cert :=
  (.good [0, 1, 4, 5] [2, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece44_ok : valid piece44 [(1,4), (8,10), (11,9)] [(1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece46 : Cert :=
  (.good [0, 1, 4, 5] [2, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece46_ok : valid piece46 [(1,5), (8,10), (11,9)] [(1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece48 : Cert :=
  (.good [1, 3, 6, 7] [2, 4, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece48_ok : valid piece48 [(1,6), (8,10), (11,9)] [(1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece50 : Cert :=
  (.good [1, 3, 6, 7] [2, 4, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece50_ok : valid piece50 [(1,7), (8,10), (11,9)] [(1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece52 : Cert :=
  (.test 9 1 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 3 (.test 0 2 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 4 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 5 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 6 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 7 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 8 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 9 (.test 2 1 (.good [1, 2, 11] [0, 8, 9, 10]) (.test 2 3 (.good [1, 2, 3] [0, 8, 9, 10, 11]) (.test 2 4 (.good [1, 2, 4, 6, 7] [0, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 3, 4, 5] [0, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6, 7] [0, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 6, 7] [0, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 3, 8] [0, 9, 10, 11]) (.test 2 9 (.test 7 0 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 7 3 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 7 4 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 7 5 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 7 6 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 7 8 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 9 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 10 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 11 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 7)))))))))) (.test 2 11 (.good [1, 2, 11] [0, 8, 9, 10]) (.bad 2)))))))))) (.test 0 10 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.test 0 11 (.good [1, 3, 9] [0, 2, 4, 5, 6, 7, 8, 10, 11]) (.bad 0)))))))))) (.test 9 4 (.test 7 0 (.test 3 0 (.good [1, 4, 5, 9] [0, 3, 6, 7, 8, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 5 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 6 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 7 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 8 (.good [1, 4, 5, 9] [0, 6, 7, 8, 10, 11]) (.test 0 9 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 9] [0, 3, 4, 7, 8, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 5, 6, 8] [0, 3, 4, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 6, 9] [0, 3, 4, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 3 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 3 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 4 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 7 (.test 6 0 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 10, 11]) (.test 0 4 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 5 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 6 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 7 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 8 (.good [1, 4, 5, 9] [0, 6, 7, 8, 10, 11]) (.test 0 9 (.good [1, 2, 3, 7] [0, 4, 5, 6, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3, 7] [0, 4, 5, 6, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3, 7] [0, 4, 5, 6, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10, 11]) (.test 2 7 (.good [1, 2, 5, 7] [0, 3, 4, 6, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 7, 8] [0, 3, 4, 5, 6, 9, 10, 11]) (.test 2 9 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 6 1 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 6 3 (.good [0, 1, 2, 5] [3, 4, 6, 8, 9, 10, 11]) (.test 6 4 (.good [0, 1, 2, 5] [3, 4, 6, 8, 9, 10, 11]) (.test 6 5 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 8 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 9 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 10 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 11 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.bad 6)))))))))) (.test 5 8 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2, 3] [4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2, 3] [4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.good [1, 4, 5, 9] [0, 3, 6, 7, 8, 10, 11]) (.test 3 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 5 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 6 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 7 (.good [1, 2, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 8 (.good [1, 4, 5, 9] [0, 6, 7, 8, 10, 11]) (.test 0 9 (.good [1, 2, 3, 7] [0, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3, 7] [0, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3, 7] [0, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 9] [0, 3, 6, 7, 8, 10, 11]) (.test 3 11 (.good [1, 4, 5, 9] [0, 3, 6, 7, 8, 10, 11]) (.bad 3)))))))))) (.test 7 3 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 4 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 5 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 6 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 8 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 9 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 10 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 11 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 7)))))))))) (.test 9 5 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 6 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 7 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 8 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 10 (.good [0, 1, 2, 6] [8, 9, 10, 11]) (.test 9 11 (.good [0, 1, 2, 6] [8, 9, 10, 11]) (.bad 9))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece52_ok : valid piece52 [(1,9), (8,10), (11,9)] [(1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece55 : Cert :=
  (.good [1, 8, 9, 11] [0, 2, 3, 4, 5, 6, 7, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece55_ok : valid piece55 [(9,1), (1,10), (8,10), (11,9)] [(1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece57 : Cert :=
  (.test 7 0 (.test 0 2 (.good [1, 3, 8, 9] [0, 2, 5, 6, 7, 10, 11]) (.test 0 4 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 5 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 6 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 7 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 2 4 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 3, 6] [0, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 3, 7] [0, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 0 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.good [1, 2, 3, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 4 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 3, 4, 5] [0, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6, 8] [0, 7, 9, 10, 11]) (.test 2 7 (.good [1, 2, 3, 7] [0, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 4, 6, 8] [0, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 0 10 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.test 0 11 (.good [1, 3, 8, 9] [0, 4, 5, 6, 7, 10, 11]) (.bad 0)))))))))) (.test 7 3 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 4 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 5 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 6 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 8 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 9 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 10 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 11 (.good [0, 1, 2] [3, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 7))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece57_ok : valid piece57 [(9,3), (1,10), (8,10), (11,9)] [(9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece61 : Cert :=
  (.test 10 1 (.test 3 0 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 9] [0, 3, 4, 7, 8, 10, 11]) (.test 2 7 (.good [1, 2, 7] [0, 3, 4, 5, 6, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 5, 6, 8] [0, 3, 4, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 6, 9] [0, 3, 4, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 3 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 3 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 4 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 7 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 10, 11]) (.test 0 4 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10, 11]) (.test 2 7 (.good [1, 2, 7, 9] [0, 3, 4, 5, 6, 8, 10, 11]) (.test 2 8 (.good [1, 2, 4, 6, 8] [0, 3, 5, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 6, 9] [0, 3, 4, 5, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 5 8 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 9] [0, 3, 7, 8, 10, 11]) (.test 2 7 (.good [1, 2, 7, 9] [0, 3, 4, 5, 6, 8, 10, 11]) (.test 2 8 (.good [1, 2, 7, 8] [0, 3, 4, 5, 6, 9, 10, 11]) (.test 2 9 (.good [1, 2, 6, 9] [0, 3, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 4, 5, 8] [0, 3, 6, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 7, 9] [0, 3, 4, 5, 6, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 11 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 10 2 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 3 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 4 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 5 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 6 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 7 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 8 (.good [0, 1, 2, 3] [8, 10]) (.test 10 9 (.test 3 0 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 5, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 6, 8] [0, 3, 4, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 6, 9] [0, 3, 4, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 3 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 3 (.good [1, 4, 6, 7, 8, 9] [0, 2, 3, 5, 10, 11]) (.test 5 4 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 7 (.test 2 1 (.good [1, 2] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 2 3 (.test 0 2 (.good [1, 4, 6, 7, 8, 9] [0, 2, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6] [0, 3, 5, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 7] [0, 3, 4, 5, 6, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 5 8 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2, 6] [3, 4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5, 7] [0, 3, 6, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 11 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.bad 3)))))))))) (.bad 10))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece61_ok : valid piece61 [(6,0), (7,0), (9,4), (1,10), (8,10), (11,9)] [(9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece62 : Cert :=
  (.test 6 1 (.test 10 1 (.test 3 0 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 4, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6] [0, 3, 4, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 6, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 8, 9] [0, 2, 3, 5, 6, 7, 10, 11]) (.test 4 3 (.good [0, 1, 2, 6] [3, 4, 8, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 2 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 3 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 4 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 7 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 8 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2, 3] [4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2, 3] [4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5, 7] [0, 3, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 5, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 9 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 5, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 5, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 5, 8] [0, 3, 6, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 8, 9] [0, 3, 4, 5, 6, 7, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 11 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 10 2 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 3 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 4 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 5 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 6 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 7 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10]) (.test 10 8 (.good [0, 1, 2, 3] [8, 10]) (.test 10 9 (.test 3 0 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 2 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 5 (.test 4 0 (.test 2 1 (.good [1, 2, 5, 9] [0, 3, 4, 6, 7, 8, 10, 11]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5, 9] [0, 3, 4, 6, 7, 8, 10, 11]) (.test 2 6 (.good [1, 2, 5, 6] [0, 3, 4, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 5, 7] [0, 3, 4, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 5, 8] [0, 3, 4, 6, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 5, 9] [0, 3, 4, 6, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 4 1 (.good [1, 4, 8, 9] [0, 2, 3, 5, 6, 7, 10, 11]) (.test 4 3 (.good [0, 1, 2, 8] [3, 4, 9, 10, 11]) (.test 4 6 (.test 5 0 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 2 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 3 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 4 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 7 (.good [1, 4, 6, 8, 9] [0, 2, 3, 5, 7, 10, 11]) (.test 5 8 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 9 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 10 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.test 5 11 (.good [0, 1, 2, 3] [4, 5, 8, 9, 10, 11]) (.bad 5)))))))))) (.test 4 7 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 8 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 9 (.good [1, 4, 7, 8, 9] [0, 2, 3, 5, 6, 10, 11]) (.test 4 10 (.good [0, 1, 2, 3] [4, 8, 9, 10, 11]) (.test 4 11 (.good [0, 1, 2, 3] [4, 8, 9, 10, 11]) (.bad 4)))))))))) (.test 3 6 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 7 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 8 (.test 2 1 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 4, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 4, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 4, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8] [0, 3, 4, 5, 6, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 4, 9] [0, 3, 5, 6, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 9 (.test 2 1 (.good [1, 2] [0, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 2 3 (.test 0 2 (.good [1, 4, 5, 8, 9] [0, 2, 6, 7, 10, 11]) (.test 0 4 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 5 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 6 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 7 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 8 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 9 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 10 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.test 0 11 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10, 11]) (.bad 0)))))))))) (.test 2 4 (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 2 5 (.good [1, 2, 5] [0, 3, 6, 7, 8, 9, 10, 11]) (.test 2 6 (.good [1, 2, 6] [0, 3, 7, 8, 9, 10, 11]) (.test 2 7 (.good [1, 2, 7] [0, 3, 8, 9, 10, 11]) (.test 2 8 (.good [1, 2, 8] [0, 3, 4, 5, 6, 7, 9, 10, 11]) (.test 2 9 (.good [1, 2, 9] [0, 3, 4, 5, 6, 7, 8, 10, 11]) (.test 2 11 (.good [1, 2, 11] [0, 3, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))) (.test 3 10 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.test 3 11 (.good [1, 4, 5, 8, 9] [0, 2, 3, 6, 7, 10, 11]) (.bad 3)))))))))) (.bad 10)))))))))) (.test 6 3 (.good [0, 1, 2, 8] [3, 4, 5, 6, 9, 10, 11]) (.test 6 4 (.good [0, 1, 2, 8] [3, 4, 5, 6, 9, 10, 11]) (.test 6 5 (.good [0, 1, 2, 8] [3, 4, 5, 6, 9, 10, 11]) (.test 6 8 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 9 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 10 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.test 6 11 (.good [0, 1, 2, 3] [4, 5, 6, 8, 9, 10, 11]) (.bad 6)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece62_ok : valid piece62 [(7,0), (9,4), (1,10), (8,10), (11,9)] [(6,0), (9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece60 : Cert :=
  .test 6 0 piece61 piece62

private theorem piece60_ok : valid piece60 [(7,0), (9,4), (1,10), (8,10), (11,9)] [(9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece61_ok,piece62_ok⟩

private def piece63 : Cert :=
  (.test 7 3 (.good [0, 1, 2, 8] [3, 4, 5, 6, 7, 9, 10, 11]) (.test 7 4 (.good [0, 1, 2, 8] [3, 4, 5, 6, 7, 9, 10, 11]) (.test 7 5 (.good [0, 1, 2, 8] [3, 4, 5, 6, 7, 9, 10, 11]) (.test 7 6 (.good [0, 1, 2, 8] [3, 4, 5, 6, 7, 9, 10, 11]) (.test 7 8 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 9 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 10 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11]) (.test 7 11 (.good [0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11]) (.bad 7)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece63_ok : valid piece63 [(9,4), (1,10), (8,10), (11,9)] [(7,0), (9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece59 : Cert :=
  .test 7 0 piece60 piece63

private theorem piece59_ok : valid piece59 [(9,4), (1,10), (8,10), (11,9)] [(9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece60_ok,piece63_ok⟩

private def piece64 : Cert :=
  (.test 9 5 (.good [1, 5, 8, 9] [0, 2, 3, 4, 7, 10, 11]) (.test 9 6 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 7 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 8 (.good [1, 5, 6, 7, 8, 9] [0, 2, 3, 4, 10, 11]) (.test 9 10 (.good [0, 1, 2] [8, 9, 10, 11]) (.test 9 11 (.good [0, 1, 2] [8, 9, 10, 11]) (.bad 9)))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece64_ok : valid piece64 [(1,10), (8,10), (11,9)] [(9,4), (9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece58 : Cert :=
  .test 9 4 piece59 piece64

private theorem piece58_ok : valid piece58 [(1,10), (8,10), (11,9)] [(9,3), (9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece59_ok,piece64_ok⟩

private def piece56 : Cert :=
  .test 9 3 piece57 piece58

private theorem piece56_ok : valid piece56 [(1,10), (8,10), (11,9)] [(9,1), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece57_ok,piece58_ok⟩

private def piece54 : Cert :=
  .test 9 1 piece55 piece56

private theorem piece54_ok : valid piece54 [(1,10), (8,10), (11,9)] [(1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece55_ok,piece56_ok⟩

private def piece65 : Cert :=
  (.test 1 11 (.good [1, 11] [0, 2, 3, 4, 5, 6, 7, 10]) (.bad 1))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece65_ok : valid piece65 [(8,10), (11,9)] [(1,10), (1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece53 : Cert :=
  .test 1 10 piece54 piece65

private theorem piece53_ok : valid piece53 [(8,10), (11,9)] [(1,9), (1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece54_ok,piece65_ok⟩

private def piece51 : Cert :=
  .test 1 9 piece52 piece53

private theorem piece51_ok : valid piece51 [(8,10), (11,9)] [(1,7), (1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece52_ok,piece53_ok⟩

private def piece49 : Cert :=
  .test 1 7 piece50 piece51

private theorem piece49_ok : valid piece49 [(8,10), (11,9)] [(1,6), (1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece50_ok,piece51_ok⟩

private def piece47 : Cert :=
  .test 1 6 piece48 piece49

private theorem piece47_ok : valid piece47 [(8,10), (11,9)] [(1,5), (1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece48_ok,piece49_ok⟩

private def piece45 : Cert :=
  .test 1 5 piece46 piece47

private theorem piece45_ok : valid piece45 [(8,10), (11,9)] [(1,4), (1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece46_ok,piece47_ok⟩

private def piece43 : Cert :=
  .test 1 4 piece44 piece45

private theorem piece43_ok : valid piece43 [(8,10), (11,9)] [(1,3), (1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece44_ok,piece45_ok⟩

private def piece41 : Cert :=
  .test 1 3 piece42 piece43

private theorem piece41_ok : valid piece41 [(8,10), (11,9)] [(1,0), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece42_ok,piece43_ok⟩

private def piece39 : Cert :=
  .test 1 0 piece40 piece41

private theorem piece39_ok : valid piece39 [(8,10), (11,9)] [(8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece40_ok,piece41_ok⟩

private def piece66 : Cert :=
  (.test 8 11 (.good [1, 8, 11] [0, 2, 3, 4, 5, 6, 7, 9, 10]) (.bad 8))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece66_ok : valid piece66 [(11,9)] [(8,10), (8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece38 : Cert :=
  .test 8 10 piece39 piece66

private theorem piece38_ok : valid piece38 [(11,9)] [(8,7), (8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece39_ok,piece66_ok⟩

private def piece36 : Cert :=
  .test 8 7 piece37 piece38

private theorem piece36_ok : valid piece36 [(11,9)] [(8,6), (8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece37_ok,piece38_ok⟩

private def piece34 : Cert :=
  .test 8 6 piece35 piece36

private theorem piece34_ok : valid piece34 [(11,9)] [(8,5), (8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece35_ok,piece36_ok⟩

private def piece32 : Cert :=
  .test 8 5 piece33 piece34

private theorem piece32_ok : valid piece32 [(11,9)] [(8,4), (8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece33_ok,piece34_ok⟩

private def piece30 : Cert :=
  .test 8 4 piece31 piece32

private theorem piece30_ok : valid piece30 [(11,9)] [(8,3), (8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece31_ok,piece32_ok⟩

private def piece28 : Cert :=
  .test 8 3 piece29 piece30

private theorem piece28_ok : valid piece28 [(11,9)] [(8,1), (8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece29_ok,piece30_ok⟩

private def piece26 : Cert :=
  .test 8 1 piece27 piece28

private theorem piece26_ok : valid piece26 [(11,9)] [(8,0), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece27_ok,piece28_ok⟩

private def piece24 : Cert :=
  .test 8 0 piece25 piece26

private theorem piece24_ok : valid piece24 [(11,9)] [(11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece25_ok,piece26_ok⟩

private def piece67 : Cert :=
  (.test 11 10 (.good [0, 1, 8, 9] [2, 3, 4, 5, 6, 7, 10, 11]) (.bad 11))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece67_ok : valid piece67 [] [(11,9), (11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  decide +kernel

private def piece23 : Cert :=
  .test 11 9 piece24 piece67

private theorem piece23_ok : valid piece23 [] [(11,8), (11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece24_ok,piece67_ok⟩

private def piece11 : Cert :=
  .test 11 8 piece12 piece23

private theorem piece11_ok : valid piece11 [] [(11,7), (11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece12_ok,piece23_ok⟩

private def piece9 : Cert :=
  .test 11 7 piece10 piece11

private theorem piece9_ok : valid piece9 [] [(11,6), (11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece10_ok,piece11_ok⟩

private def piece7 : Cert :=
  .test 11 6 piece8 piece9

private theorem piece7_ok : valid piece7 [] [(11,5), (11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece8_ok,piece9_ok⟩

private def piece5 : Cert :=
  .test 11 5 piece6 piece7

private theorem piece5_ok : valid piece5 [] [(11,4), (11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece6_ok,piece7_ok⟩

private def piece3 : Cert :=
  .test 11 4 piece4 piece5

private theorem piece3_ok : valid piece3 [] [(11,3), (11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece4_ok,piece5_ok⟩

private def piece1 : Cert :=
  .test 11 3 piece2 piece3

private theorem piece1_ok : valid piece1 [] [(11,2)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece2_ok,piece3_ok⟩

private def cert : Cert :=
  .test 11 2 piece0 piece1

private theorem cert_ok : valid cert [] []=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece0_ok,piece1_ok⟩

theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M :=
  sound M hM cert [] [] (by simp) (by simp) cert_ok

end PEqualNP.Outside.L_lib_28780_aux

theorem PEqualNP.Outside.L_lib_28780 :
    let N : List (List ℕ) := [[1, 3], [2, 8], [0, 10], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 2], [0, 11], [0, 1]]
    ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_28780_aux.verified M hM
