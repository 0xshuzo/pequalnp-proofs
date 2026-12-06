import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28784_aux

private def base : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 9], [0, 11], [1, 6], [1, 2], [2, 8], [2, 3], [4, 10], [0, 4], [0, 1]]
private def n : ℕ := 12
private def s : ℕ := 4
private def t : ℕ := 5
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
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece0_ok : valid piece0 [(6,0)] []=true := by
  decide +kernel

private def piece2 : Cert :=
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece2_ok : valid piece2 [(6,3)] [(6,0)]=true := by
  decide +kernel

private def piece5 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 5, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece5_ok : valid piece5 [(5,0), (6,4)] [(6,3), (6,0)]=true := by
  decide +kernel

private def piece8 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece8_ok : valid piece8 [(2,0), (5,2), (6,4)] [(5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece10 : Cert :=
  (.test 0 2 (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 4 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 5 (.test 4 1 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 4 2 (.good [2, 4] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 4 3 (.good [3, 4, 7, 8] [0, 1, 2, 5, 6, 9, 10]) (.test 4 5 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 9] [1, 3, 5, 6, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 9] [1, 3, 5, 6, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 9] [1, 3, 5, 6, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 9] [1, 3, 5, 6, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 4 6 (.good [4, 6] [2, 3, 5, 8, 9, 10, 11]) (.test 4 7 (.good [3, 4, 7, 8] [0, 1, 2, 5, 6, 9, 10]) (.test 4 8 (.good [3, 4, 7, 8] [0, 1, 2, 5, 6, 9, 10]) (.test 4 9 (.good [3, 4, 6, 9] [1, 2, 5, 7, 8, 10, 11]) (.test 4 10 (.good [4, 10] [0, 1, 2, 5, 6, 7, 8]) (.bad 4)))))))))) (.test 11 6 (.good [4, 6, 11] [0, 2, 3, 5, 9, 10]) (.test 11 7 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 8 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8, 10]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 10 3 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 3 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 4 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 6 (.good [0, 4, 6] [1, 2, 5, 8, 11]) (.test 0 7 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 8 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 9 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.bad 0))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece10_ok : valid piece10 [(2,1), (5,2), (6,4)] [(2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece12 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece12_ok : valid piece12 [(2,5), (5,2), (6,4)] [(2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece14 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece14_ok : valid piece14 [(2,6), (5,2), (6,4)] [(2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece16 : Cert :=
  (.test 1 0 (.good [0, 1, 4, 9] [2, 5, 6, 7]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 5 (.test 0 2 (.good [0, 2, 4, 8, 11] [1, 5, 6]) (.test 0 3 (.good [0, 3, 4, 6, 9] [1, 2, 5, 7, 8, 11]) (.test 0 4 (.good [0, 3, 4, 6, 9] [1, 2, 5, 7, 8, 11]) (.test 0 6 (.good [0, 3, 4, 6, 9] [1, 2, 5, 7, 8, 11]) (.test 0 7 (.good [0, 2, 4, 7] [1, 5, 6, 11]) (.test 0 8 (.good [0, 2, 4, 8, 11] [1, 5, 6]) (.test 0 9 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.good [0, 2, 4, 8, 11] [1, 5, 6]) (.bad 0)))))))))) (.test 1 6 (.good [1, 4, 6, 11] [0, 2, 3, 5, 9, 10]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 10 (.good [0, 1, 4, 10] [2, 5, 6, 7]) (.test 1 11 (.good [1, 4, 6, 11] [0, 2, 3, 5, 9, 10]) (.bad 1))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece16_ok : valid piece16 [(2,7), (5,2), (6,4)] [(2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece18 : Cert :=
  (.test 7 0 (.good [0, 1, 4, 6, 7] [2, 5, 8]) (.test 7 1 (.good [0, 1, 4, 6, 7] [2, 5, 8]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 5 (.test 0 2 (.good [0, 2, 4, 6] [1, 5, 7, 11]) (.test 0 3 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 4 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 6 (.good [0, 2, 4, 6] [1, 5, 7, 11]) (.test 0 7 (.test 1 0 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 3 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 4 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 5 (.good [0, 2, 3, 4, 7] [1, 5, 6, 11]) (.test 1 6 (.good [0, 2, 3, 4, 7] [1, 5, 6, 11]) (.test 1 8 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.test 4 1 (.test 10 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 7 (.good [1, 4, 7, 8] [0, 2, 3, 5, 6, 9, 10, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 5 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 6 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 7 (.test 8 0 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 7 (.good [1, 4, 7, 8] [0, 2, 3, 5, 6, 9, 10, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 5 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 6 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.bad 8)))))))))) (.test 10 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 4 2 (.good [2, 3, 4, 8] [1, 5, 6, 7, 11]) (.test 4 3 (.good [2, 3, 4, 8] [1, 5, 6, 7, 11]) (.test 4 5 (.test 10 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 7 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7, 9] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 5 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 6 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7, 9] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 7 (.test 8 0 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 7 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.bad 8)))))))))) (.test 10 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 4 6 (.good [2, 4, 6, 7] [0, 1, 3, 5, 8, 9, 10, 11]) (.test 4 7 (.good [2, 4, 6, 7] [0, 1, 3, 5, 8, 9, 10, 11]) (.test 4 8 (.good [2, 3, 4, 8] [1, 5, 6, 7, 11]) (.test 4 9 (.good [3, 4, 6, 9] [1, 2, 5, 7, 8, 11]) (.test 4 10 (.good [3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.bad 4)))))))))) (.test 11 6 (.good [4, 6, 11] [0, 2, 3, 5, 9, 10]) (.test 11 7 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 11 8 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 1 9 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 10 (.good [0, 1, 4, 10] [2, 5, 6, 7, 8]) (.test 1 11 (.good [0, 2, 3, 4, 7] [1, 5, 6, 11]) (.bad 1)))))))))) (.test 0 8 (.good [0, 2, 3, 4, 8] [1, 5, 6, 7, 11]) (.test 0 9 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 4, 10] [2, 5, 6, 8]) (.test 0 11 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 7 6 (.good [1, 4, 6, 7, 11] [0, 2, 3, 5, 9, 10]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 5, 6, 8]) (.test 7 11 (.good [1, 4, 6, 7, 11] [0, 2, 3, 5, 9, 10]) (.bad 7))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece18_ok : valid piece18 [(2,8), (5,2), (6,4)] [(2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece20 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece20_ok : valid piece20 [(2,9), (5,2), (6,4)] [(2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece22 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece22_ok : valid piece22 [(2,10), (5,2), (6,4)] [(2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece25 : Cert :=
  (.good [1, 3, 4, 7, 8] [0, 2, 5, 6, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece25_ok : valid piece25 [(4,1), (2,11), (5,2), (6,4)] [(2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece27 : Cert :=
  (.good [2, 4] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece27_ok : valid piece27 [(4,2), (2,11), (5,2), (6,4)] [(4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece29 : Cert :=
  (.good [3, 4, 10] [1, 2, 5, 6, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece29_ok : valid piece29 [(4,3), (2,11), (5,2), (6,4)] [(4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece32 : Cert :=
  (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece32_ok : valid piece32 [(0,2), (4,5), (2,11), (5,2), (6,4)] [(4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece34 : Cert :=
  (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece34_ok : valid piece34 [(0,3), (4,5), (2,11), (5,2), (6,4)] [(0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece36 : Cert :=
  (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece36_ok : valid piece36 [(0,4), (4,5), (2,11), (5,2), (6,4)] [(0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece38 : Cert :=
  (.good [0, 3, 4, 6, 9] [1, 2, 5, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece38_ok : valid piece38 [(0,6), (4,5), (2,11), (5,2), (6,4)] [(0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece40 : Cert :=
  (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece40_ok : valid piece40 [(0,7), (4,5), (2,11), (5,2), (6,4)] [(0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece42 : Cert :=
  (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece42_ok : valid piece42 [(0,8), (4,5), (2,11), (5,2), (6,4)] [(0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece44 : Cert :=
  (.good [0, 3, 4, 6, 9] [1, 2, 5, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece44_ok : valid piece44 [(0,9), (4,5), (2,11), (5,2), (6,4)] [(0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece46 : Cert :=
  (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece46_ok : valid piece46 [(0,10), (4,5), (2,11), (5,2), (6,4)] [(0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece49 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece49_ok : valid piece49 [(10,1), (0,11), (4,5), (2,11), (5,2), (6,4)] [(0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece51 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece51_ok : valid piece51 [(10,2), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece53 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece53_ok : valid piece53 [(10,3), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece55 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece55_ok : valid piece55 [(10,5), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece57 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece57_ok : valid piece57 [(10,6), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece59 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece59_ok : valid piece59 [(10,7), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece61 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece61_ok : valid piece61 [(10,8), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece63 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece63_ok : valid piece63 [(10,9), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece66 : Cert :=
  (.test 8 0 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 7 11 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 1 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 4 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 8 5 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 4, 9, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 2 (.good [0, 4, 9, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 5 (.good [0, 4, 9, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 6 (.good [0, 4, 9, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 7 (.good [0, 4, 9, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 8 (.good [0, 4, 9, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 7 11 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.bad 3)))))))))) (.test 8 10 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 8 11 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 8))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece66_ok : valid piece66 [(9,0), (10,11), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece67 : Cert :=
  (.test 9 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 3 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 11 (.test 3 0 (.test 8 0 (.test 7 0 (.test 11 2 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 11 3 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 11 4 (.good [4, 10, 11] [0, 2, 3, 5, 6]) (.test 11 5 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 11 6 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.bad 1)))))))))) (.test 11 8 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 11 9 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 11 10 (.good [4, 10, 11] [0, 2, 3, 5, 6]) (.bad 11)))))))))) (.test 7 1 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.test 7 3 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 7 (.test 1 0 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 6 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.bad 1)))))))))) (.test 11 8 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 9 (.good [4, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 11 10 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.bad 11)))))))))) (.test 7 4 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.test 7 5 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 9 (.good [1, 4, 7, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 7 10 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.test 7 11 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.bad 7)))))))))) (.test 8 1 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.test 8 4 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.test 8 5 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 10 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.test 8 11 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.bad 8)))))))))) (.test 3 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 10 (.test 8 0 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 1 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 4 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 5 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 10 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 9, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 9, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 11 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 8)))))))))) (.test 3 11 (.test 8 0 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 6, 11] [0, 2, 3, 5, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 1 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 6, 7, 11] [0, 2, 3, 5, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 1 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.test 8 4 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.test 8 5 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 6, 11] [0, 2, 3, 5, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 6, 7, 11] [0, 2, 3, 5, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 10 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 6, 11] [0, 2, 3, 5, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 1 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 6, 7, 11] [0, 2, 3, 5, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 11 (.good [1, 4, 6, 7, 8, 11] [0, 2, 3, 5, 9, 10]) (.bad 8)))))))))) (.bad 3)))))))))) (.bad 9)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece67_ok : valid piece67 [(10,11), (0,11), (4,5), (2,11), (5,2), (6,4)] [(9,0), (10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece65 : Cert :=
  .test 9 0 piece66 piece67

private theorem piece65_ok : valid piece65 [(10,11), (0,11), (4,5), (2,11), (5,2), (6,4)] [(10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece66_ok,piece67_ok⟩

private def piece68 : Cert :=
  (.bad 10)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece68_ok : valid piece68 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,11), (10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece64 : Cert :=
  .test 10 11 piece65 piece68

private theorem piece64_ok : valid piece64 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece65_ok,piece68_ok⟩

private def piece62 : Cert :=
  .test 10 9 piece63 piece64

private theorem piece62_ok : valid piece62 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece63_ok,piece64_ok⟩

private def piece60 : Cert :=
  .test 10 8 piece61 piece62

private theorem piece60_ok : valid piece60 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece61_ok,piece62_ok⟩

private def piece58 : Cert :=
  .test 10 7 piece59 piece60

private theorem piece58_ok : valid piece58 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece59_ok,piece60_ok⟩

private def piece56 : Cert :=
  .test 10 6 piece57 piece58

private theorem piece56_ok : valid piece56 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece57_ok,piece58_ok⟩

private def piece54 : Cert :=
  .test 10 5 piece55 piece56

private theorem piece54_ok : valid piece54 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece55_ok,piece56_ok⟩

private def piece52 : Cert :=
  .test 10 3 piece53 piece54

private theorem piece52_ok : valid piece52 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece53_ok,piece54_ok⟩

private def piece50 : Cert :=
  .test 10 2 piece51 piece52

private theorem piece50_ok : valid piece50 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece51_ok,piece52_ok⟩

private def piece48 : Cert :=
  .test 10 1 piece49 piece50

private theorem piece48_ok : valid piece48 [(0,11), (4,5), (2,11), (5,2), (6,4)] [(0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece49_ok,piece50_ok⟩

private def piece69 : Cert :=
  (.bad 0)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece69_ok : valid piece69 [(4,5), (2,11), (5,2), (6,4)] [(0,11), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece47 : Cert :=
  .test 0 11 piece48 piece69

private theorem piece47_ok : valid piece47 [(4,5), (2,11), (5,2), (6,4)] [(0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece48_ok,piece69_ok⟩

private def piece45 : Cert :=
  .test 0 10 piece46 piece47

private theorem piece45_ok : valid piece45 [(4,5), (2,11), (5,2), (6,4)] [(0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece46_ok,piece47_ok⟩

private def piece43 : Cert :=
  .test 0 9 piece44 piece45

private theorem piece43_ok : valid piece43 [(4,5), (2,11), (5,2), (6,4)] [(0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece44_ok,piece45_ok⟩

private def piece41 : Cert :=
  .test 0 8 piece42 piece43

private theorem piece41_ok : valid piece41 [(4,5), (2,11), (5,2), (6,4)] [(0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece42_ok,piece43_ok⟩

private def piece39 : Cert :=
  .test 0 7 piece40 piece41

private theorem piece39_ok : valid piece39 [(4,5), (2,11), (5,2), (6,4)] [(0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece40_ok,piece41_ok⟩

private def piece37 : Cert :=
  .test 0 6 piece38 piece39

private theorem piece37_ok : valid piece37 [(4,5), (2,11), (5,2), (6,4)] [(0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece38_ok,piece39_ok⟩

private def piece35 : Cert :=
  .test 0 4 piece36 piece37

private theorem piece35_ok : valid piece35 [(4,5), (2,11), (5,2), (6,4)] [(0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece36_ok,piece37_ok⟩

private def piece33 : Cert :=
  .test 0 3 piece34 piece35

private theorem piece33_ok : valid piece33 [(4,5), (2,11), (5,2), (6,4)] [(0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece34_ok,piece35_ok⟩

private def piece31 : Cert :=
  .test 0 2 piece32 piece33

private theorem piece31_ok : valid piece31 [(4,5), (2,11), (5,2), (6,4)] [(4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece32_ok,piece33_ok⟩

private def piece70 : Cert :=
  (.test 4 6 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10, 11]) (.test 4 7 (.good [1, 3, 4, 7, 8] [0, 2, 5, 6, 9, 10, 11]) (.test 4 8 (.good [1, 3, 4, 7, 8] [0, 2, 5, 6, 9, 10, 11]) (.test 4 9 (.good [3, 4, 6, 9] [1, 2, 5, 7, 8, 11]) (.test 4 10 (.good [3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.bad 4))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece70_ok : valid piece70 [(2,11), (5,2), (6,4)] [(4,5), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece30 : Cert :=
  .test 4 5 piece31 piece70

private theorem piece30_ok : valid piece30 [(2,11), (5,2), (6,4)] [(4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece31_ok,piece70_ok⟩

private def piece28 : Cert :=
  .test 4 3 piece29 piece30

private theorem piece28_ok : valid piece28 [(2,11), (5,2), (6,4)] [(4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece29_ok,piece30_ok⟩

private def piece26 : Cert :=
  .test 4 2 piece27 piece28

private theorem piece26_ok : valid piece26 [(2,11), (5,2), (6,4)] [(4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece27_ok,piece28_ok⟩

private def piece24 : Cert :=
  .test 4 1 piece25 piece26

private theorem piece24_ok : valid piece24 [(2,11), (5,2), (6,4)] [(2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece25_ok,piece26_ok⟩

private def piece71 : Cert :=
  (.bad 2)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece71_ok : valid piece71 [(5,2), (6,4)] [(2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece23 : Cert :=
  .test 2 11 piece24 piece71

private theorem piece23_ok : valid piece23 [(5,2), (6,4)] [(2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece24_ok,piece71_ok⟩

private def piece21 : Cert :=
  .test 2 10 piece22 piece23

private theorem piece21_ok : valid piece21 [(5,2), (6,4)] [(2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece22_ok,piece23_ok⟩

private def piece19 : Cert :=
  .test 2 9 piece20 piece21

private theorem piece19_ok : valid piece19 [(5,2), (6,4)] [(2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece20_ok,piece21_ok⟩

private def piece17 : Cert :=
  .test 2 8 piece18 piece19

private theorem piece17_ok : valid piece17 [(5,2), (6,4)] [(2,7), (2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece18_ok,piece19_ok⟩

private def piece15 : Cert :=
  .test 2 7 piece16 piece17

private theorem piece15_ok : valid piece15 [(5,2), (6,4)] [(2,6), (2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece16_ok,piece17_ok⟩

private def piece13 : Cert :=
  .test 2 6 piece14 piece15

private theorem piece13_ok : valid piece13 [(5,2), (6,4)] [(2,5), (2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece14_ok,piece15_ok⟩

private def piece11 : Cert :=
  .test 2 5 piece12 piece13

private theorem piece11_ok : valid piece11 [(5,2), (6,4)] [(2,1), (2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece12_ok,piece13_ok⟩

private def piece9 : Cert :=
  .test 2 1 piece10 piece11

private theorem piece9_ok : valid piece9 [(5,2), (6,4)] [(2,0), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece10_ok,piece11_ok⟩

private def piece7 : Cert :=
  .test 2 0 piece8 piece9

private theorem piece7_ok : valid piece7 [(5,2), (6,4)] [(5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece8_ok,piece9_ok⟩

private def piece73 : Cert :=
  (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece73_ok : valid piece73 [(5,3), (6,4)] [(5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece76 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece76_ok : valid piece76 [(2,0), (5,4), (6,4)] [(5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece78 : Cert :=
  (.test 0 2 (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 6, 11] [1, 2, 5, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 6, 11] [1, 2, 5, 7, 8, 9, 10]) (.test 11 5 (.test 4 1 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 4 2 (.good [2, 4] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 4 3 (.good [3, 4, 7, 8] [1, 2, 5, 6, 9, 10, 11]) (.test 4 5 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 4 6 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10, 11]) (.test 4 7 (.good [3, 4, 7, 8] [0, 1, 2, 5, 6, 9, 10]) (.test 4 8 (.good [3, 4, 7, 8] [0, 1, 2, 5, 6, 9, 10]) (.test 4 9 (.good [4, 9] [1, 2, 5, 6, 7, 8, 10]) (.test 4 10 (.good [4, 10] [0, 1, 2, 5, 6, 7, 8]) (.bad 4)))))))))) (.test 11 6 (.good [3, 4, 6, 11] [1, 2, 5, 7, 8, 9, 10]) (.test 11 7 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 8 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8, 10]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 10 3 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 3 (.good [0, 3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 4 (.good [0, 3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 6 (.good [0, 3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 7 (.good [0, 3, 4, 7, 8] [1, 2, 5, 6, 11]) (.test 0 8 (.good [0, 3, 4, 7, 8] [1, 2, 5, 6, 11]) (.test 0 9 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece78_ok : valid piece78 [(2,1), (5,4), (6,4)] [(2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece80 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece80_ok : valid piece80 [(2,5), (5,4), (6,4)] [(2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece82 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece82_ok : valid piece82 [(2,6), (5,4), (6,4)] [(2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece84 : Cert :=
  (.test 0 2 (.test 1 0 (.good [0, 1, 4, 10] [2, 5, 6, 7]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 5 (.good [0, 2, 4, 8] [1, 5, 6, 11]) (.test 1 6 (.good [0, 2, 4, 8] [1, 5, 6, 11]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 10 (.good [0, 1, 4, 10] [2, 5, 6, 7]) (.test 1 11 (.good [0, 2, 4, 8] [1, 5, 6, 11]) (.bad 1)))))))))) (.test 0 3 (.good [0, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 0 4 (.good [0, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 0 6 (.good [0, 4, 6] [1, 2, 5, 7, 8, 11]) (.test 0 7 (.test 1 0 (.good [0, 1, 4, 9] [2, 5, 6, 7]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 5 (.good [0, 3, 4, 7, 8] [1, 5, 6, 11]) (.test 1 6 (.good [0, 3, 4, 7, 8] [1, 5, 6, 11]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 10 (.good [0, 1, 4, 10] [2, 5, 6, 7]) (.test 1 11 (.good [0, 3, 4, 7, 8] [1, 5, 6, 11]) (.bad 1)))))))))) (.test 0 8 (.good [0, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 0 9 (.good [0, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 0 10 (.good [0, 4, 10] [2, 5, 6, 7]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece84_ok : valid piece84 [(2,7), (5,4), (6,4)] [(2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece86 : Cert :=
  (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 5 (.test 0 2 (.good [0, 2, 4, 6] [1, 5, 7, 11]) (.test 0 3 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 4 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 6 (.good [0, 2, 4, 6] [1, 5, 7, 11]) (.test 0 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 5, 6, 8]) (.test 1 3 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 4 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 5 (.good [0, 3, 4, 7, 8] [1, 5, 6, 11]) (.test 1 6 (.good [0, 3, 4, 7, 8] [1, 5, 6, 11]) (.test 1 8 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.test 4 1 (.test 10 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7, 9] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7, 9] [1, 5, 6, 8, 11]) (.test 8 7 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 5 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 6 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 7, 9] [1, 5, 6, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 7 (.test 8 0 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7] [1, 5, 6, 8, 11]) (.test 8 7 (.good [1, 4, 7, 8] [0, 2, 3, 5, 6, 9, 10, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7, 9] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 5 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 6 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7, 9] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 3, 4, 6, 7] [1, 5, 8, 11]) (.bad 8)))))))))) (.test 10 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 4 2 (.good [2, 4] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 4 3 (.good [3, 4, 9] [2, 5, 6, 8, 11]) (.test 4 5 (.test 10 1 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 5 (.good [0, 2, 4, 7, 10] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 4, 7, 10] [1, 5, 6, 8, 11]) (.test 8 7 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7, 9] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 5 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 6 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7, 9] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 7, 10] [1, 5, 6, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 7 (.test 8 0 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 1 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 4 (.good [0, 1, 4, 8] [2, 3, 5, 6, 7, 9, 10, 11]) (.test 8 5 (.good [0, 2, 3, 4, 7] [1, 5, 6, 8, 11]) (.test 8 6 (.good [0, 2, 3, 4, 7] [1, 5, 6, 8, 11]) (.test 8 7 (.good [1, 4, 7, 8, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 8 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 11]) (.test 3 10 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.test 3 11 (.good [0, 1, 4, 8, 9] [2, 3, 5, 6, 7, 10, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 9, 11]) (.test 9 2 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 3 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 5 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 6 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 7 (.good [0, 1, 4, 8, 10] [2, 3, 5, 6, 7, 9, 11]) (.test 9 8 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 7, 10] [1, 3, 5, 6, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [1, 4, 7, 8, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 8)))))))))) (.test 10 8 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4, 7] [1, 3, 5, 6, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 4 6 (.good [2, 4, 6, 7] [0, 1, 3, 5, 8, 9, 10, 11]) (.test 4 7 (.good [2, 4, 6, 7] [0, 1, 3, 5, 8, 9, 10, 11]) (.test 4 8 (.good [2, 4, 8] [1, 5, 6, 7, 11]) (.test 4 9 (.good [4, 9] [1, 2, 5, 6, 7, 8]) (.test 4 10 (.good [4, 10] [0, 1, 2, 5, 6, 7, 8]) (.bad 4)))))))))) (.test 11 6 (.good [4, 6, 11] [0, 1, 2, 3, 5, 7, 8, 9, 10]) (.test 11 7 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 11 8 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 1 9 (.good [0, 1, 3, 4, 9] [2, 5, 6, 8]) (.test 1 10 (.good [0, 1, 4, 10] [2, 5, 6, 8]) (.test 1 11 (.good [0, 3, 4, 7, 8] [1, 5, 6, 11]) (.bad 1)))))))))) (.test 0 8 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 9 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 10 (.good [0, 4, 10] [2, 5, 6, 8]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 7 6 (.test 0 2 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 3 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 4 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 6 (.good [0, 4, 6, 7] [1, 2, 5, 8, 11]) (.test 0 7 (.good [0, 4, 6, 7] [1, 2, 5, 8, 11]) (.test 0 8 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 9 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 10 (.good [0, 4, 10] [2, 5, 6, 8]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 5, 6, 8]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece86_ok : valid piece86 [(2,8), (5,4), (6,4)] [(2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece88 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece88_ok : valid piece88 [(2,9), (5,4), (6,4)] [(2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece90 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece90_ok : valid piece90 [(2,10), (5,4), (6,4)] [(2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece93 : Cert :=
  (.good [1, 3, 4, 7, 8] [0, 2, 5, 6, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece93_ok : valid piece93 [(4,1), (2,11), (5,4), (6,4)] [(2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece95 : Cert :=
  (.good [2, 4] [0, 1, 3, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece95_ok : valid piece95 [(4,2), (2,11), (5,4), (6,4)] [(4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece97 : Cert :=
  (.good [3, 4] [0, 2, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece97_ok : valid piece97 [(4,3), (2,11), (5,4), (6,4)] [(4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece100 : Cert :=
  (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece100_ok : valid piece100 [(0,2), (4,5), (2,11), (5,4), (6,4)] [(4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece102 : Cert :=
  (.good [0, 3, 4, 6, 8] [1, 2, 5, 7, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece102_ok : valid piece102 [(0,3), (4,5), (2,11), (5,4), (6,4)] [(0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece104 : Cert :=
  (.good [0, 3, 4, 6, 8] [1, 2, 5, 7, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece104_ok : valid piece104 [(0,4), (4,5), (2,11), (5,4), (6,4)] [(0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece106 : Cert :=
  (.good [0, 3, 4, 6, 8] [1, 2, 5, 7, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece106_ok : valid piece106 [(0,6), (4,5), (2,11), (5,4), (6,4)] [(0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece108 : Cert :=
  (.good [0, 3, 4, 7, 8] [1, 2, 5, 6, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece108_ok : valid piece108 [(0,7), (4,5), (2,11), (5,4), (6,4)] [(0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece110 : Cert :=
  (.good [0, 3, 4, 7, 8] [1, 2, 5, 6, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece110_ok : valid piece110 [(0,8), (4,5), (2,11), (5,4), (6,4)] [(0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece112 : Cert :=
  (.good [0, 4, 6, 9] [1, 2, 5, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece112_ok : valid piece112 [(0,9), (4,5), (2,11), (5,4), (6,4)] [(0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece114 : Cert :=
  (.good [0, 3, 4, 10] [1, 2, 5, 6, 7, 8, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece114_ok : valid piece114 [(0,10), (4,5), (2,11), (5,4), (6,4)] [(0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece117 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece117_ok : valid piece117 [(10,1), (0,11), (4,5), (2,11), (5,4), (6,4)] [(0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece119 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece119_ok : valid piece119 [(10,2), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece121 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece121_ok : valid piece121 [(10,3), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece123 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece123_ok : valid piece123 [(10,5), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece125 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece125_ok : valid piece125 [(10,6), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece127 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece127_ok : valid piece127 [(10,7), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece129 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece129_ok : valid piece129 [(10,8), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece131 : Cert :=
  (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece131_ok : valid piece131 [(10,9), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece134 : Cert :=
  (.test 8 0 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 7 11 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 1 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 4 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 8 5 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.test 11 2 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 3 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 4 (.good [4, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 11 5 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 6 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 7 11 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.bad 3)))))))))) (.test 8 10 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 8 11 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.bad 8))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece134_ok : valid piece134 [(9,0), (10,11), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece135 : Cert :=
  (.test 9 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 3 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9]) (.test 9 11 (.test 3 0 (.test 8 0 (.test 7 0 (.test 11 2 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.bad 1)))))))))) (.test 11 8 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 9 (.good [4, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 11 10 (.good [4, 10, 11] [0, 2, 3, 5, 6]) (.bad 11)))))))))) (.test 7 1 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.test 7 3 (.test 11 2 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.test 1 11 (.good [1, 4, 10, 11] [0, 2, 3, 5, 6]) (.bad 1)))))))))) (.test 11 8 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 11 9 (.good [4, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 11 10 (.good [4, 10, 11] [0, 2, 3, 5, 6]) (.bad 11)))))))))) (.test 7 4 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [1, 4, 7, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 7 10 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.test 7 11 (.good [1, 4, 7, 10, 11] [0, 2, 3, 5, 6]) (.bad 7)))))))))) (.test 8 1 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.test 8 4 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.test 8 5 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 10 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.test 8 11 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6]) (.bad 8)))))))))) (.test 3 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8]) (.test 3 10 (.test 8 0 (.test 11 2 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 3 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 11 4 (.good [4, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 11 5 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 11 (.good [1, 4, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 1 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 1 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 4 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 5 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 9, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 8 10 (.test 11 2 (.good [0, 1, 3, 4, 7, 8, 10] [2, 5, 6, 9, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8, 10] [2, 5, 6, 9, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8, 10] [2, 5, 6, 9, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 11 (.good [1, 4, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 1 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [1, 4, 7, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8, 10] [2, 5, 6, 9, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.bad 11)))))))))) (.test 8 11 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.bad 8)))))))))) (.test 3 11 (.test 8 0 (.test 11 2 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 3 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 4 (.good [4, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 11 5 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 6 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 11 (.good [1, 4, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 1 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.test 11 10 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10, 11]) (.bad 11)))))))))) (.test 8 1 (.good [1, 4, 7, 8, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [1, 4, 7, 8, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 6 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 7 (.good [0, 4, 11] [1, 5, 6, 7, 8]) (.test 8 9 (.test 11 2 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 11 (.good [1, 4, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 1 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 3, 4, 7, 8, 10] [2, 5, 6, 9, 11]) (.test 11 10 (.good [0, 1, 4, 7, 8, 9] [2, 3, 5, 6, 10, 11]) (.bad 11)))))))))) (.test 8 10 (.test 11 2 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 3 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 5 (.good [0, 4, 11] [1, 5, 6]) (.test 1 6 (.good [0, 4, 11] [1, 5, 6]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 10, 11]) (.test 1 10 (.good [0, 1, 4, 10] [2, 3, 5, 6, 7, 8, 9, 11]) (.test 1 11 (.good [1, 4, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 5 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 6 (.good [0, 4, 11] [1, 5, 6, 7]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10, 11]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 3, 5, 6, 8, 9, 11]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 11 9 (.good [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9, 11]) (.test 11 10 (.good [0, 1, 3, 4, 7, 8, 9] [2, 5, 6, 10, 11]) (.bad 11)))))))))) (.test 8 11 (.good [1, 4, 7, 8, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 8)))))))))) (.bad 3)))))))))) (.bad 9)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece135_ok : valid piece135 [(10,11), (0,11), (4,5), (2,11), (5,4), (6,4)] [(9,0), (10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece133 : Cert :=
  .test 9 0 piece134 piece135

private theorem piece133_ok : valid piece133 [(10,11), (0,11), (4,5), (2,11), (5,4), (6,4)] [(10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece134_ok,piece135_ok⟩

private def piece136 : Cert :=
  (.bad 10)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece136_ok : valid piece136 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,11), (10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece132 : Cert :=
  .test 10 11 piece133 piece136

private theorem piece132_ok : valid piece132 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,9), (10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece133_ok,piece136_ok⟩

private def piece130 : Cert :=
  .test 10 9 piece131 piece132

private theorem piece130_ok : valid piece130 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,8), (10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece131_ok,piece132_ok⟩

private def piece128 : Cert :=
  .test 10 8 piece129 piece130

private theorem piece128_ok : valid piece128 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,7), (10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece129_ok,piece130_ok⟩

private def piece126 : Cert :=
  .test 10 7 piece127 piece128

private theorem piece126_ok : valid piece126 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,6), (10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece127_ok,piece128_ok⟩

private def piece124 : Cert :=
  .test 10 6 piece125 piece126

private theorem piece124_ok : valid piece124 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,5), (10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece125_ok,piece126_ok⟩

private def piece122 : Cert :=
  .test 10 5 piece123 piece124

private theorem piece122_ok : valid piece122 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,3), (10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece123_ok,piece124_ok⟩

private def piece120 : Cert :=
  .test 10 3 piece121 piece122

private theorem piece120_ok : valid piece120 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,2), (10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece121_ok,piece122_ok⟩

private def piece118 : Cert :=
  .test 10 2 piece119 piece120

private theorem piece118_ok : valid piece118 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(10,1), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece119_ok,piece120_ok⟩

private def piece116 : Cert :=
  .test 10 1 piece117 piece118

private theorem piece116_ok : valid piece116 [(0,11), (4,5), (2,11), (5,4), (6,4)] [(0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece117_ok,piece118_ok⟩

private def piece137 : Cert :=
  (.bad 0)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece137_ok : valid piece137 [(4,5), (2,11), (5,4), (6,4)] [(0,11), (0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece115 : Cert :=
  .test 0 11 piece116 piece137

private theorem piece115_ok : valid piece115 [(4,5), (2,11), (5,4), (6,4)] [(0,10), (0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece116_ok,piece137_ok⟩

private def piece113 : Cert :=
  .test 0 10 piece114 piece115

private theorem piece113_ok : valid piece113 [(4,5), (2,11), (5,4), (6,4)] [(0,9), (0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece114_ok,piece115_ok⟩

private def piece111 : Cert :=
  .test 0 9 piece112 piece113

private theorem piece111_ok : valid piece111 [(4,5), (2,11), (5,4), (6,4)] [(0,8), (0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece112_ok,piece113_ok⟩

private def piece109 : Cert :=
  .test 0 8 piece110 piece111

private theorem piece109_ok : valid piece109 [(4,5), (2,11), (5,4), (6,4)] [(0,7), (0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece110_ok,piece111_ok⟩

private def piece107 : Cert :=
  .test 0 7 piece108 piece109

private theorem piece107_ok : valid piece107 [(4,5), (2,11), (5,4), (6,4)] [(0,6), (0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece108_ok,piece109_ok⟩

private def piece105 : Cert :=
  .test 0 6 piece106 piece107

private theorem piece105_ok : valid piece105 [(4,5), (2,11), (5,4), (6,4)] [(0,4), (0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece106_ok,piece107_ok⟩

private def piece103 : Cert :=
  .test 0 4 piece104 piece105

private theorem piece103_ok : valid piece103 [(4,5), (2,11), (5,4), (6,4)] [(0,3), (0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece104_ok,piece105_ok⟩

private def piece101 : Cert :=
  .test 0 3 piece102 piece103

private theorem piece101_ok : valid piece101 [(4,5), (2,11), (5,4), (6,4)] [(0,2), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece102_ok,piece103_ok⟩

private def piece99 : Cert :=
  .test 0 2 piece100 piece101

private theorem piece99_ok : valid piece99 [(4,5), (2,11), (5,4), (6,4)] [(4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece100_ok,piece101_ok⟩

private def piece138 : Cert :=
  (.test 4 6 (.good [4, 6] [0, 1, 2, 3, 5, 7, 8, 9, 10]) (.test 4 7 (.good [1, 3, 4, 7, 8] [0, 2, 5, 6, 9, 10, 11]) (.test 4 8 (.good [1, 3, 4, 7, 8] [0, 2, 5, 6, 9, 10, 11]) (.test 4 9 (.good [4, 9] [0, 2, 5, 6, 7, 8, 10, 11]) (.test 4 10 (.good [3, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.bad 4))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece138_ok : valid piece138 [(2,11), (5,4), (6,4)] [(4,5), (4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece98 : Cert :=
  .test 4 5 piece99 piece138

private theorem piece98_ok : valid piece98 [(2,11), (5,4), (6,4)] [(4,3), (4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece99_ok,piece138_ok⟩

private def piece96 : Cert :=
  .test 4 3 piece97 piece98

private theorem piece96_ok : valid piece96 [(2,11), (5,4), (6,4)] [(4,2), (4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece97_ok,piece98_ok⟩

private def piece94 : Cert :=
  .test 4 2 piece95 piece96

private theorem piece94_ok : valid piece94 [(2,11), (5,4), (6,4)] [(4,1), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece95_ok,piece96_ok⟩

private def piece92 : Cert :=
  .test 4 1 piece93 piece94

private theorem piece92_ok : valid piece92 [(2,11), (5,4), (6,4)] [(2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece93_ok,piece94_ok⟩

private def piece139 : Cert :=
  (.bad 2)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece139_ok : valid piece139 [(5,4), (6,4)] [(2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece91 : Cert :=
  .test 2 11 piece92 piece139

private theorem piece91_ok : valid piece91 [(5,4), (6,4)] [(2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece92_ok,piece139_ok⟩

private def piece89 : Cert :=
  .test 2 10 piece90 piece91

private theorem piece89_ok : valid piece89 [(5,4), (6,4)] [(2,9), (2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece90_ok,piece91_ok⟩

private def piece87 : Cert :=
  .test 2 9 piece88 piece89

private theorem piece87_ok : valid piece87 [(5,4), (6,4)] [(2,8), (2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece88_ok,piece89_ok⟩

private def piece85 : Cert :=
  .test 2 8 piece86 piece87

private theorem piece85_ok : valid piece85 [(5,4), (6,4)] [(2,7), (2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece86_ok,piece87_ok⟩

private def piece83 : Cert :=
  .test 2 7 piece84 piece85

private theorem piece83_ok : valid piece83 [(5,4), (6,4)] [(2,6), (2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece84_ok,piece85_ok⟩

private def piece81 : Cert :=
  .test 2 6 piece82 piece83

private theorem piece81_ok : valid piece81 [(5,4), (6,4)] [(2,5), (2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece82_ok,piece83_ok⟩

private def piece79 : Cert :=
  .test 2 5 piece80 piece81

private theorem piece79_ok : valid piece79 [(5,4), (6,4)] [(2,1), (2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece80_ok,piece81_ok⟩

private def piece77 : Cert :=
  .test 2 1 piece78 piece79

private theorem piece77_ok : valid piece77 [(5,4), (6,4)] [(2,0), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece78_ok,piece79_ok⟩

private def piece75 : Cert :=
  .test 2 0 piece76 piece77

private theorem piece75_ok : valid piece75 [(5,4), (6,4)] [(5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece76_ok,piece77_ok⟩

private def piece140 : Cert :=
  (.test 5 7 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 8 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 9 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 10 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 11 (.test 4 1 (.good [1, 2, 4] [0, 3, 5, 7, 8, 9, 10, 11]) (.test 4 2 (.good [1, 2, 4] [0, 3, 5, 7, 8, 9, 10, 11]) (.test 4 3 (.good [3, 4] [0, 5, 9, 10, 11]) (.test 4 5 (.test 2 0 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 1 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [5, 11]) (.test 11 6 (.good [3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 11 7 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 8 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 5 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 6 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 7 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [5, 11]) (.test 11 6 (.good [4, 6, 11] [0, 1, 2, 3, 5, 7, 8, 9, 10]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 10] [2, 5, 6, 7, 8, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 5 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 6 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.good [3, 4, 8, 11] [1, 2, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 8 (.test 7 0 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 1 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 3 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 5 (.test 11 2 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [5, 7, 11]) (.test 11 6 (.good [4, 6, 11] [0, 1, 2, 3, 5, 7, 8, 9, 10]) (.test 11 7 (.good [0, 1, 2, 4] [5, 7, 11]) (.test 11 8 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 7 6 (.test 0 2 (.good [0, 2, 4, 8, 11] [1, 5, 6, 7]) (.test 0 3 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 4 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 6 (.good [0, 4, 6] [1, 2, 5, 7, 8, 11]) (.test 0 7 (.good [0, 4, 6, 7] [1, 2, 5, 8, 11]) (.test 0 8 (.good [0, 2, 4, 8, 11] [1, 5, 6, 7]) (.test 0 9 (.good [0, 3, 4, 9] [2, 5, 6, 8]) (.test 0 10 (.good [0, 4, 10] [2, 5, 6, 7, 8]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 5, 6, 8]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 2 9 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 10 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 11 (.test 0 2 (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 3 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 4 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 6 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 7 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 8 (.good [0, 3, 4, 6, 7, 8] [1, 2, 5, 11]) (.test 0 9 (.good [0, 3, 4, 9] [1, 2, 5, 6, 7, 8, 11]) (.test 0 10 (.good [0, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.test 10 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 3 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10, 11]) (.test 11 4 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10, 11]) (.test 11 6 (.good [4, 6, 11] [0, 1, 2, 3, 5, 7, 8, 9, 10]) (.test 11 7 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4] [3, 5, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.bad 10)))))))))) (.bad 0)))))))))) (.bad 2)))))))))) (.test 4 6 (.good [4, 6] [0, 2, 3, 5, 7, 8, 9, 10, 11]) (.test 4 7 (.good [1, 2, 4, 7] [0, 3, 5, 8, 9, 10, 11]) (.test 4 8 (.good [1, 2, 4, 8] [0, 3, 5, 9, 10, 11]) (.test 4 9 (.good [4, 9] [0, 5, 10, 11]) (.test 4 10 (.good [4, 10] [0, 5, 11]) (.bad 4)))))))))) (.bad 5))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece140_ok : valid piece140 [(6,4)] [(5,4), (5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  decide +kernel

private def piece74 : Cert :=
  .test 5 4 piece75 piece140

private theorem piece74_ok : valid piece74 [(6,4)] [(5,3), (5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece75_ok,piece140_ok⟩

private def piece72 : Cert :=
  .test 5 3 piece73 piece74

private theorem piece72_ok : valid piece72 [(6,4)] [(5,2), (5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece73_ok,piece74_ok⟩

private def piece6 : Cert :=
  .test 5 2 piece7 piece72

private theorem piece6_ok : valid piece6 [(6,4)] [(5,0), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece7_ok,piece72_ok⟩

private def piece4 : Cert :=
  .test 5 0 piece5 piece6

private theorem piece4_ok : valid piece4 [(6,4)] [(6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece5_ok,piece6_ok⟩

private def piece142 : Cert :=
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece142_ok : valid piece142 [(6,5)] [(6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece144 : Cert :=
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece144_ok : valid piece144 [(6,7)] [(6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece146 : Cert :=
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece146_ok : valid piece146 [(6,8)] [(6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece148 : Cert :=
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece148_ok : valid piece148 [(6,9)] [(6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece150 : Cert :=
  (.good [1, 2, 4, 11] [0, 3, 5, 6, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece150_ok : valid piece150 [(6,10)] [(6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece153 : Cert :=
  (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece153_ok : valid piece153 [(4,1), (6,11)] [(6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece155 : Cert :=
  (.good [1, 2, 4] [0, 3, 5, 6, 7, 8, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece155_ok : valid piece155 [(4,2), (6,11)] [(4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece157 : Cert :=
  (.good [3, 4] [0, 5, 6, 9, 10, 11])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece157_ok : valid piece157 [(4,3), (6,11)] [(4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece160 : Cert :=
  (.good [1, 3, 4, 7, 8, 11] [0, 5, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece160_ok : valid piece160 [(5,0), (4,5), (6,11)] [(4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece162 : Cert :=
  (.test 2 0 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 1 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 4 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [5, 6, 11]) (.test 11 6 (.good [0, 1, 2, 4] [5, 6, 11]) (.test 11 7 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 8 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 5 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 6 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 7 (.test 1 0 (.good [0, 1, 4] [2, 5, 6, 7]) (.test 1 3 (.good [0, 1, 3, 4, 6, 8] [2, 5, 7]) (.test 1 4 (.good [0, 1, 3, 4, 6, 8] [2, 5, 7]) (.test 1 5 (.test 0 2 (.good [0, 2, 4, 6] [1, 5, 11]) (.test 0 3 (.good [0, 3, 4, 8] [1, 2, 5, 7, 11]) (.test 0 4 (.good [0, 3, 4, 8] [1, 2, 5, 7, 11]) (.test 0 6 (.good [0, 2, 4, 6] [1, 5, 11]) (.test 0 7 (.good [0, 2, 4, 7] [1, 5, 6, 11]) (.test 0 8 (.good [0, 3, 4, 8] [1, 2, 5, 7, 11]) (.test 0 9 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 1 6 (.good [0, 1, 3, 4, 6, 8] [2, 5, 7]) (.test 1 8 (.good [0, 1, 3, 4, 6, 8] [2, 5, 7]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7]) (.test 1 10 (.good [0, 1, 4, 10] [2, 5, 6, 7, 8]) (.test 1 11 (.good [1, 4, 6, 11] [0, 2, 3, 5, 9, 10]) (.bad 1)))))))))) (.test 2 8 (.test 7 0 (.good [0, 1, 4, 7] [2, 5, 6, 8]) (.test 7 1 (.good [0, 1, 4, 7] [2, 5, 6, 8]) (.test 7 3 (.good [0, 1, 3, 4, 6, 7] [2, 5, 8]) (.test 7 4 (.good [0, 1, 3, 4, 6, 7] [2, 5, 8]) (.test 7 5 (.test 11 2 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 6 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 7 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 8 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 7 6 (.good [0, 1, 3, 4, 6, 7] [2, 5, 8]) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 5, 6, 8]) (.test 7 11 (.good [1, 4, 6, 7, 11] [0, 2, 3, 5, 9, 10]) (.bad 7)))))))))) (.test 2 9 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 10 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 11 (.test 0 2 (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 3 (.good [0, 3, 4] [1, 2, 5, 6, 8, 11]) (.test 0 4 (.good [0, 3, 4] [1, 2, 5, 6, 8, 11]) (.test 0 6 (.test 10 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 2 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 3 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 5 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 6 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 4 (.good [4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 6 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 7 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.test 10 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 7 (.good [0, 3, 4, 7, 8] [1, 2, 5, 11]) (.test 0 8 (.good [0, 3, 4, 7, 8] [1, 2, 5, 11]) (.test 0 9 (.good [0, 3, 4, 9] [1, 2, 5, 6, 7, 8, 11]) (.test 0 10 (.good [0, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.test 10 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 3 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10, 11]) (.test 11 4 (.good [4, 6, 11] [0, 2, 3, 5, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10, 11]) (.test 11 7 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.bad 10)))))))))) (.bad 0)))))))))) (.bad 2))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece162_ok : valid piece162 [(5,2), (4,5), (6,11)] [(5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece164 : Cert :=
  (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece164_ok : valid piece164 [(5,3), (4,5), (6,11)] [(5,2), (5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece166 : Cert :=
  (.test 2 0 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 1 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 4 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 5 (.good [0, 1, 2, 3, 4, 8] [5, 6, 11]) (.test 11 6 (.good [0, 1, 2, 3, 4, 8] [5, 6, 11]) (.test 11 7 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 8 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 5 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 6 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 7 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 3, 4, 7, 8] [5, 6, 11]) (.test 11 6 (.good [0, 1, 3, 4, 7, 8] [5, 6, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 3 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 4 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 5 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 6 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 8 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 9 (.good [0, 1, 3, 4, 8, 9] [2, 5, 6, 7, 11]) (.test 1 10 (.good [3, 4, 7, 8, 11] [0, 1, 5, 6, 9, 10]) (.test 1 11 (.good [1, 4, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 1)))))))))) (.test 11 8 (.good [3, 4, 8, 11] [1, 2, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 8 (.test 7 0 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 1 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 3 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 4 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 5 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 6 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 7 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 8 (.good [2, 4, 8, 11] [1, 5, 6, 7]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 7 6 (.test 0 2 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 3 (.good [0, 3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 4 (.good [0, 3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 6 (.good [0, 3, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 7 (.good [0, 4, 6, 7, 11] [1, 2, 5, 8]) (.test 0 8 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 9 (.good [0, 4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 7 9 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 5, 6, 8]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 2 9 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 10 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 11 (.test 0 2 (.test 10 1 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4, 9] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 5 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 6 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 3 (.good [0, 3, 4, 7, 8] [1, 2, 5, 11]) (.test 0 4 (.good [0, 3, 4, 7, 8] [1, 2, 5, 11]) (.test 0 6 (.test 10 1 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 2 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 3 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 5 (.good [0, 4, 6, 11] [1, 2, 3, 5, 8, 9, 10]) (.test 10 6 (.test 11 2 (.good [2, 4, 11] [1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 4 (.good [4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 6 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 7 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.test 10 7 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 8 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 7 (.good [0, 3, 4, 7, 8] [1, 2, 5, 11]) (.test 0 8 (.good [0, 3, 4, 7, 8] [1, 2, 5, 11]) (.test 0 9 (.good [0, 3, 4, 9] [1, 2, 5, 6, 7, 8, 11]) (.test 0 10 (.good [0, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.test 10 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 3 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [0, 1, 2, 4, 8] [3, 5, 6, 9, 10, 11]) (.test 11 4 (.good [4, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4, 8] [3, 5, 6, 9, 10, 11]) (.test 11 6 (.good [0, 1, 2, 4, 8] [3, 5, 6, 9, 10, 11]) (.test 11 7 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.bad 10)))))))))) (.bad 0)))))))))) (.bad 2))))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece166_ok : valid piece166 [(5,4), (4,5), (6,11)] [(5,3), (5,2), (5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece167 : Cert :=
  (.test 5 7 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 8 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 9 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 10 (.good [1, 2, 4, 6, 11] [0, 3, 5, 7, 8, 9, 10]) (.test 5 11 (.test 2 0 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 1 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4, 6] [5, 11]) (.test 11 6 (.good [0, 1, 2, 3, 4, 7] [5, 6, 11]) (.test 11 7 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 8 (.good [3, 4, 7, 8, 11] [0, 1, 2, 5, 6, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 5 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 6 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 7 (.test 11 2 (.good [2, 4, 11] [0, 1, 3, 5, 6, 7, 8, 9, 10]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4, 6] [5, 11]) (.test 11 6 (.good [0, 1, 2, 4, 7] [5, 6, 11]) (.test 11 7 (.test 1 0 (.good [0, 1, 4, 6] [2, 5, 7, 8, 11]) (.test 1 3 (.good [0, 1, 3, 4, 6] [2, 5, 7, 8, 11]) (.test 1 4 (.good [0, 1, 3, 4, 6] [2, 5, 7, 8, 11]) (.test 1 5 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 1 6 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 1 8 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 1 9 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 1 10 (.good [2, 4, 7, 11] [0, 1, 3, 5, 6, 8, 9, 10]) (.test 1 11 (.good [0, 1, 4, 11] [2, 5, 6, 7, 8]) (.bad 1)))))))))) (.test 11 8 (.good [3, 4, 8, 11] [0, 1, 2, 5, 6, 7, 9, 10]) (.test 11 9 (.good [4, 9, 11] [1, 2, 5, 6, 7, 8]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 2 8 (.test 7 0 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 1 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 3 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 4 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8]) (.test 7 5 (.test 11 2 (.good [2, 4, 11] [1, 5, 6, 7]) (.test 11 3 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 4 (.good [3, 4, 11] [0, 1, 2, 5, 6, 7, 8, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4, 6] [5, 7, 11]) (.test 11 6 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 7 (.good [0, 1, 2, 4] [5, 6, 7, 11]) (.test 11 8 (.good [2, 4, 8, 11] [0, 1, 3, 5, 6, 7, 9, 10]) (.test 11 9 (.good [4, 9, 11] [0, 1, 2, 5, 6, 7, 8, 10]) (.test 11 10 (.good [4, 10, 11] [0, 1, 2, 5, 6, 7, 8]) (.bad 11)))))))))) (.test 7 6 (.test 0 2 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 3 (.good [0, 3, 4] [1, 2, 5, 7, 8, 11]) (.test 0 4 (.good [0, 3, 4] [1, 2, 5, 7, 8, 11]) (.test 0 6 (.good [0, 4, 6, 11] [1, 2, 5, 7, 8]) (.test 0 7 (.good [0, 4, 6, 7, 11] [1, 2, 5, 8]) (.test 0 8 (.good [0, 2, 4, 8] [1, 5, 6, 7, 11]) (.test 0 9 (.good [0, 4, 9] [2, 5, 6, 7, 8]) (.test 0 10 (.good [0, 4, 10] [2, 5, 6, 8]) (.test 0 11 (.good [0, 4, 11] [1, 2, 5, 6, 7, 8]) (.bad 0)))))))))) (.test 7 9 (.good [0, 1, 4, 7, 9] [2, 5, 6, 8]) (.test 7 10 (.good [0, 1, 4, 7, 10] [2, 5, 6, 8]) (.test 7 11 (.good [1, 4, 7, 11] [0, 2, 3, 5, 6, 9, 10]) (.bad 7)))))))))) (.test 2 9 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 10 (.good [1, 3, 4, 7, 8, 11] [0, 2, 5, 6, 9, 10]) (.test 2 11 (.test 0 2 (.test 10 1 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 2 (.test 8 0 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 1 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 4 (.good [0, 1, 4, 7, 8] [2, 3, 5, 6, 9, 10]) (.test 8 5 (.good [0, 2, 4] [1, 5, 6, 7, 8, 11]) (.test 8 6 (.good [0, 2, 4] [1, 5, 6, 7, 8, 11]) (.test 8 7 (.good [0, 2, 4] [1, 5, 6, 7, 8, 11]) (.test 8 9 (.test 3 0 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 1 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.test 3 2 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 5 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 6 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 7 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.test 3 8 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.test 3 10 (.good [1, 4, 7, 8, 9, 11] [0, 2, 3, 5, 6, 10]) (.test 3 11 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 11]) (.bad 3)))))))))) (.test 8 10 (.test 9 0 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 1 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.test 9 2 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 3 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 5 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 6 (.good [1, 4, 7, 8, 10, 11] [0, 2, 3, 5, 6, 9]) (.test 9 7 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.test 9 8 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.test 9 11 (.good [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9, 11]) (.bad 9)))))))))) (.test 8 11 (.good [0, 2, 4] [1, 5, 6, 7, 8, 11]) (.bad 8)))))))))) (.test 10 3 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 5 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 6 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 7 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 8 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 9 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.test 10 11 (.good [0, 2, 4] [1, 3, 5, 6, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 3 (.good [0, 3, 4] [1, 2, 5, 6, 7, 8, 11]) (.test 0 4 (.good [0, 3, 4] [1, 2, 5, 6, 7, 8, 11]) (.test 0 6 (.test 10 1 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 2 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 3 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 5 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 6 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [0, 1, 2, 4, 7] [3, 5, 6, 8, 9, 10, 11]) (.test 11 4 (.good [4, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 11 5 (.good [0, 2, 4, 6, 10] [5, 11]) (.test 11 6 (.good [0, 1, 2, 3, 4] [5, 6, 9, 10, 11]) (.test 11 7 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.test 10 7 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 8 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 9 (.good [0, 4, 6, 11] [1, 2, 3, 5, 7, 8, 9, 10]) (.test 10 11 (.good [0, 2, 4, 6] [1, 3, 5, 7, 8, 9, 10, 11]) (.bad 10)))))))))) (.test 0 7 (.good [0, 3, 4, 7, 8] [1, 2, 5, 6, 11]) (.test 0 8 (.good [0, 3, 4, 7, 8] [1, 2, 5, 6, 11]) (.test 0 9 (.good [0, 4, 9] [1, 2, 5, 6, 7, 8, 11]) (.test 0 10 (.good [0, 4, 10] [1, 2, 5, 6, 7, 8, 11]) (.test 0 11 (.test 10 1 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 2 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 3 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 5 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 6 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 7 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 8 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 9 (.good [0, 4, 11] [1, 2, 3, 5, 6, 7, 8, 9, 10]) (.test 10 11 (.test 11 2 (.good [0, 1, 3, 4, 7, 8] [2, 5, 6, 9, 10, 11]) (.test 11 3 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11]) (.test 11 4 (.good [4, 11] [0, 2, 3, 5, 6, 9, 10]) (.test 11 5 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11]) (.test 11 6 (.good [0, 1, 2, 3, 4] [5, 6, 9, 10, 11]) (.test 11 7 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11]) (.test 11 8 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11]) (.test 11 9 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11]) (.test 11 10 (.good [0, 1, 2, 4, 6] [3, 5, 7, 8, 9, 10, 11]) (.bad 11)))))))))) (.bad 10)))))))))) (.bad 0)))))))))) (.bad 2)))))))))) (.bad 5))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece167_ok : valid piece167 [(4,5), (6,11)] [(5,4), (5,3), (5,2), (5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece165 : Cert :=
  .test 5 4 piece166 piece167

private theorem piece165_ok : valid piece165 [(4,5), (6,11)] [(5,3), (5,2), (5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece166_ok,piece167_ok⟩

private def piece163 : Cert :=
  .test 5 3 piece164 piece165

private theorem piece163_ok : valid piece163 [(4,5), (6,11)] [(5,2), (5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece164_ok,piece165_ok⟩

private def piece161 : Cert :=
  .test 5 2 piece162 piece163

private theorem piece161_ok : valid piece161 [(4,5), (6,11)] [(5,0), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece162_ok,piece163_ok⟩

private def piece159 : Cert :=
  .test 5 0 piece160 piece161

private theorem piece159_ok : valid piece159 [(4,5), (6,11)] [(4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece160_ok,piece161_ok⟩

private def piece168 : Cert :=
  (.test 4 6 (.good [2, 4, 6] [0, 1, 3, 5, 7, 8, 9, 10, 11]) (.test 4 7 (.good [2, 4, 7] [0, 3, 5, 6, 8, 9, 10, 11]) (.test 4 8 (.good [2, 4, 8] [0, 3, 5, 6, 9, 10, 11]) (.test 4 9 (.good [4, 9] [0, 5, 6, 10, 11]) (.test 4 10 (.good [4, 10] [0, 5, 6, 11]) (.bad 4))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece168_ok : valid piece168 [(6,11)] [(4,5), (4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece158 : Cert :=
  .test 4 5 piece159 piece168

private theorem piece158_ok : valid piece158 [(6,11)] [(4,3), (4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece159_ok,piece168_ok⟩

private def piece156 : Cert :=
  .test 4 3 piece157 piece158

private theorem piece156_ok : valid piece156 [(6,11)] [(4,2), (4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece157_ok,piece158_ok⟩

private def piece154 : Cert :=
  .test 4 2 piece155 piece156

private theorem piece154_ok : valid piece154 [(6,11)] [(4,1), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece155_ok,piece156_ok⟩

private def piece152 : Cert :=
  .test 4 1 piece153 piece154

private theorem piece152_ok : valid piece152 [(6,11)] [(6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece153_ok,piece154_ok⟩

private def piece169 : Cert :=
  (.bad 6)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece169_ok : valid piece169 [] [(6,11), (6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  decide +kernel

private def piece151 : Cert :=
  .test 6 11 piece152 piece169

private theorem piece151_ok : valid piece151 [] [(6,10), (6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece152_ok,piece169_ok⟩

private def piece149 : Cert :=
  .test 6 10 piece150 piece151

private theorem piece149_ok : valid piece149 [] [(6,9), (6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece150_ok,piece151_ok⟩

private def piece147 : Cert :=
  .test 6 9 piece148 piece149

private theorem piece147_ok : valid piece147 [] [(6,8), (6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece148_ok,piece149_ok⟩

private def piece145 : Cert :=
  .test 6 8 piece146 piece147

private theorem piece145_ok : valid piece145 [] [(6,7), (6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece146_ok,piece147_ok⟩

private def piece143 : Cert :=
  .test 6 7 piece144 piece145

private theorem piece143_ok : valid piece143 [] [(6,5), (6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece144_ok,piece145_ok⟩

private def piece141 : Cert :=
  .test 6 5 piece142 piece143

private theorem piece141_ok : valid piece141 [] [(6,4), (6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece142_ok,piece143_ok⟩

private def piece3 : Cert :=
  .test 6 4 piece4 piece141

private theorem piece3_ok : valid piece3 [] [(6,3), (6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece4_ok,piece141_ok⟩

private def piece1 : Cert :=
  .test 6 3 piece2 piece3

private theorem piece1_ok : valid piece1 [] [(6,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece2_ok,piece3_ok⟩

private def cert : Cert :=
  .test 6 0 piece0 piece1

private theorem cert_ok : valid cert [] []=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece0_ok,piece1_ok⟩

theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M :=
  sound M hM cert [] [] (by simp) (by simp) cert_ok

end PEqualNP.Outside.L_lib_28784_aux

theorem PEqualNP.Outside.L_lib_28784 :
    let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 9], [0, 11], [1, 6], [1, 2], [2, 8], [2, 3], [4, 10], [0, 4], [0, 1]]
    ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_28784_aux.verified M hM
