import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28806_aux

private def base : List (List ℕ) := [[3, 4], [7, 8], [0, 3], [1, 6], [3, 5], [1, 3], [1, 8], [8, 9], [2, 10], [2, 8], [0, 2]]
private def n : ℕ := 11
private def s : ℕ := 3
private def t : ℕ := 8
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
  (.good [1, 2, 3, 7, 9] [0, 4, 5, 6, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece0_ok : valid piece0 [(5,0)] []=true := by
  decide +kernel

private def piece3 : Cert :=
  (.good [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece3_ok : valid piece3 [(4,0), (5,2)] [(5,0)]=true := by
  decide +kernel

private def piece5 : Cert :=
  (.test 6 0 (.test 2 1 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 2 4 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 2 5 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 2 6 (.test 9 0 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 1 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 3 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10]) (.test 9 5 (.good [0, 1, 3, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 7 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 10 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.bad 9))))))))) (.test 2 7 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 2 8 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 2 9 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 2 10 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.test 0 1 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 6 5 (.good [3, 5, 6] [0, 1, 2, 4, 7, 8, 9]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 9 0 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 1 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 3 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 4 (.good [1, 3, 4, 7, 9] [2, 5, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 7 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 10 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.bad 9))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 7, 9] [2, 5, 6, 8, 10]) (.test 9 5 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 7, 9, 10] [0, 2, 4, 5, 6, 8]) (.test 10 3 (.good [1, 3, 7, 9, 10] [0, 2, 4, 5, 6, 8]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 6 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 7 (.good [1, 3, 7, 9, 10] [0, 2, 4, 5, 6, 8]) (.test 10 8 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [1, 3, 7, 9, 10] [0, 2, 4, 5, 6, 8]) (.bad 10))))))))) (.bad 9))))))))) (.bad 2))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8]) (.test 8 7 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece5_ok : valid piece5 [(4,1), (5,2)] [(4,0), (5,0)]=true := by
  decide +kernel

private def piece7 : Cert :=
  (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 9 0 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 1 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 3 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.test 9 4 (.good [0, 1, 3, 4, 7, 9] [2, 5, 6, 8, 10]) (.test 9 5 (.good [0, 1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [0, 2, 4, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [0, 2, 4, 8, 10]) (.test 9 10 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.bad 9))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.test 0 1 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 6 5 (.good [3, 5, 6] [0, 1, 2, 4, 7, 8, 9]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 7 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 10 (.good [0, 1, 3, 7, 9, 10] [2, 4, 5, 6, 8]) (.bad 9))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [0, 2, 4, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [0, 2, 4, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 7, 9, 10] [0, 2, 4, 5, 6, 8]) (.test 10 3 (.good [1, 3, 7, 9, 10] [0, 2, 4, 5, 6, 8]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 6 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 7 (.good [3, 6, 7, 9, 10] [0, 1, 2, 4, 5, 8]) (.test 10 8 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 7, 9, 10] [0, 1, 2, 4, 5, 8]) (.bad 10))))))))) (.bad 9))))))))) (.bad 2))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8]) (.test 8 7 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece7_ok : valid piece7 [(4,2), (5,2)] [(4,1), (4,0), (5,0)]=true := by
  decide +kernel

private def piece8 : Cert :=
  (.test 4 6 (.good [1, 2, 3, 5, 7, 9] [0, 4, 6, 8, 10]) (.test 4 7 (.test 1 0 (.test 2 1 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 5 (.good [3, 4, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 5 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 6 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 7 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 8 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 9 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 10 (.good [0, 1, 3] [2, 4, 5, 6, 8, 10]) (.bad 2))))))))) (.test 1 2 (.good [1, 2, 3, 6] [0, 4, 7, 8, 9, 10]) (.test 1 3 (.good [1, 2, 3, 6] [0, 4, 7, 8, 9, 10]) (.test 1 4 (.test 0 1 (.test 2 1 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10]) (.test 6 5 (.good [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10]) (.test 6 5 (.good [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 5 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 6 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.test 0 2 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 5 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 6 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 7 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 8 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 9 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 10 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.bad 0))))))))) (.test 1 5 (.good [1, 3, 5] [0, 2, 4, 6, 7, 8, 9, 10]) (.test 1 6 (.good [1, 2, 3, 6] [0, 4, 7, 8, 9, 10]) (.test 1 9 (.good [1, 2, 3, 9] [0, 4, 6, 7, 8, 10]) (.test 1 10 (.test 2 1 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 6] [1, 2, 5, 7, 8, 9]) (.test 6 5 (.good [3, 4, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 5 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 6 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 7 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 8 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 9 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 10 (.test 6 0 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [0, 3, 4, 6] [2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 7 (.good [1, 3, 6, 7, 9] [0, 2, 4, 5, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 10 3 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 10 6 (.good [3, 6, 10] [0, 1, 2, 4, 5, 7, 8, 9]) (.test 10 7 (.good [3, 6, 7, 9, 10] [0, 1, 2, 4, 5, 8]) (.test 10 8 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 7, 9, 10] [0, 1, 2, 4, 5, 8]) (.bad 10))))))))) (.bad 9))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8]) (.test 8 7 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6))))))))) (.bad 2))))))))) (.bad 1))))))))) (.test 4 8 (.good [1, 2, 3, 5, 7, 9] [0, 4, 6, 8, 10]) (.test 4 9 (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 1 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.test 0 1 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 0 2 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 6 5 (.good [3, 5, 6] [0, 1, 2, 4, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7] [2, 4, 5, 6, 8, 10]) (.test 7 1 (.good [0, 1, 3, 7] [2, 4, 5, 6, 8, 10]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.test 7 0 (.good [0, 1, 3, 7] [2, 4, 5, 6, 8, 10]) (.test 7 1 (.good [0, 1, 3, 7] [2, 4, 5, 6, 8, 10]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.test 7 10 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 4, 5, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 3 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 6 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 7 (.good [3, 6, 7, 10] [0, 1, 2, 4, 5, 8, 9]) (.test 10 8 (.good [1, 2, 3, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 7, 9, 10] [0, 1, 2, 4, 5, 8]) (.bad 10))))))))) (.bad 9))))))))) (.bad 7))))))))) (.bad 2))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 5, 7, 9] [6, 8]) (.test 8 7 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6))))))))) (.test 4 10 (.good [1, 2, 3, 5, 7, 9] [0, 4, 6, 8, 10]) (.bad 4))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece8_ok : valid piece8 [(5,2)] [(4,2), (4,1), (4,0), (5,0)]=true := by
  decide +kernel

private def piece6 : Cert :=
  .test 4 2 piece7 piece8

private theorem piece6_ok : valid piece6 [(5,2)] [(4,1), (4,0), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece7_ok,piece8_ok⟩

private def piece4 : Cert :=
  .test 4 1 piece5 piece6

private theorem piece4_ok : valid piece4 [(5,2)] [(4,0), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece5_ok,piece6_ok⟩

private def piece2 : Cert :=
  .test 4 0 piece3 piece4

private theorem piece2_ok : valid piece2 [(5,2)] [(5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece3_ok,piece4_ok⟩

private def piece10 : Cert :=
  (.good [1, 2, 3, 7, 9] [0, 4, 5, 6, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece10_ok : valid piece10 [(5,4)] [(5,2), (5,0)]=true := by
  decide +kernel

private def piece12 : Cert :=
  (.good [1, 2, 3, 7, 9] [0, 4, 5, 6, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece12_ok : valid piece12 [(5,6)] [(5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece15 : Cert :=
  (.test 2 1 (.test 6 0 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 6 2 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 3 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 4 (.good [0, 3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.test 2 5 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.test 2 6 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.test 2 7 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.test 2 8 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.test 2 9 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.test 2 10 (.good [0, 1, 3] [2, 4, 5, 6, 7, 8, 9, 10]) (.bad 2)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece15_ok : valid piece15 [(1,0), (5,7)] [(5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece17 : Cert :=
  (.good [1, 2, 3, 9] [0, 4, 5, 6, 7, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece17_ok : valid piece17 [(1,2), (5,7)] [(1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece19 : Cert :=
  (.good [1, 2, 3, 9] [0, 4, 5, 6, 7, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece19_ok : valid piece19 [(1,3), (5,7)] [(1,2), (1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece21 : Cert :=
  (.test 0 1 (.test 2 1 (.test 6 0 (.good [0, 3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 2 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 3 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 4 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 9 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 3 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 4 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 5 (.good [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 9 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 5 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 6 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.test 0 2 (.good [1, 3, 4, 5] [0, 2, 6, 8, 10]) (.test 0 5 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10]) (.test 0 6 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10]) (.test 0 7 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10]) (.test 0 8 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10]) (.test 0 9 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10]) (.test 0 10 (.good [1, 2, 3, 4] [0, 5, 6, 7, 8, 9, 10]) (.bad 0)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece21_ok : valid piece21 [(1,4), (5,7)] [(1,3), (1,2), (1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece22 : Cert :=
  (.test 1 5 (.test 4 0 (.good [1, 3, 5, 6] [0, 2, 4, 8, 10]) (.test 4 1 (.test 0 1 (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 3 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 4 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 5 (.good [3, 4, 5, 6] [0, 1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 9 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 10 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.bad 6))))))))) (.test 0 2 (.good [1, 3, 5] [0, 2, 6, 7, 8, 9, 10]) (.test 0 5 (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 3 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 4 (.good [3, 4, 6] [0, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [3, 5, 6] [0, 1, 2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 9 (.good [2, 3, 4, 6, 7, 9] [0, 1, 5, 8, 10]) (.test 6 10 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 5] [2, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.bad 6))))))))) (.test 0 6 (.good [1, 3, 5] [0, 2, 6, 7, 8, 9, 10]) (.test 0 7 (.good [1, 3, 5] [0, 2, 6, 7, 8, 9, 10]) (.test 0 8 (.good [1, 3, 5] [0, 2, 6, 7, 8, 9, 10]) (.test 0 9 (.good [1, 3, 5] [0, 2, 6, 7, 8, 9, 10]) (.test 0 10 (.good [1, 3, 5] [0, 2, 6, 7, 8, 9, 10]) (.bad 0))))))))) (.test 4 2 (.good [1, 3, 5, 6] [0, 2, 4, 8, 10]) (.test 4 6 (.good [1, 3, 5] [0, 2, 4, 6, 7, 8, 9, 10]) (.test 4 7 (.good [1, 3, 5] [0, 2, 4, 6, 7, 8, 9, 10]) (.test 4 8 (.good [1, 3, 5] [0, 2, 4, 6, 7, 8, 9, 10]) (.test 4 9 (.good [1, 3, 5] [0, 2, 4, 6, 7, 8, 9, 10]) (.test 4 10 (.good [1, 3, 5] [0, 2, 4, 6, 7, 8, 9, 10]) (.bad 4))))))))) (.test 1 6 (.good [1, 2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 1 9 (.good [1, 2, 3, 9] [0, 4, 5, 6, 7, 8, 10]) (.test 1 10 (.test 2 1 (.test 6 0 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [0, 3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 5 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 6 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 7 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 8 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 9 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 10 (.test 6 0 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 10 (.test 3 0 (.good [0, 3] [1, 2, 4, 5, 6, 7, 8, 9, 10]) (.test 3 2 (.good [2, 3, 7, 9] [0, 1, 4, 5, 6, 8, 10]) (.test 3 4 (.good [3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 3 5 (.good [3, 5] [1, 2, 6, 7, 8, 9, 10]) (.test 3 7 (.good [2, 3, 7, 9] [0, 1, 4, 5, 6, 8, 10]) (.test 3 8 (.test 7 0 (.good [0, 1, 3, 7] [2, 6, 8, 10]) (.test 7 1 (.good [0, 1, 3, 7] [2, 6, 8, 10]) (.test 7 2 (.test 10 1 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 3 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 7 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 8 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 9 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7] [0, 6, 8, 9, 10]) (.bad 0))))))))) (.test 10 5 (.test 4 0 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 4 1 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 4 2 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 4 6 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 7 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 8 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 9 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 10 (.good [1, 2, 3, 6, 7] [0, 4, 8, 9, 10]) (.bad 4))))))))) (.test 10 6 (.good [1, 2, 3, 5, 7] [6, 8, 9, 10]) (.test 10 7 (.good [3, 6, 7, 9, 10] [0, 1, 2, 4, 5, 8]) (.test 10 8 (.good [0, 1, 2, 3, 4, 7] [6, 8, 9, 10]) (.test 10 9 (.good [0, 1, 2, 3, 4, 7] [6, 8, 9, 10]) (.bad 10))))))))) (.test 7 3 (.good [0, 1, 3, 7] [2, 6, 8, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 3, 5, 6, 7] [2, 8, 10]) (.test 7 10 (.test 10 1 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 3 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 7 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 8 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 9 (.good [1, 3, 4, 10] [0, 2, 5, 6, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 5, 6, 7, 9] [0, 8, 10]) (.bad 0))))))))) (.test 10 5 (.test 4 0 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 4 1 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 4 2 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 4 6 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 7 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 8 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 9 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 10 (.good [1, 2, 3, 5, 6, 7, 9] [0, 4, 8, 10]) (.bad 4))))))))) (.test 10 6 (.good [1, 2, 3, 5, 7, 9] [6, 8, 10]) (.test 10 7 (.good [3, 6, 7, 10] [0, 1, 2, 4, 5, 8, 9]) (.test 10 8 (.good [1, 2, 3, 4, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 9, 10] [0, 1, 2, 4, 5, 7, 8]) (.bad 10))))))))) (.bad 7))))))))) (.test 3 9 (.good [2, 3, 7, 9] [0, 1, 4, 5, 6, 8, 10]) (.test 3 10 (.test 7 0 (.good [0, 1, 3, 7] [2, 6, 8, 10]) (.test 7 1 (.good [0, 1, 3, 7] [2, 6, 8, 10]) (.test 7 2 (.test 10 1 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 3 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 6, 7, 9] [0, 8, 10]) (.bad 0))))))))) (.test 10 5 (.test 4 0 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 1 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 2 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 6 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 7 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 8 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 9 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 10 (.good [1, 2, 3, 6, 7, 9] [0, 4, 8, 10]) (.bad 4))))))))) (.test 10 6 (.good [1, 2, 3, 7] [6, 8, 9, 10]) (.test 10 7 (.good [3, 7, 9, 10] [0, 1, 2, 4, 5, 6, 8]) (.test 10 8 (.good [0, 1, 2, 3, 7] [6, 8, 9, 10]) (.test 10 9 (.good [0, 1, 2, 3, 7] [6, 8, 9, 10]) (.bad 10))))))))) (.test 7 3 (.good [0, 1, 3, 7] [2, 6, 8, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 3, 5, 6, 7] [2, 8, 10]) (.test 7 10 (.test 10 1 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 3 (.good [1, 3, 10] [0, 2, 4, 5, 6, 7, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.test 4 0 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 4 1 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 2 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 6 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 7 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 8 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 9 (.good [3, 5, 10] [0, 1, 2, 4, 6, 7, 8, 9]) (.test 4 10 (.good [1, 2, 3, 6, 7, 9] [0, 4, 8, 10]) (.bad 4))))))))) (.test 10 6 (.good [1, 2, 3, 5, 7, 9] [6, 8, 10]) (.test 10 7 (.good [3, 7, 10] [0, 1, 2, 4, 5, 6, 8, 9]) (.test 10 8 (.good [0, 1, 2, 3, 4, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 9, 10] [0, 1, 2, 4, 5, 7, 8]) (.bad 10))))))))) (.bad 7))))))))) (.bad 3))))))))) (.bad 9))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [0, 1, 3, 10] [4, 5, 6, 7, 8, 9]) (.test 8 7 (.good [0, 1, 3, 10] [4, 5, 6, 7, 8, 9]) (.test 8 9 (.good [0, 1, 3, 10] [4, 5, 6, 7, 8, 9]) (.bad 8))))))))) (.bad 6))))))))) (.bad 2))))))))) (.bad 1)))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece22_ok : valid piece22 [(5,7)] [(1,4), (1,3), (1,2), (1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece20 : Cert :=
  .test 1 4 piece21 piece22

private theorem piece20_ok : valid piece20 [(5,7)] [(1,3), (1,2), (1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece21_ok,piece22_ok⟩

private def piece18 : Cert :=
  .test 1 3 piece19 piece20

private theorem piece18_ok : valid piece18 [(5,7)] [(1,2), (1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece19_ok,piece20_ok⟩

private def piece16 : Cert :=
  .test 1 2 piece17 piece18

private theorem piece16_ok : valid piece16 [(5,7)] [(1,0), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece17_ok,piece18_ok⟩

private def piece14 : Cert :=
  .test 1 0 piece15 piece16

private theorem piece14_ok : valid piece14 [(5,7)] [(5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece15_ok,piece16_ok⟩

private def piece24 : Cert :=
  (.good [1, 2, 3, 7, 9] [0, 4, 5, 6, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece24_ok : valid piece24 [(5,8)] [(5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece27 : Cert :=
  (.good [1, 2, 3, 7, 9] [0, 4, 6, 8, 10])

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece27_ok : valid piece27 [(4,0), (5,9)] [(5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece29 : Cert :=
  (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 1 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 3 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 4 (.test 0 1 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 2 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 5 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 6 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 8 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 9 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 10 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.bad 0))))))))) (.test 6 5 (.good [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 1 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.test 7 0 (.good [0, 1, 3, 4, 5, 7] [2, 6, 8, 9, 10]) (.test 7 1 (.good [0, 1, 3, 4, 5, 7] [2, 6, 8, 9, 10]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [0, 1, 3, 4, 5, 7] [2, 6, 8, 9, 10]) (.test 7 5 (.good [0, 1, 3, 4, 5, 7] [2, 6, 8, 9, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [2, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 3 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 6 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 7 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 8 (.good [1, 2, 3, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 9, 10] [0, 1, 2, 4, 5, 7, 8]) (.bad 10))))))))) (.bad 9))))))))) (.bad 7))))))))) (.bad 2))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 5, 7, 9] [6, 8]) (.test 8 7 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece29_ok : valid piece29 [(4,1), (5,9)] [(4,0), (5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece31 : Cert :=
  (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 1 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.good [0, 3, 6] [2, 4, 5, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.test 0 1 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 2 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 5 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 6 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 8 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 9 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 10 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.bad 0))))))))) (.test 6 5 (.good [3, 5, 6] [0, 1, 2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 1 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 7] [2, 5, 6, 8, 9, 10]) (.test 7 5 (.good [1, 3, 4, 5, 7] [2, 6, 8, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.test 7 0 (.good [0, 1, 3, 5, 7] [2, 4, 6, 8, 9, 10]) (.test 7 1 (.good [0, 1, 3, 5, 7] [2, 4, 6, 8, 9, 10]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 7] [2, 5, 6, 8, 9, 10]) (.test 7 5 (.good [1, 3, 5, 6, 7] [0, 2, 4, 8, 10]) (.test 7 6 (.good [1, 3, 5, 6, 7] [0, 2, 4, 8, 10]) (.test 7 10 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 4, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 4, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 4, 6, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 5, 6, 7, 9] [0, 2, 4, 8, 10]) (.test 9 7 (.good [1, 3, 5, 6, 7, 9] [0, 2, 4, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 3 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 6 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 7 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 8 (.good [1, 2, 3, 5, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 9, 10] [0, 1, 2, 4, 5, 7, 8]) (.bad 10))))))))) (.bad 9))))))))) (.bad 7))))))))) (.bad 2))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 5, 7, 9] [6, 8]) (.test 8 7 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6)))))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece31_ok : valid piece31 [(4,2), (5,9)] [(4,1), (4,0), (5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece32 : Cert :=
  (.test 4 6 (.good [1, 2, 3, 7, 9] [0, 4, 6, 8, 10]) (.test 4 7 (.test 1 0 (.test 2 1 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 5 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 6 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 7 (.good [0, 1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 8 (.good [0, 1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 9 (.good [0, 1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 10 (.good [0, 1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.test 1 2 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.test 1 3 (.good [1, 2, 3] [0, 4, 5, 6, 7, 8, 9, 10]) (.test 1 4 (.test 0 1 (.test 2 1 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [0, 3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [2, 3, 5, 6] [0, 1, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 5 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 6 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 7 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 8 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 9 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.test 2 10 (.good [1, 3, 4] [2, 5, 6, 7, 8, 9, 10]) (.bad 2))))))))) (.test 0 2 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 5 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 6 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 7 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 8 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 9 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.test 0 10 (.good [1, 3, 4] [0, 2, 5, 6, 7, 8, 9, 10]) (.bad 0))))))))) (.test 1 5 (.good [1, 2, 3, 5] [0, 4, 6, 7, 8, 9, 10]) (.test 1 6 (.good [1, 2, 3, 5, 6] [0, 4, 7, 8, 9, 10]) (.test 1 9 (.good [1, 2, 3, 9] [0, 4, 6, 7, 8, 10]) (.test 1 10 (.test 2 1 (.test 6 0 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [0, 3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.bad 6))))))))) (.test 2 4 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 5 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 6 (.good [0, 1, 3, 10] [2, 4, 5, 6, 8, 9]) (.test 2 7 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 8 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 9 (.good [0, 1, 3, 10] [2, 4, 5, 6, 7, 8, 9]) (.test 2 10 (.test 6 0 (.good [0, 3, 6] [1, 2, 4, 5, 7, 8, 9, 10]) (.test 6 2 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 3 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 4 (.good [3, 4, 6] [1, 2, 5, 7, 8, 9, 10]) (.test 6 5 (.good [0, 3, 5, 6] [1, 2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 7 0 (.good [0, 1, 3, 6, 7] [2, 8, 10]) (.test 7 1 (.good [0, 1, 3, 6, 7] [2, 8, 10]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 7] [2, 5, 6, 8, 9, 10]) (.test 7 5 (.good [1, 3, 5, 7] [2, 6, 8, 9, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.test 8 0 (.good [1, 2, 3, 10] [0, 4, 5, 6, 7, 8, 9]) (.test 8 1 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 9 0 (.good [0, 1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 1 (.good [0, 1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 3 (.good [0, 1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 4 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [1, 3, 4, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [0, 1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 7 (.good [0, 1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 10 3 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 5, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [1, 3, 5, 10] [0, 2, 4, 6, 7, 8, 9]) (.test 10 6 (.good [1, 2, 3, 4, 7, 9] [6, 8, 10]) (.test 10 7 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 8 (.good [0, 1, 2, 3, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 9, 10] [0, 1, 2, 4, 5, 7, 8]) (.bad 10))))))))) (.bad 9))))))))) (.test 8 4 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [0, 1, 3, 10] [4, 5, 6, 7, 8, 9]) (.test 8 7 (.good [0, 1, 3, 10] [4, 5, 6, 7, 8, 9]) (.test 8 9 (.good [0, 1, 3, 10] [4, 5, 6, 7, 8, 9]) (.bad 8))))))))) (.bad 7))))))))) (.bad 6))))))))) (.bad 2))))))))) (.bad 1))))))))) (.test 4 8 (.good [1, 2, 3, 7, 9] [0, 4, 6, 8, 10]) (.test 4 9 (.test 6 0 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 1 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8, 9, 10]) (.test 7 5 (.good [1, 3, 5, 7] [0, 2, 4, 6, 8, 9, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.good [0, 3, 6] [2, 4, 5, 7, 8, 9, 10]) (.bad 2))))))))) (.test 6 2 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 3 (.good [2, 3, 6] [0, 4, 5, 7, 8, 9, 10]) (.test 6 4 (.test 0 1 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 2 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 5 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 6 (.good [1, 2, 3, 4, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 8 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 9 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.test 0 10 (.good [3, 4, 6] [0, 1, 2, 5, 7, 8, 9, 10]) (.bad 0))))))))) (.test 6 5 (.good [3, 5, 6] [0, 1, 2, 4, 7, 8, 9, 10]) (.test 6 7 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 9 (.good [2, 3, 6, 7, 9] [0, 1, 4, 5, 8, 10]) (.test 6 10 (.test 8 0 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 1 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 3 (.test 2 1 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 4 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 5 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 6 (.test 7 0 (.good [0, 1, 3, 5, 7] [2, 6, 8, 10]) (.test 7 1 (.good [0, 1, 3, 5, 7] [2, 6, 8, 10]) (.test 7 2 (.good [1, 2, 3, 5, 6, 7] [0, 4, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 5, 6, 7] [0, 4, 8, 9, 10]) (.test 7 4 (.good [0, 1, 3, 4, 7] [2, 5, 6, 8, 9, 10]) (.test 7 5 (.good [1, 3, 5, 7] [0, 2, 4, 6, 8, 9, 10]) (.test 7 6 (.good [1, 2, 3, 5, 6, 7] [0, 4, 8, 9, 10]) (.test 7 10 (.good [0, 1, 3, 7, 10] [2, 4, 5, 6, 8, 9]) (.bad 7))))))))) (.test 2 7 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 8 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 9 (.good [0, 3, 6, 10] [1, 2, 4, 5, 7, 8, 9]) (.test 2 10 (.test 7 0 (.good [0, 1, 3, 7] [2, 4, 5, 6, 8, 9, 10]) (.test 7 1 (.good [0, 1, 3, 7] [2, 4, 5, 6, 8, 9, 10]) (.test 7 2 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 3 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 4 (.good [1, 3, 4, 7] [2, 5, 6, 8, 9, 10]) (.test 7 5 (.good [1, 3, 5, 7] [0, 2, 4, 6, 8, 9, 10]) (.test 7 6 (.good [1, 2, 3, 6, 7] [0, 4, 5, 8, 9, 10]) (.test 7 10 (.test 9 0 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 1 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 3 (.good [0, 1, 3, 7, 9] [2, 6, 8, 10]) (.test 9 4 (.good [0, 1, 3, 4, 7, 9] [2, 6, 8, 10]) (.test 9 5 (.good [0, 1, 3, 5, 7, 9] [2, 6, 8, 10]) (.test 9 6 (.good [1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 7 (.good [1, 3, 6, 7, 9] [2, 8, 10]) (.test 9 10 (.test 10 1 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 3 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 4 (.test 0 1 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 2 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 5 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 6 (.good [1, 2, 3, 4, 7, 9] [0, 6, 8, 10]) (.test 0 7 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 8 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 9 (.good [3, 4, 6, 10] [0, 1, 2, 5, 7, 8, 9]) (.test 0 10 (.good [1, 2, 3, 4, 7, 9] [0, 6, 8, 10]) (.bad 0))))))))) (.test 10 5 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 6 (.good [3, 5, 6, 10] [0, 1, 2, 4, 7, 8, 9]) (.test 10 7 (.good [1, 3, 7, 10] [0, 2, 4, 5, 6, 8, 9]) (.test 10 8 (.good [1, 2, 3, 7, 9] [6, 8, 10]) (.test 10 9 (.good [3, 6, 9, 10] [0, 1, 2, 4, 5, 7, 8]) (.bad 10))))))))) (.bad 9))))))))) (.bad 7))))))))) (.bad 2))))))))) (.test 8 4 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 5 (.good [2, 3, 6, 10] [0, 1, 4, 5, 7, 8, 9]) (.test 8 6 (.good [1, 2, 3, 7, 9] [6, 8]) (.test 8 7 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.test 8 9 (.good [0, 3, 6, 10] [1, 4, 5, 7, 8, 9]) (.bad 8))))))))) (.bad 6))))))))) (.test 4 10 (.good [1, 2, 3, 7, 9] [0, 4, 6, 8, 10]) (.bad 4))))))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece32_ok : valid piece32 [(5,9)] [(4,2), (4,1), (4,0), (5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece30 : Cert :=
  .test 4 2 piece31 piece32

private theorem piece30_ok : valid piece30 [(5,9)] [(4,1), (4,0), (5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece31_ok,piece32_ok⟩

private def piece28 : Cert :=
  .test 4 1 piece29 piece30

private theorem piece28_ok : valid piece28 [(5,9)] [(4,0), (5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece29_ok,piece30_ok⟩

private def piece26 : Cert :=
  .test 4 0 piece27 piece28

private theorem piece26_ok : valid piece26 [(5,9)] [(5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece27_ok,piece28_ok⟩

private def piece33 : Cert :=
  (.test 5 10 (.good [1, 2, 3, 7, 9] [0, 4, 5, 6, 8, 10]) (.bad 5))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 20000 in
private theorem piece33_ok : valid piece33 [] [(5,9), (5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  decide +kernel

private def piece25 : Cert :=
  .test 5 9 piece26 piece33

private theorem piece25_ok : valid piece25 [] [(5,8), (5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece26_ok,piece33_ok⟩

private def piece23 : Cert :=
  .test 5 8 piece24 piece25

private theorem piece23_ok : valid piece23 [] [(5,7), (5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece24_ok,piece25_ok⟩

private def piece13 : Cert :=
  .test 5 7 piece14 piece23

private theorem piece13_ok : valid piece13 [] [(5,6), (5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece14_ok,piece23_ok⟩

private def piece11 : Cert :=
  .test 5 6 piece12 piece13

private theorem piece11_ok : valid piece11 [] [(5,4), (5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece12_ok,piece13_ok⟩

private def piece9 : Cert :=
  .test 5 4 piece10 piece11

private theorem piece9_ok : valid piece9 [] [(5,2), (5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece10_ok,piece11_ok⟩

private def piece1 : Cert :=
  .test 5 2 piece2 piece9

private theorem piece1_ok : valid piece1 [] [(5,0)]=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece2_ok,piece9_ok⟩

private def cert : Cert :=
  .test 5 0 piece0 piece1

private theorem cert_ok : valid cert [] []=true := by
  exact Bool.and_eq_true_iff.mpr ⟨piece0_ok,piece1_ok⟩

theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M :=
  sound M hM cert [] [] (by simp) (by simp) cert_ok

end PEqualNP.Outside.L_lib_28806_aux

theorem PEqualNP.Outside.L_lib_28806 :
    let N : List (List ℕ) := [[3, 4], [7, 8], [0, 3], [1, 6], [3, 5], [1, 3], [1, 8], [8, 9], [2, 10], [2, 8], [0, 2]]
    ∀ M : List (List ℕ), M.length = 11 →
    (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_28806_aux.verified M hM
