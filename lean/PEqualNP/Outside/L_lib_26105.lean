import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26105_aux

private def truth (A : ℕ → Bool) (l : ℕ) : Bool := A (l/2) != (l%2==1)

private def nae (A : ℕ → Bool) (L : List ℕ) : Prop :=
  ∃ l∈L, ∃ s∈L, truth A l≠truth A s

private theorem indexed (A : ℕ → Bool) (L : List ℕ) :
    nae A L ↔ ∃ p : ℕ, p < L.length ∧ ∃ q : ℕ, q < L.length ∧
      (A (L.getD p 0 / 2) != (L.getD p 0 % 2 == 1)) ≠
      (A (L.getD q 0 / 2) != (L.getD q 0 % 2 == 1)) := by
  constructor
  · rintro ⟨l,hl,s,hs,hn⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.1 hl
    obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.1 hs
    refine ⟨p,hp,q,hq,?_⟩
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq]
    exact hn
  · rintro ⟨p,hp,q,hq,hn⟩
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] at hn
    exact ⟨L[p],List.getElem_mem hp,L[q],List.getElem_mem hq,hn⟩

private def flipLit (l : ℕ) : ℕ := 2*(l/2)+(1-l%2)

private theorem truth_flip (A : ℕ → Bool) (l : ℕ) : truth A (flipLit l)= !truth A l := by
  have hq : flipLit l / 2 = l/2 := by unfold flipLit; omega
  have hr : flipLit l % 2=1-l%2 := by unfold flipLit; omega
  unfold truth
  rw [hq,hr]
  have h : l % 2=0 ∨ l % 2=1 := by omega
  rcases h with h|h <;> cases (A (l/2)) <;> simp [h]

private def rest (x : ℕ) (C : List ℕ) : List ℕ := C.filter (fun l => l/2 ≠ x)
private def res (x : ℕ) (C D : List ℕ) : List ℕ :=
  rest x C ++ (rest x D).map (fun l =>
    if (2*x∈C ↔ 2*x∈D) then flipLit l else l)

private def neg (x : ℕ) (C : List ℕ) : Bool := decide (2*x ∉ C)

private def Forces (A : ℕ → Bool) (x : ℕ) (C : List ℕ) (b : Bool) : Prop :=
  ∀ l∈rest x C, truth A l = (b != neg x C)

private theorem owns (C : List ℕ) (x : ℕ)
    (h : C.count (2*x)+C.count (2*x+1)=1) :
    ∃ t∈C, t/2=x ∧ (t%2==1)=neg x C ∧ ∀ l∈C, l/2=x → l=t := by
  have hb : (C.count (2*x)=1 ∧ C.count (2*x+1)=0) ∨
    (C.count (2*x)=0 ∧ C.count (2*x+1)=1) := by omega
  rcases hb with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · have hp : 2*x∈C := List.count_pos_iff.1 (by omega)
    have hn : (2*x+1)∉C := by intro hh; have := List.count_pos_iff.2 hh; omega
    refine ⟨2*x,hp,by omega,by simp [neg,hp],fun l hl he => ?_⟩
    have h : l=2*x ∨ l=2*x+1 := by omega
    exact h.resolve_right (fun he => hn (he ▸ hl))
  · have hp : 2*x+1∈C := List.count_pos_iff.1 (by omega)
    have hn : (2*x)∉C := by intro hh; have := List.count_pos_iff.2 hh; omega
    refine ⟨2*x+1,hp,by omega,by simp [neg,hn],fun l hl he => ?_⟩
    have h : l=2*x ∨ l=2*x+1 := by omega
    exact h.resolve_left (fun he => hn (he ▸ hl))

private theorem failed_iff (A : ℕ → Bool) (x : ℕ) (C : List ℕ) (b : Bool)
    (h : C.count (2*x)+C.count (2*x+1)=1) :
    (¬ nae (Function.update A x b) C) ↔ Forces A x C b := by
  obtain ⟨t,ht,hx,hs,huniq⟩ := owns C x h
  let B := Function.update A x b
  have hT : truth B t=(b != neg x C) := by simp [truth,B,hx,hs]
  have hrest (l : ℕ) (hl : l∈rest x C) : truth B l=truth A l := by
    have hh := (List.mem_filter.1 hl).2
    have hne : l/2≠x := of_decide_eq_true hh
    simp [truth,B,Function.update_of_ne hne]
  constructor
  · intro hNA l hl
    rw [←hrest l hl,←hT]
    by_contra hn
    exact hNA ⟨l,(List.mem_filter.1 hl).1,t,ht,hn⟩
  · intro hf
    have he (l : ℕ) (hl : l∈C) : truth B l=truth B t := by
      by_cases h : l/2=x
      · rw [huniq l hl h]
      · have hL : l∈rest x C := List.mem_filter.2 ⟨hl,decide_eq_true h⟩
        rw [hrest l hL,hT,hf l hL]
    rintro ⟨l,hl,s,hs,hn⟩
    exact hn ((he l hl).trans (he s hs).symm)

private theorem equal_neg (x : ℕ) (C D : List ℕ) :
    (2*x∈C ↔ 2*x∈D) ↔ neg x C=neg x D := by
  have hc : neg x C=true ↔ 2*x∉C := Iff.of_eq decide_eq_true_eq
  have hd : neg x D=true ↔ 2*x∉D := Iff.of_eq decide_eq_true_eq
  rw [show neg x C=neg x D ↔ (neg x C=true ↔ neg x D=true) from Bool.eq_iff_iff,hc,hd]
  exact ⟨not_congr,fun h => by simpa only [not_not] using not_congr h⟩

private theorem swap_bool (b c d : Bool) :
    (if c=d then !(b != c) else (b != c)) = ((!b) != d) := by
  cases b <;> cases c <;> cases d <;> decide

private theorem res_failed (A : ℕ → Bool) (x : ℕ) (C D : List ℕ) :
    (¬ nae A (res x C D)) ↔ ∃ b : Bool, Forces A x C b ∧ Forces A x D (!b) := by
  let f (l : ℕ) := if (2*x∈C ↔ 2*x∈D) then flipLit l else l
  have hT (l : ℕ) (b : Bool) : truth A (f l)=(b != neg x C) ↔ truth A l=((!b) != neg x D) := by
    have h := swap_bool b (neg x C) (neg x D)
    by_cases he : (2*x∈C ↔ 2*x∈D)
    · have hh := (equal_neg x C D).1 he
      rw [if_pos hh] at h
      dsimp only [f]
      rw [if_pos he,truth_flip,←h]
      cases truth A l <;> cases (b != neg x C) <;> decide
    · have hh := fun hf => he ((equal_neg x C D).2 hf)
      rw [if_neg hh] at h
      simp [f,he,←h]
  have hmono : (¬ nae A (res x C D)) ↔ ∃ a : Bool, ∀ l∈res x C D, truth A l=a := by
    constructor
    · intro h
      cases he : res x C D with
      | nil => refine ⟨false,fun l hl => ?_⟩; simp [he] at hl
      | cons l ls =>
        refine ⟨truth A l,fun y hy => ?_⟩
        by_contra hn
        exact h ⟨y,by simpa only [he] using hy,l,by simp [he],hn⟩
    · rintro ⟨a,ha⟩ ⟨l,hl,s,hs,hn⟩
      exact hn ((ha _ hl).trans (ha _ hs).symm)
  rw [hmono]
  constructor
  · rintro ⟨a,ha⟩
    let b := a != neg x C
    have hb : (b != neg x C)=a := by
      dsimp [b]
      cases a <;> cases neg x C <;> decide
    refine ⟨b,fun l hl => ?_,fun l hl => (hT l b).1 ?_⟩
    · rw [hb]
      exact ha l (List.mem_append.2 (Or.inl hl))
    · rw [hb]
      exact ha (f l) (List.mem_append.2 (Or.inr (List.mem_map_of_mem hl)))
  · rintro ⟨b,hC,hD⟩
    refine ⟨b != neg x C,fun l hl => ?_⟩
    rcases List.mem_append.1 hl with h|h
    · exact hC l h
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.1 h
      exact (hT s b).2 (hD s hs)

private theorem elimination (Cs : List (List ℕ)) (x : ℕ) (A : ℕ → Bool)
    (h : ∀ C∈Cs, C.count (2*x)+C.count (2*x+1)=1) :
    (∃ b : Bool, ∀ C∈Cs, nae (Function.update A x b) C) ↔
    ∀ C∈Cs, ∀ D∈Cs, nae A (res x C D) := by
  classical
  constructor
  · rintro ⟨b,hb⟩ C hC D hD
    by_contra hn
    obtain ⟨t,hc,hd⟩ := (res_failed A x C D).1 hn
    cases t <;> cases b
    · exact ((failed_iff A x C false (h C hC)).2 hc) (hb C hC)
    · exact ((failed_iff A x D true (h D hD)).2 hd) (hb D hD)
    · exact ((failed_iff A x D false (h D hD)).2 hd) (hb D hD)
    · exact ((failed_iff A x C true (h C hC)).2 hc) (hb C hC)
  · intro ha
    by_contra hn
    have he (b : Bool) : ∃ C∈Cs, ¬ nae (Function.update A x b) C := by
      by_contra hh
      apply hn
      exact ⟨b,fun C hC => Classical.byContradiction (fun hn => hh ⟨C,hC,hn⟩)⟩
    obtain ⟨C,hC,hc⟩ := he false
    obtain ⟨D,hD,hd⟩ := he true
    apply ((res_failed A x C D).2 ⟨false,?_ ,?_⟩) (ha C hC D hD)
    · exact (failed_iff A x C false (h C hC)).1 hc
    · exact (failed_iff A x D true (h D hD)).1 hd

end PEqualNP.Outside.L_lib_26105_aux

theorem PEqualNP.Outside.L_lib_26105 :
    ∀ (Cs : List (List ℕ)) (x : ℕ) (A : ℕ → Bool),
  let naeC : (ℕ → Bool) → List ℕ → Prop := fun A C =>
    ∃ p : ℕ, p < C.length ∧ ∃ q : ℕ, q < C.length ∧
      (A (C.getD p 0 / 2) != (C.getD p 0 % 2 == 1)) ≠ (A (C.getD q 0 / 2) != (C.getD q 0 % 2 == 1))
  let rs : List ℕ → List ℕ → List ℕ := fun C D =>
    (C.filter (fun l => l / 2 ≠ x)) ++
    ((D.filter (fun l => l / 2 ≠ x)).map (fun l => if ((2 * x ∈ C) ↔ (2 * x ∈ D)) then 2 * (l / 2) + (1 - l % 2) else l))
  (∀ C : List ℕ, C ∈ Cs → C.count (2 * x) + C.count (2 * x + 1) = 1) →
  ((∃ b : Bool, ∀ C : List ℕ, C ∈ Cs → naeC (Function.update A x b) C) ↔
   (∀ C : List ℕ, C ∈ Cs → ∀ D : List ℕ, D ∈ Cs → naeC A (rs C D))) := by
  intro Cs x A naeC rs h
  have he (B : ℕ → Bool) (L : List ℕ) : L_lib_26105_aux.nae B L ↔ naeC B L :=
    L_lib_26105_aux.indexed B L
  exact (exists_congr (fun b => forall_congr' (fun C => imp_congr_right
    (fun _ => (he _ _).symm)))).trans ((L_lib_26105_aux.elimination Cs x A h).trans
      (forall_congr' (fun C => imp_congr_right (fun _ => forall_congr' (fun D =>
        imp_congr_right (fun _ => he _ _))))))
