import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26097_aux

open Finset

private def len (F : List (List ℕ)) (c : ℕ) := (F.getD c []).length
private def lit (F : List (List ℕ)) (c p : ℕ) := (F.getD c []).getD p 0
private def loc (F : List (List ℕ)) (c p : ℕ) := lit F c p / 2
private def rowVars (F : List (List ℕ)) (c : ℕ) : Finset ℕ := (range (len F c)).image (loc F c)
private def vars (F : List (List ℕ)) (S : Finset ℕ) := S.biUnion (rowVars F)
private def eval (F : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) : Bool :=
  A (loc F c p) != (lit F c p % 2 == 1)
private def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len F c ∧ ∃ q : ℕ, q < len F c ∧ eval F A c p ≠ eval F A c q
private def good (F : List (List ℕ)) (S : Finset ℕ) : Prop :=
  ∃ A : ℕ → Bool, ∀ c ∈ S, nae F A c
private def minimal (F : List (List ℕ)) (S : Finset ℕ) : Prop :=
  ¬good F S ∧ ∀ c ∈ S, ∃ A : ℕ → Bool, ∀ d ∈ S, d ≠ c → nae F A d
private def row (F : List (List ℕ)) (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ p ∈ range (len F c), w c p * (if lit F c p % 2 = 0 then (1 : ℤ) else -1) * y (loc F c p)

private theorem var_pos {F : List (List ℕ)} {c p : ℕ} (hp : p < len F c) :
    loc F c p ∈ rowVars F c := mem_image.mpr ⟨p,mem_range.mpr hp,rfl⟩

private theorem preserve {F : List (List ℕ)} {A B : ℕ → Bool} {c : ℕ}
    (hEq : ∀ v ∈ rowVars F c, A v = B v) (h : nae F A c) : nae F B c := by
  obtain ⟨p,hp,q,hq,hne⟩ := h
  exact ⟨p,hp,q,hq,by simpa only [eval,← hEq _ (var_pos hp),← hEq _ (var_pos hq)] using hne⟩

private theorem minimal_exists (F : List (List ℕ)) (R : Finset ℕ) (h : ¬good F R) :
    ∃ S ⊆ R, minimal F S := by
  classical
  induction e : R.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases ha : ∀ c ∈ R, good F (R.erase c)
    · refine ⟨R,Subset.rfl,h,fun c hc => ?_⟩
      obtain ⟨A,hA⟩ := ha c hc
      exact ⟨A,fun d hd hd' => hA d (mem_erase.mpr ⟨hd',hd⟩)⟩
    · push_neg at ha
      obtain ⟨c,hc,hbad⟩ := ha
      obtain ⟨S,hS,hM⟩ := ih (R.erase c).card (e ▸ card_erase_lt_of_mem hc) _ hbad rfl
      exact ⟨S,hS.trans (erase_subset _ _),hM⟩

private theorem flip_choice : ∀ x a b : Bool, ((!((x != b) != a)) != a) ≠ (x != b) :=
  by decide +kernel

private theorem tight (F : List (List ℕ)) (S : Finset ℕ) (hS : S ⊆ range F.length)
    (H : minimal F S) (hHall : ∀ T : Finset ℕ, T ⊆ range F.length → T.card ≤ (vars F T).card) :
    S.card = (vars F S).card := by
  classical
  have bound := hHall S hS
  by_contra hne
  have hlt : S.card < (vars F S).card := lt_of_le_of_ne bound hne
  let options (c : ↥S) := rowVars F c.val
  have hall (U : Finset ↥S) : U.card ≤ (U.biUnion options).card := by
    let U' := U.map ⟨Subtype.val,Subtype.val_injective⟩
    have hU : U' ⊆ S := fun c hc => by
      obtain ⟨x,_,rfl⟩ := mem_map.mp hc
      exact x.property
    have he : vars F U'=U.biUnion options := by
      ext v
      simp only [vars,mem_biUnion,U',mem_map,Function.Embedding.coeFn_mk,options]
      constructor
      · rintro ⟨j,⟨x,hx,rfl⟩,hj⟩
        exact ⟨x,hx,hj⟩
      · rintro ⟨x,hx,hv⟩
        exact ⟨x.val,⟨x,hx,rfl⟩,hv⟩
    simpa only [he,U',card_map] using hHall U' (hU.trans hS)
  obtain ⟨rep,repInj,repIn⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  have extend (U : Finset ↥S) (A : ℕ → Bool) :
      ∃ B : ℕ → Bool, (∀ v ∉ U.image rep, B v = A v) ∧ ∀ c ∈ U, nae F B c.val := by
    induction e : U.card using Nat.strong_induction_on generalizing U A with
    | ind n ih =>
      by_cases closed : ∀ d ∈ U, rowVars F d.val ⊆ U.image rep
      · have outside : ∃ c : ↥S, c ∉ U := by
          by_contra h
          push_neg at h
          have incl : vars F S ⊆ U.image rep := fun v hv => by
            obtain ⟨c,hc,hv⟩ := mem_biUnion.mp hv
            exact closed ⟨c,hc⟩ (h ⟨c,hc⟩) hv
          have hU : U.card ≤ S.card := by
            have hU' : U ⊆ S.attach := fun x _ => mem_attach _ _
            simpa only [card_attach] using card_le_card hU'
          exact (not_le_of_gt hlt) ((card_le_card incl).trans (card_image_le.trans hU))
        obtain ⟨c,hc⟩ := outside
        obtain ⟨D,hD⟩ := H.2 c.val c.property
        let B (v : ℕ) := if v ∈ U.image rep then D v else A v
        refine ⟨B,fun v hv => if_neg hv,fun d hd => ?_⟩
        apply preserve (A:=D)
        · intro v hv
          exact (if_pos (closed d hd hv)).symm
        · exact hD d.val d.property (fun h => hc (Subtype.ext h ▸ hd))
      · push_neg at closed
        obtain ⟨d,hd,hv⟩ := closed
        obtain ⟨v,hv,hFree⟩ := Finset.not_subset.mp hv
        let T := U.erase d
        have hLt : T.card < n := e ▸ card_erase_lt_of_mem hd
        obtain ⟨p,hp,hvp⟩ := mem_image.mp (repIn d)
        obtain ⟨q,hq,hvq⟩ := mem_image.mp hv
        let a := lit F d.val p % 2 == 1
        let b := lit F d.val q % 2 == 1
        let A' (w : ℕ) := if w = rep d then !((A v != b) != a) else A w
        obtain ⟨B,hB,hD⟩ := ih T.card hLt T A' rfl
        have hincl : T.image rep ⊆ U.image rep := image_subset_image (erase_subset _ _)
        have hn : rep d ∉ T.image rep := by
          rintro h
          obtain ⟨u,hu,he⟩ := mem_image.mp h
          exact (mem_erase.mp hu).1 (repInj he)
        have hvd : v ≠ rep d := fun h => hFree (h.symm ▸ mem_image_of_mem rep hd)
        refine ⟨B,fun w hw => ?_,fun u hu => ?_⟩
        · have hwr : w ≠ rep d := fun he => hw (he.symm ▸ mem_image_of_mem rep hd)
          exact (hB w (fun h => hw (hincl h))).trans (if_neg hwr)
        · by_cases e' : u = d
          · subst u
            refine ⟨p,mem_range.mp hp,q,mem_range.mp hq,?_⟩
            change (B (loc F d.val p) != a) ≠ (B (loc F d.val q) != b)
            rw [hvp,hvq,hB _ hn,hB _ (fun h => hFree (hincl h))]
            simpa only [A',if_pos rfl,if_neg hvd] using flip_choice (A v) a b
          · exact hD u (mem_erase.mpr ⟨e',hu⟩)
  obtain ⟨A,_,hA⟩ := extend S.attach (fun _ => false)
  exact H.1 ⟨A,fun c hc => hA ⟨c,hc⟩ (mem_attach _ _)⟩

private theorem opposite (T : Finset ℕ) (z : ℕ → ℤ) (hs : ∑ p ∈ T, z p = 0)
    {p : ℕ} (hp : p ∈ T) (hn : z p ≠ 0) :
    (∃ q ∈ T, 0 < z q) ∧ ∃ r ∈ T, z r < 0 := by
  constructor
  · by_contra h
    push_neg at h
    have hh := sum_pos' (s:=T) (f:=fun q => -z q)
      (fun q hq => by have := h q hq; omega) ⟨p,hp,by have := h p hp; omega⟩
    rw [sum_neg_distrib,hs] at hh
    omega
  · by_contra h
    push_neg at h
    have hh := sum_pos' (s:=T) (f:=z) h ⟨p,hp,by have := h p hp; omega⟩
    rw [hs] at hh
    omega

private theorem signed_bool (l : ℕ) (y : ℤ) (h : y ≠ 0) :
    ((decide (0 < y)) != (l % 2 == 1)) =
      decide (0 < (if l % 2 = 0 then (1 : ℤ) else -1) * y) := by
  rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with he | ho
  · simp [he]
  · by_cases hy : 0 < y
    · simp [ho,hy,show ¬ y < 0 by omega]
    · simp [ho,hy,show y < 0 by omega]

private theorem kernel_zero (F : List (List ℕ)) (S : Finset ℕ) (H : minimal F S)
    (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (hW : ∀ c ∈ S, ∀ p < len F c, 0 < w c p)
    (hR : ∀ c ∈ S, row F w y c = 0) :
    ∀ v ∈ vars F S, y v = 0 := by
  classical
  intro v hv
  by_contra hv'
  obtain ⟨c₀,hc₀,hv⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨B,hB⟩ := H.2 c₀ hc₀
  let A (x : ℕ) : Bool := if y x = 0 then B x else decide (0 < y x)
  apply H.1
  refine ⟨A,fun c hc => ?_⟩
  by_cases touched : ∃ p < len F c, y (loc F c p) ≠ 0
  · obtain ⟨p,hp,hp'⟩ := touched
    let sg (i : ℕ) : ℤ := if lit F c i % 2 = 0 then 1 else -1
    let z (i : ℕ) : ℤ := w c i * (sg i * y (loc F c i))
    have hSum : ∑ i ∈ range (len F c), z i = 0 := by
      simpa only [row,z,sg,mul_assoc] using hR c hc
    have sg_ne (i : ℕ) : sg i ≠ 0 := by unfold sg; split <;> decide
    have step {i : ℕ} (hi : i < len F c) (hi' : z i ≠ 0) : eval F A c i = decide (0 < z i) := by
      have hy : y (loc F c i) ≠ 0 := by
        intro E
        exact hi' (by simp [z,E])
      simp only [eval,A,if_neg hy]
      rw [signed_bool _ _ hy]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,z,sg,mul_pos_iff_of_pos_left (hW c hc i hi)]
    obtain ⟨⟨q,hq,hQ⟩,r,hr,hR'⟩ := opposite _ _ hSum (mem_range.mpr hp)
      (mul_ne_zero (ne_of_gt (hW c hc p hp)) (mul_ne_zero (sg_ne p) hp'))
    refine ⟨q,mem_range.mp hq,r,mem_range.mp hr,?_⟩
    rw [step (mem_range.mp hq) (ne_of_gt hQ),step (mem_range.mp hr) (ne_of_lt hR')]
    simp [hQ,show ¬0 < z r by omega]
  · have hne : c ≠ c₀ := by
      intro e
      subst c
      exact touched ⟨j,mem_range.mp hj,hv'⟩
    apply preserve (A:=B) _ (hB c hc hne)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hy : y (loc F c p) = 0 := by
      by_contra h
      exact touched ⟨p,mem_range.mp hp,h⟩
    simp only [A,if_pos hy]

private theorem eval_pm (F : List (List ℕ)) (A : ℕ → Bool) (c p : ℕ) :
    (if lit F c p % 2 = 0 then (1 : ℤ) else -1) * (if A (loc F c p) then (1 : ℤ) else -1) =
      (if eval F A c p then 1 else -1) := by
  rcases (show lit F c p % 2 = 0 ∨ lit F c p % 2 = 1 by omega) with h | h <;>
    cases e : A (loc F c p) <;> simp [eval,h,e]

private theorem model_kernel (F : List (List ℕ)) (S : Finset ℕ) (A : ℕ → Bool)
    (hA : ∀ c ∈ S, nae F A c) :
    ∃ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c ∈ S, ∀ p < len F c, 0 < w c p) ∧
      (∀ c ∈ S, row F w y c = 0) ∧ ∀ v, y v ≠ 0 := by
  let Pl (c : ℕ) := (range (len F c)).filter (fun p => eval F A c p = true)
  let Mi (c : ℕ) := (range (len F c)).filter (fun p => ¬eval F A c p = true)
  let w (c p : ℕ) : ℤ := if eval F A c p then (Mi c).card else (Pl c).card
  let y (v : ℕ) : ℤ := if A v then 1 else -1
  have buckets (c : ℕ) (hc : c ∈ S) : (Pl c).Nonempty ∧ (Mi c).Nonempty := by
    obtain ⟨p,hp,q,hq,ne⟩ := hA c hc
    cases h : eval F A c p <;> cases g : eval F A c q
    · exact False.elim (ne (h.trans g.symm))
    · exact ⟨⟨q,mem_filter.mpr ⟨mem_range.mpr hq,g⟩⟩,
        ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,by simp [h]⟩⟩⟩
    · exact ⟨⟨p,mem_filter.mpr ⟨mem_range.mpr hp,h⟩⟩,
        ⟨q,mem_filter.mpr ⟨mem_range.mpr hq,by simp [g]⟩⟩⟩
    · exact False.elim (ne (h.trans g.symm))
  refine ⟨w,y,?_,?_,fun v => by unfold y; split <;> decide⟩
  · intro c hc p _
    have hP := card_pos.mpr (buckets c hc).1
    have hM := card_pos.mpr (buckets c hc).2
    unfold w
    split <;> exact_mod_cast (by assumption : 0 < _)
  · intro c _
    have e (p : ℕ) : w c p * (if lit F c p % 2 = 0 then (1 : ℤ) else -1) * y (loc F c p) =
        w c p * (if eval F A c p then (1 : ℤ) else -1) := by
      rw [mul_assoc]
      congr 1
      exact eval_pm _ _ _ _
    simp only [row,e]
    rw [←sum_filter_add_sum_filter_not (range (len F c)) (fun p => eval F A c p = true)]
    change (∑ p ∈ Pl c, _) + (∑ p ∈ Mi c, _) = 0
    have Epos : (∑ p ∈ Pl c, w c p * (if eval F A c p then (1 : ℤ) else -1)) =
        ∑ _p ∈ Pl c, ((Mi c).card : ℤ) := by
      apply sum_congr rfl
      intro p hp
      have hp' := (mem_filter.mp hp).2
      simp [w,hp']
    have Eneg : (∑ p ∈ Mi c, w c p * (if eval F A c p then (1 : ℤ) else -1)) =
        ∑ _p ∈ Mi c, -((Pl c).card : ℤ) := by
      apply sum_congr rfl
      intro p hp
      have hp' := (mem_filter.mp hp).2
      simp [w,hp']
    rw [Epos,Eneg]
    simp only [sum_const,nsmul_eq_mul]
    ring

private theorem main (F : List (List ℕ))
    (hHall : ∀ T : Finset ℕ, T ⊆ range F.length → T.card ≤ (vars F T).card) :
    ¬good F (range F.length) ↔ ∃ S : Finset ℕ, S ⊆ range F.length ∧ S.Nonempty ∧
      S.card=(vars F S).card ∧
      ∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c ∈ S, ∀ p < len F c, 0 < w c p) →
        (∀ c ∈ S, row F w y c=0) → ∀ v ∈ vars F S, y v=0 := by
  constructor
  · intro bad
    obtain ⟨S,hS,hm⟩ := minimal_exists F _ bad
    have hn : S.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      exact hm.1 ⟨fun _ => false,by simp⟩
    exact ⟨S,hS,hn,tight F S hS hm hHall,kernel_zero F S hm⟩
  · rintro ⟨S,hS,hn,eq,hK⟩ ⟨A,hA⟩
    obtain ⟨w,y,hW,hRow,hY⟩ := model_kernel F S A (fun c hc => hA c (hS hc))
    have hv : (vars F S).Nonempty := card_pos.mp (eq ▸ card_pos.mpr hn)
    obtain ⟨v,hv⟩ := hv
    exact hY v (hK w y hW hRow v hv)

end PEqualNP.Outside.L_lib_26097_aux

theorem PEqualNP.Outside.L_lib_26097 :
    ∀ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let row : (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun w y c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  (∀ S : Finset ℕ, S ⊆ Finset.range m → S.card ≤ (vars S).card) →
  ((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ↔
   (∃ S : Finset ℕ, S ⊆ Finset.range m ∧ S.Nonempty ∧ S.card = (vars S).card ∧
      (∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c : ℕ, c ∈ S → ∀ p : ℕ, p < len c → 0 < w c p) →
         (∀ c : ℕ, c ∈ S → row w y c = 0) → ∀ v : ℕ, v ∈ vars S → y v = 0))) := by
  intro F
  dsimp only
  intro H
  have h := L_lib_26097_aux.main F H
  simp only [L_lib_26097_aux.good,Finset.mem_range] at h
  exact h
