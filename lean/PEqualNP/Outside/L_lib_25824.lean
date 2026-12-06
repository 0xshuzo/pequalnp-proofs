import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25824_aux

private def val (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l/2) != (l % 2 == 1)

private def good (A : ℕ → Bool) (L : List ℕ) : Prop :=
  ∃ a∈L,∃ b∈L,val A a ≠ val A b

private def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      val A ((F.getD c []).getD p 0) ≠ val A ((F.getD c []).getD q 0)

private theorem indexed (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :
    naeL F A c ↔ good A (F.getD c []) := by
  constructor
  · rintro ⟨p,hp,q,hq,e⟩
    exact ⟨_,by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _,_,
      by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _,e⟩
  · rintro ⟨x,hx,y,hy,ne⟩
    obtain ⟨i,he⟩ := List.mem_iff_get.mp hx
    obtain ⟨j,je⟩ := List.mem_iff_get.mp hy
    refine ⟨i.val,i.isLt,j.val,j.isLt,?_⟩
    rw [List.getD_eq_getElem _ _ i.isLt,List.getD_eq_getElem _ _ j.isLt]
    change val A ((F.getD c []).get i) ≠ val A ((F.getD c []).get j)
    rwa [he,je]

private theorem set_at (N : ℕ) (A : ℕ → Bool) (u : Bool) :
    val (Function.update A N u) (2*N)=u := by
  have h0 : (2*N)/2=N := by omega
  have h1 : (2*N) % 2=0 := by omega
  simp [val,h0,h1]

private theorem set_prev (N : ℕ) (A : ℕ → Bool) (u : Bool) :
    val (Function.update A N u) (2*N+1)= !u := by
  have h0 : (2*N+1)/2=N := by omega
  have h1 : (2*N+1) % 2=1 := by omega
  simp [val,h0,h1]

private theorem unchanged {A : ℕ → Bool} {N : ℕ} {u : Bool} {l : ℕ} (h : l/2<N) :
    val (Function.update A N u) l=val A l := by
  simp [val,Function.update_of_ne h.ne]

private theorem good_transport {A B : ℕ → Bool} {L : List ℕ}
    (h : ∀ l∈L,val B l=val A l) (s : good A L) : good B L := by
  obtain ⟨a,ha,b,hb,e⟩ := s
  exact ⟨a,ha,b,hb,by rwa [h _ ha,h _ hb]⟩

private theorem join_choices {Cl Cn : List (List ℕ)} {c N : ℕ} {X Y : List ℕ}
    (mem : ∀ l, l ∈ Cl.getD c [] ↔ l ∈ X ∨ l ∈ Y)
    (gx : X ≠ []) (gy : Y ≠ [])
    (xv : ∀ l∈X,l/2<N) (yv : ∀ l∈Y,l/2<N)
    {A : ℕ → Bool} (h : good A (Cl.getD c [])) :
    ∃ u : Bool, good (Function.update A N u) ((2*N)::X) ∧
      good (Function.update A N u) ((2*N+1)::Y) := by
  have xsome : ∃ x,x∈X := by
    cases X with
    | nil => exact (gx rfl).elim
    | cons x xs => exact ⟨x,by simp⟩
  have ysome : ∃ y,y∈Y := by
    cases Y with
    | nil => exact (gy rfl).elim
    | cons y ys => exact ⟨y,by simp⟩
  obtain ⟨x,hx⟩ := xsome
  obtain ⟨y,hy⟩ := ysome
  have left (u : Bool) (a : ℕ) (ha : a∈X) (e : u ≠ val A a) :
      good (Function.update A N u) ((2*N)::X) :=
    ⟨2*N,by simp,a,List.mem_cons_of_mem _ ha,by rwa [set_at,unchanged (xv _ ha)]⟩
  have right (u : Bool) (a : ℕ) (ha : a∈Y) (e : (!u) ≠ val A a) :
      good (Function.update A N u) ((2*N+1)::Y) :=
    ⟨2*N+1,by simp,a,List.mem_cons_of_mem _ ha,by rwa [set_prev,unchanged (yv _ ha)]⟩
  have diff : ∀ b : Bool,(!b)≠b := by decide
  by_cases ex : good A X
  · let u := val A y
    obtain ⟨a,ha,b,hb,hne⟩ := ex
    refine ⟨u,⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,?_⟩,right u y hy (diff _)⟩
    rwa [unchanged (xv _ ha),unchanged (xv _ hb)]
  · by_cases ey : good A Y
    · let u := !(val A x)
      obtain ⟨a,ha,b,hb,hne⟩ := ey
      refine ⟨u,left u x hx (diff _),a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,?_⟩
      rwa [unchanged (yv _ ha),unchanged (yv _ hb)]
    · have xe : ∀ a∈X,val A a=val A x := fun a ha => not_not.mp (fun ne => ex ⟨a,ha,x,hx,ne⟩)
      have ye : ∀ a∈Y,val A a=val A y := fun a ha => not_not.mp (fun ne => ey ⟨a,ha,y,hy,ne⟩)
      have ne : val A x ≠ val A y := by
        intro eq
        obtain ⟨a,aa,b,bb,e⟩ := h
        have same (l : ℕ) (hl : l ∈ Cl.getD c []) : val A l=val A x := by
          rcases (mem l).mp hl with p|p
          · exact xe _ p
          · exact (ye _ p).trans eq.symm
        exact e ((same _ aa).trans (same _ bb).symm)
      have e : val A y= !(val A x) := by
        cases hX : val A x <;> cases hY : val A y <;> simp_all
      let u := !(val A x)
      refine ⟨u,left u x hx (diff _),right u y hy ?_⟩
      rw [e]
      exact diff _

private theorem combine {Cl : List (List ℕ)} {c N : ℕ} {X Y : List ℕ}
    (mem : ∀ l,l ∈ Cl.getD c [] ↔ l ∈ X ∨ l ∈ Y) {A : ℕ → Bool}
    (gx : good A ((2*N)::X)) (gy : good A ((2*N+1)::Y)) : good A (Cl.getD c []) := by
  by_contra h
  have equal (a b : ℕ) (ha : a∈X∨a∈Y) (hb : b∈X∨b∈Y) : val A a=val A b :=
    not_not.mp (fun e => h ⟨a,(mem a).mpr ha,b,(mem b).mpr hb,e⟩)
  have F (l : ℕ) (L : List ℕ) (g : good A (l::L)) (sub : ∀ x∈L,x∈X∨x∈Y) :
      ∃ x∈L,val A x ≠ val A l := by
    obtain ⟨a,ha,b,hb,e⟩ := g
    rw [List.mem_cons] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact (e rfl).elim
    · exact ⟨b,hb,e.symm⟩
    · exact ⟨a,ha,e⟩
    · exact (e (equal _ _ (sub _ ha) (sub _ hb))).elim
  obtain ⟨a,ha,e⟩ := F _ _ gx (fun _ => Or.inl)
  obtain ⟨b,hb,ne⟩ := F _ _ gy (fun _ => Or.inr)
  have z : val A (2*N+1)= !(val A (2*N)) := by
    have p : (2*N+1)/2=N := by omega
    have q : (2*N+1) % 2=1 := by omega
    have r : (2*N)/2=N := by omega
    have s : (2*N) % 2=0 := by omega
    simp [val,p,q,r,s]
  rw [← equal a b (Or.inl ha) (Or.inr hb),z] at ne
  cases ha' : val A a <;> cases hb' : val A (2*N) <;> simp_all

private theorem surgery (Cl Cn : List (List ℕ)) (c N : ℕ) (X Y : List ℕ)
    (hc : c<Cl.length)
    (small : ∀ d<Cl.length,∀ p<(Cl.getD d []).length,(Cl.getD d []).getD p 0/2<N)
    (hx : X ≠ []) (hy : Y ≠ [])
    (mem : ∀ l,l∈Cl.getD c [] ↔ l∈X∨l∈Y)
    (hn : Cn.length=Cl.length+1)
    (same : ∀ d<Cl.length,d≠c → Cn.getD d []=Cl.getD d [])
    (hC : Cn.getD c []=(2*N)::X) (hl : Cn.getD Cl.length []=(2*N+1)::Y)
    (bad : ¬∃ A : ℕ → Bool,∀ d<Cl.length,naeL Cl A d)
    (minimal : ∀ d<Cl.length,∃ A : ℕ → Bool,∀ j<Cl.length,j≠d → naeL Cl A j) :
    (¬∃ A : ℕ → Bool,∀ d<Cn.length,naeL Cn A d) ∧
    (∀ d<Cn.length,∃ A : ℕ → Bool,∀ j<Cn.length,j≠d → naeL Cn A j) := by
  have smaller (d : ℕ) (hd : d<Cl.length) (l : ℕ) (hm : l∈Cl.getD d []) : l/2<N := by
    obtain ⟨i,e⟩ := List.mem_iff_get.mp hm
    have H := small d hd i.val i.isLt
    rw [List.getD_eq_getElem _ _ i.isLt] at H
    change (Cl.getD d []).get i/2<N at H
    rwa [e] at H
  obtain ⟨x,hxm⟩ : ∃ x,x∈X := by cases X <;> simp_all
  obtain ⟨y,hym⟩ : ∃ y,y∈Y := by cases Y <;> simp_all
  have xv : ∀ l∈X,l/2<N := fun l hm => smaller c hc l ((mem l).mpr (Or.inl hm))
  have yv : ∀ l∈Y,l/2<N := fun l hm => smaller c hc l ((mem l).mpr (Or.inr hm))
  have diff : ∀ b : Bool,(!b)≠b := by decide
  have reindex (A : ℕ → Bool) (u : Bool) (d : ℕ) (hd : d<Cl.length) (dc : d≠c)
      (h : naeL Cl A d) : naeL Cn (Function.update A N u) d := by
    apply (indexed _ _ _).mpr
    rw [same _ hd dc]
    exact good_transport (fun l hl => unchanged (smaller _ hd _ hl)) ((indexed _ _ _).mp h)
  have b₀ : c<Cn.length := by omega
  have b₁ : Cl.length<Cn.length := by omega
  refine ⟨?_,?_⟩
  · rintro ⟨A,hA⟩
    have u := (indexed Cn A c).mp (hA c b₀)
    have v := (indexed Cn A Cl.length).mp (hA Cl.length b₁)
    rw [hC] at u
    rw [hl] at v
    apply bad
    refine ⟨A,fun d hd => (indexed _ _ _).mpr ?_⟩
    by_cases q : d=c
    · subst d
      exact combine mem u v
    · have H := (indexed _ _ _).mp (hA d (by omega))
      rwa [same _ hd q] at H
  · intro d hd
    by_cases dc : d=c
    · subst d
      obtain ⟨A,hA⟩ := minimal c hc
      let u := val A y
      refine ⟨Function.update A N u,fun j hj jc => ?_⟩
      by_cases jl : j=Cl.length
      · subst j
        apply (indexed _ _ _).mpr
        rw [hl]
        refine ⟨2*N+1,by simp,y,List.mem_cons_of_mem _ hym,?_⟩
        rw [set_prev,unchanged (yv _ hym)]
        exact diff _
      · exact reindex A u j (by omega) jc (hA j (by omega) jc)
    · by_cases dl : d=Cl.length
      · subst d
        obtain ⟨A,hA⟩ := minimal c hc
        let u := !(val A x)
        refine ⟨Function.update A N u,fun j hj je => ?_⟩
        by_cases jc : j=c
        · subst j
          apply (indexed _ _ _).mpr
          rw [hC]
          refine ⟨2*N,by simp,x,List.mem_cons_of_mem _ hxm,?_⟩
          rw [set_at,unchanged (xv _ hxm)]
          exact diff _
        · exact reindex A u j (by omega) jc (hA j (by omega) jc)
      · obtain ⟨A,hA⟩ := minimal d (by omega)
        obtain ⟨u,gx,gy⟩ := join_choices (Cn:=Cn) mem hx hy xv yv ((indexed _ _ _).mp (hA c hc (Ne.symm dc)))
        refine ⟨Function.update A N u,fun j hj je => ?_⟩
        by_cases jc : j=c
        · subst j
          apply (indexed _ _ _).mpr
          rwa [hC]
        · by_cases jl : j=Cl.length
          · subst j
            apply (indexed _ _ _).mpr
            rwa [hl]
          · exact reindex A u j (by omega) jc (hA j (by omega) je)

end PEqualNP.Outside.L_lib_25824_aux

theorem PEqualNP.Outside.L_lib_25824 :
    ∀ (Cl Cn : List (List ℕ)) (c N : ℕ) (X Y : List ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  c < Cl.length →
  (∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N) →
  X ≠ [] → Y ≠ [] →
  (∀ l : ℕ, ((l ∈ Cl.getD c []) ↔ (l ∈ X ∨ l ∈ Y))) →
  Cn.length = Cl.length + 1 →
  (∀ d : ℕ, d < Cl.length → d ≠ c → Cn.getD d [] = Cl.getD d []) →
  Cn.getD c [] = (2 * N) :: X →
  Cn.getD Cl.length [] = (2 * N + 1) :: Y →
  bad Cl → minl Cl →
  (bad Cn ∧ minl Cn) := by
  intro Cl Cn c N X Y naeL bad minl hc hs hx hy e hn same hC hl badCl minCl
  exact L_lib_25824_aux.surgery Cl Cn c N X Y hc hs hx hy e hn same hC hl badCl minCl
