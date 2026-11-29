import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}
theorem partial_exits (hG : sem_Gr G) (hS : Strict n D) (hC : sem_Comp n G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J H : Finset (Fin n))
    (A : Fin n → Finset (Fin n))
    (incl : H ⊆ T) (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ (∃ a ∈ T, G i a) ∧ ∀ f ∈ H, ∃ a ∈ A f, G i a)
    (hA : ∀ f ∈ H, (∀ a ∈ A f, ∀ b ∈ A f, ¬ G a b) ∧ T.erase f ⊆ A f ∧ ∃ a ∈ A f, G f a) :
    J.card + H.card ≤ (exitArcs n D (carrierT n D T)).card := by
  classical
  obtain ⟨hsub, hcard⟩ := k4_exits_ge hpos T J (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.1⟩)
  have hex : ∀ f ∈ H, ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧
      f ∈ supp n D (src D e) ∧ f ∉ supp n D (n + e.1) ∧ Disjoint (supp n D (src D e)) (A f) := by
    intro f hf
    obtain ⟨j, s, h1, h2, h4, h5, h6⟩ := sem_exposure hG hS hC (A f) (hA f hf).1 f (hA f hf).2.2
    exact ⟨(j, s), h1, h2, h4, h5, h6⟩
  choose! w hw using hex
  have hinj : Set.InjOn w H := by
    intro f hf g hg hfg
    by_contra hne
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2 (hfg ▸ (hw g hg).2.2.1)
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => hne h.symm, incl hg⟩))
  have hdis : Disjoint (J.image pos) (H.image w) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he2
    obtain ⟨a, ha, hia⟩ := (hJ i hi).2.2 f hf
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2
      (hfe ▸ (hpos.1 i (hJ i hi).1).2.2.1 a hia) ha
  have hsub2 : H.image w ⊆ exitArcs n D (carrierT n D T) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h4, h5, h6⟩ := hw f hf
    refine k4_mem_exit.2 ⟨h1, ⟨f, Finset.mem_inter.2 ⟨h4, incl hf⟩⟩, ?_⟩
    rintro ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hgs : g ∈ supp n D (src D (w f)) := sem_supp_and_sub hS h1 h2 (w f).2 hg.1
    exact Finset.disjoint_left.1 h6 hgs
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hg.1), hg.2⟩))
  have := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_image_of_injOn hinj] at this
  exact this


end PEqualNP.Outside.L_meta_971_aux
namespace Merge9800
open PEqualNP.Outside.L_meta_971_aux
variable {n : ℕ} {D : Dag}

theorem step (hS : Strict n D) {P : Finset (Fin n)} {x : Fin n} (hx : x∉P)
    {w : ℕ} (xw : x∈supp n D w) (pw : (supp n D w ∩ P).Nonempty) :
    (merges n D (carrierT n D P)).card < (merges n D (carrierT n D (insert x P))).card := by
  classical
  let mixed (v : ℕ) := x∈supp n D v ∧ (supp n D v ∩ P).Nonempty
  have existsMixed : ∃v,mixed v := ⟨w,xw,pw⟩
  have spec := Nat.find_spec existsMixed
  have minimal : ∀ v, v < Nat.find existsMixed → ¬mixed v := fun v hv => Nat.find_min existsMixed hv
  generalize Nat.find existsMixed = q at spec minimal
  obtain ⟨qx,qp⟩ := spec
  have qbound := sem_supp_lt qx
  have qlarge : n≤q := by
    by_contra! h
    have hinput : supp n D q = {⟨q,h⟩} := supp_input D ⟨q,h⟩
    obtain ⟨p,hp⟩ := qp
    obtain ⟨pm,pp⟩ := Finset.mem_inter.mp hp
    rw [hinput,Finset.mem_singleton] at pm qx
    exact hx ((qx.trans pm.symm).symm ▸ pp)
  obtain ⟨j,rfl⟩ : ∃j,q=n+j := ⟨q-n,by omega⟩
  have hj : j<D.length := by omega
  obtain ⟨al,bl,-⟩ := hS j hj
  obtain ⟨y,hy⟩ := qp
  obtain ⟨qy,yp⟩ := Finset.mem_inter.mp hy
  have lift {v : ℕ} (hv : v∈carrierT n D P) : v∈carrierT n D (insert x P) := by
    obtain ⟨a,ha⟩ := k4_mem_carrier.mp hv
    obtain ⟨am,ap⟩ := Finset.mem_inter.mp ha
    exact k4_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr ⟨am,Finset.mem_insert_of_mem ap⟩⟩
  have sub : merges n D (carrierT n D P) ⊆ merges n D (carrierT n D (insert x P)) := by
    intro k hk
    obtain ⟨hr,out,oa,ob⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hr,lift out,lift oa,lift ob⟩
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eqm
  have consume (a b : ℕ) (ha : a<n+j) (hb : b<n+j)
      (xa : x∈supp n D a) (yb : y∈supp n D b) :
      a∈carrierT n D (insert x P) ∧ b∈carrierT n D (insert x P) ∧ a∉carrierT n D P := by
    exact ⟨k4_mem_carrier.mpr ⟨x,Finset.mem_inter.mpr ⟨xa,Finset.mem_insert_self _ _⟩⟩,
      k4_mem_carrier.mpr ⟨y,Finset.mem_inter.mpr ⟨yb,Finset.mem_insert_of_mem yp⟩⟩,
      fun hp => minimal a ha ⟨xa,k4_mem_carrier.mp hp⟩⟩
  have out : n+j ∈ carrierT n D (insert x P) := k4_mem_carrier.mpr
    ⟨x,Finset.mem_inter.mpr ⟨qx,Finset.mem_insert_self _ _⟩⟩
  have joined (aa : opA D j∈carrierT n D (insert x P)) (bb : opB D j∈carrierT n D (insert x P)) :
      opA D j∈carrierT n D P ∧ opB D j∈carrierT n D P := by
    have hk : j∈merges n D (carrierT n D (insert x P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,out,aa,bb⟩
    rw [←eqm] at hk
    exact (Finset.mem_filter.mp hk).2.2
  cases ht : tag D j
  · rw [sem_supp_or hS hj ht,Finset.mem_union] at qx qy
    rcases qx with xa|xb <;> rcases qy with ya|yb
    · exact minimal _ al ⟨xa,y,Finset.mem_inter.mpr ⟨ya,yp⟩⟩
    · obtain ⟨a,b,na⟩ := consume _ _ al bl xa yb
      exact na (joined a b).1
    · obtain ⟨b,a,nb⟩ := consume _ _ bl al xb ya
      exact nb (joined a b).2
    · exact minimal _ bl ⟨xb,y,Finset.mem_inter.mpr ⟨yb,yp⟩⟩
  · rw [sem_supp_and hS hj ht,Finset.mem_inter] at qx qy
    exact minimal _ al ⟨qx.1,y,Finset.mem_inter.mpr ⟨qy.1,yp⟩⟩

theorem support_price (hS : Strict n D) (P : Finset (Fin n)) (w : ℕ) (h : P ⊆ supp n D w) :
    P.card ≤ (merges n D (carrierT n D P)).card+1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have sub : P ⊆ supp n D w := fun v hv => h (Finset.mem_insert_of_mem hv)
    by_cases ne : P.Nonempty
    · obtain ⟨y,hy⟩ := ne
      have more := step hS hx (h (Finset.mem_insert_self _ _)) ⟨y,Finset.mem_inter.mpr ⟨sub hy,hy⟩⟩
      have prev := ih sub
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty]
end Merge9800

namespace PEqualNP.Outside.L_meta_9792.GeneralPanel
open PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {G : Fin n → Fin n → Prop} [DecidableRel G]
def nbr (G : Fin n → Fin n → Prop) [DecidableRel G] (v : (Fin n)) := Finset.univ.filter fun i => G v i

def Data (G : Fin n → Fin n → Prop) (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) : Prop :=
  H ⊆ T ∧ (∀i∈Z,i∉U → (∃a∈T,G i a) ∧ ∀ f∈H,∃a∈A f,G i a) ∧
  ∀ f∈H, (∀ a∈A f,∀ b∈A f,¬G a b) ∧ T.erase f ⊆ A f ∧ ∃ a∈A f,G f a
inductive Good (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) : Finset (Fin n) → Prop where
 | done (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card ≤ k+H.card) : Good G k Z
 | pivot (Z T U H : Finset (Fin n)) (A : (Fin n) → Finset (Fin n)) (z : (Fin n)) (data : Data G Z T U H A)
     (price : U.card+2*T.card+1 ≤ k+H.card+(nbr G z ∩ T).card)
     (child : Good G k (Z.erase z)) : Good G k Z

theorem merges_mono {D : Dag} {T P : Finset (Fin n)} (h : P ⊆ T) :
    merges n D (carrierT n D P) ⊆ merges n D (carrierT n D T) := by
  have lift {w : ℕ} (hw : w∈carrierT n D P) : w∈carrierT n D T := by
    obtain ⟨v,hv⟩ := k4_mem_carrier.mp hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact k4_mem_carrier.mpr ⟨v,Finset.mem_inter.mpr ⟨a,h b⟩⟩
  intro j hj
  obtain ⟨hr,out,a,b⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hr,lift out,lift a,lift b⟩

theorem charge {D : Dag} (hG : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    {Z T U H : Finset (Fin n)} {A : (Fin n) → Finset (Fin n)} (inc : ineligSet n D ⊆ Z) (dat : Data G Z T U H A) :
    2*n-1+Bzero n D+H.card+(merges n D (carrierT n D T)).card ≤ D.length+U.card+2*T.card := by
  classical
  let I := ineligSet n D
  let E := eligSet n D
  have total : I.card+E.card=n := by
    simpa [I,ineligSet,E] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
  obtain ⟨pos,hp⟩ := k4_assigned hG live sem
  obtain ⟨b,hb⟩ := sem_exists_pureBranch hG live.1 sem
  have bal := k4_budget hG live sem b hb T
  change _+_+E.card≤_ at bal
  have ex := partial_exits hG live.1 sem hp T (I \ U) H A dat.1 (by
    intro i hi
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact ⟨hi,dat.2.1 i (inc hi) hu⟩) dat.2.2
  have ij : I ⊆ (I \ U) ∪ U := by
    intro i hi
    by_cases hu : i∈U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hu⟩)
  have si := (Finset.card_le_card ij).trans (Finset.card_union_le _ _)
  have raw := surplus_identity live
  have plus := totalSurplus_split n D
  have starts := (live.1 0 (List.length_pos_iff.mpr live.2.2)).1
  have positive : 0 < n := by omega
  omega

theorem panelBound {k : ℕ} {Z : Finset (Fin n)} {D : Dag} (hG : sem_Gr G) (live : StrictLive n D)
    (sem : sem_Comp n G D) (inc : ineligSet n D ⊆ Z) (valid : Good G k Z) : 2*n-1+Bzero n D≤D.length+k := by
  classical
  induction valid with
  | done Z T U H A dat price =>
    have c := charge hG live sem inc dat
    omega
  | pivot Z T U H A z dat price child ih =>
    by_cases hz : z∈ineligSet n D
    · have c := charge hG live sem inc dat
      obtain ⟨pos,hp⟩ := k4_assigned hG live sem
      have prop : nbr G z ∩ T ⊆ supp n D (src D (pos z)) := by
        intro a ha
        exact (hp.1 z hz).2.2.1 a (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have m := Merge9800.support_price live.1 (nbr G z ∩ T) (src D (pos z)) prop
      have incl := Finset.card_le_card (merges_mono (D:=D) (Finset.inter_subset_right : nbr G z ∩ T ⊆ T))
      omega
    · exact ih (fun i hi => Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi),inc hi⟩)

def mask (G : Fin n → Fin n → Prop) [DecidableRel G] (T : Finset (Fin n)) (i : Fin n) :=
  T.filter (G i)
def masks (G : Fin n → Fin n → Prop) [DecidableRel G] (T J : Finset (Fin n)) :=
  (J.image (mask G T)).filter (fun s=>2≤s.card)
def produced (n : Nat) (D : Dag) (T : Finset (Fin n)) :=
  (merges n D (carrierT n D T)).image (fun j=>supp n D (n+j) ∩ T)
theorem witnessMask {D : Dag} (strict : Strict n D)
    (B T : Finset (Fin n)) (sub : T ⊆ B) (i : Fin n) (w : Nat)
    (exactAt : ∀ a∈B,(a∈supp n D w ↔ G i a)) (large : 2 ≤ (mask G T i).card) :
    mask G T i ∈ produced n D T := by
  have eq : supp n D w ∩ T = mask G T i := by
    ext a
    simp only [Finset.mem_inter, mask, Finset.mem_filter]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨k,(exactAt a (sub k)).mp h⟩
    · rintro ⟨k,h⟩
      exact ⟨(exactAt a (sub k)).mpr h,k⟩
  obtain ⟨j,hj,hv⟩ := k4_mask_gate strict T w (eq.symm ▸ large)
  exact Finset.mem_image.mpr ⟨j,hj,hv.trans eq⟩
theorem maskZero {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (zero : Bzero n D=0) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card := by
  classical
  have cover : masks G T J ⊆ produced n D T := by
    intro m mem
    obtain ⟨pair,large⟩ := Finset.mem_filter.mp mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp pair
    obtain ⟨j,s,-,-,-,eq⟩ := sem_exact_nbhd graph live.1 sem B stable
      (sem_noempty_chain_out graph live sem zero (inc hi))
    exact witnessMask live.1 B T sub i _ eq large
  exact (Finset.card_le_card cover).trans Finset.card_image_le

theorem maskOne {D : Dag} (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (one : Bzero n D ≤ 1) (B T J : Finset (Fin n)) (stable : ∀ a∈B,∀ b∈B,¬G a b)
    (sub : T ⊆ B) (inc : J ⊆ ineligSet n D) (allNeighbors : ∀ i∈J,∀ a,G i a → a∈B) :
    (masks G T J).card ≤ (merges n D (carrierT n D T)).card+1 := by
  classical
  have cover : ∀ a ∈ masks G T J,∀ b ∈ masks G T J,a ≠ b →
      a ∈ produced n D T ∨ b ∈ produced n D T := by
    intro a ha b hb neq
    obtain ⟨ia,la⟩ := Finset.mem_filter.mp ha
    obtain ⟨ib,lb⟩ := Finset.mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ia
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ib
    have ki : k≠i := fun e => neq (congrArg (mask G T) e.symm)
    obtain ⟨v,kv,off⟩ := graph.2.2.1 _ _ ki
    rcases sem_shared_empty graph live sem one B stable (inc hi) (inc hk)
      ⟨v,allNeighbors k hk v kv,kv,off⟩ with ⟨j,s,-,-,-,eq⟩|⟨j,s,-,-,-,eq⟩
    · exact Or.inl (witnessMask live.1 B T sub i _ eq la)
    · exact Or.inr (witnessMask live.1 B T sub k _ eq lb)
  obtain ⟨Z,-,count,pr⟩ := sem_all_but_one (masks G T J) (fun m=>m∈produced n D T) cover
  have l : Z.card ≤ (produced n D T).card := Finset.card_le_card pr
  have h : (produced n D T).card ≤ (merges n D (carrierT n D T)).card := Finset.card_image_le
  omega


namespace Geo
abbrev V := Fin 24
def neighbors : Array Nat := #[10518528, 4259840, 8527872, 286720, 573440, 1155072, 2310144, 4620288, 9240576, 1703936, 3407872, 6823936, 13647872, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357]
def adj (u v : V) := neighbors[u.val]!.testBit v.val = true
instance (u v : V) : Decidable (adj u v) := by unfold adj; infer_instance

namespace Ex8191d0
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11,12})
def t : Finset V := ({13,14,17,18,19,20})
def u : Finset V := ({0,1})
def h : Finset V := (∅)
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex8191d0

namespace Ex4261405d0
def z : Finset V := ({0,2,3,4,9,10,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({0,10,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261405d0

namespace Ex4261404d0
def z : Finset V := ({2,3,4,9,10,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({10,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261404d0

namespace Ex4261396d0
def z : Finset V := ({2,4,9,10,16,22})
def t : Finset V := ({17,19})
def u : Finset V := ({10,16,22})
def h : Finset V := ({17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=17 then ({0,1,6,7,10,12,13,19}) else if f.val=19 then ({0,1,5,8,10,11,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261396d0

namespace Ex4260892d0
def z : Finset V := ({2,3,4,10,16,22})
def t : Finset V := ({13,14})
def u : Finset V := ({10,16,22})
def h : Finset V := ({13,14})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,8,10,11,14,17}) else if f.val=14 then ({1,6,8,9,10,12,13,15}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260892d0

namespace Ex4261401d0
def z : Finset V := ({0,3,4,9,10,16,22})
def t : Finset V := ({14,18,19,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({14,18,19,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({0,1,2,6,18,19,20}) else if f.val=18 then ({0,1,2,7,14,19,20}) else if f.val=19 then ({0,1,2,11,14,18,20}) else if f.val=20 then ({0,1,2,5,14,18,19}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261401d0

namespace Ex4261385d0
def z : Finset V := ({0,3,9,10,16,22})
def t : Finset V := ({18,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({18,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=18 then ({0,1,4,6,7,8,13,20}) else if f.val=20 then ({0,1,4,5,11,12,17,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261385d0

namespace Ex4260377d0
def z : Finset V := ({0,3,4,9,16,22})
def t : Finset V := ({14,15})
def u : Finset V := ({9,16,22})
def h : Finset V := ({14,15})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({1,6,8,9,10,12,13,15}) else if f.val=15 then ({1,2,5,7,8,9,14,21}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260377d0

namespace Ex4261397d0
def z : Finset V := ({0,2,4,9,10,16,22})
def t : Finset V := ({15,19,20,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({15,19,20,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=15 then ({1,2,3,7,19,20,21}) else if f.val=19 then ({1,2,3,8,15,20,21}) else if f.val=20 then ({1,2,3,12,15,19,21}) else if f.val=21 then ({1,2,3,6,15,19,20}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261397d0

namespace Ex4260885d0
def z : Finset V := ({0,2,4,10,16,22})
def t : Finset V := ({15,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({15,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=15 then ({1,2,5,7,8,9,14,21}) else if f.val=21 then ({1,2,6,9,11,12,15,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260885d0

namespace Ex4261389d0
def z : Finset V := ({0,2,3,9,10,16,22})
def t : Finset V := ({13,17,18,20})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,17,18,20})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,4,11,17,18,20}) else if f.val=17 then ({0,1,4,6,13,18,20}) else if f.val=18 then ({0,1,4,8,13,17,20}) else if f.val=20 then ({0,1,4,12,13,17,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4261389d0

namespace Ex4260365d0
def z : Finset V := ({0,2,3,9,16,22})
def t : Finset V := ({13,17})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,17})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,8,10,11,14,17}) else if f.val=17 then ({0,1,6,7,10,12,13,19}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 43+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 43 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260365d0

namespace Ex4260893d0
def z : Finset V := ({0,2,3,4,10,16,22})
def t : Finset V := ({14,15,18,21})
def u : Finset V := ({2,16,22})
def h : Finset V := ({14,15,18,21})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=14 then ({1,2,9,12,15,18,21}) else if f.val=15 then ({1,2,5,9,14,18,21}) else if f.val=18 then ({1,2,8,9,14,15,21}) else if f.val=21 then ({1,2,9,11,14,15,18}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260893d0

namespace Ex4260381d0
def z : Finset V := ({0,2,3,4,9,16,22})
def t : Finset V := ({13,14,17,19})
def u : Finset V := ({0,16,22})
def h : Finset V := ({13,14,17,19})
def shore : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def exposure (f : V) : Finset V := if f.val=13 then ({0,1,5,10,14,17,19}) else if f.val=14 then ({0,1,10,12,13,17,19}) else if f.val=17 then ({0,1,7,10,13,14,19}) else if f.val=19 then ({0,1,8,10,13,14,17}) else ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 44+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 44 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4260381d0

namespace Ex16769024d0
def z : Finset V := ({13,14,15,16,17,18,19,20,21,22,23})
def t : Finset V := ({5,6,7,8,11,12})
def u : Finset V := (∅)
def h : Finset V := (∅)
def shore : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11,12})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 46+u.card+2*t.card+0 ≤ 47+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 24 D) (correct : sem_Comp 24 adj D)
    (b : Bzero 24 D =0) (exactZ : ineligSet 24 D=z) : 46 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 24 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex16769024d0
end Geo

namespace Residual
abbrev V := Fin 20
def neighbors : Array Nat := #[659456, 270336, 540672, 36864, 77824, 155648, 282624, 565248, 114688, 196608, 425984, 851968, 89, 178, 356, 1416, 2832, 1569, 3138, 2181]
def adj (u v : V) := neighbors[u.val]!.testBit v.val = true
instance (u v : V) : Decidable (adj u v) := by unfold adj; infer_instance

namespace Ex4095d0
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11})
def t : Finset V := ({12,13,15,16,17,18})
def u : Finset V := ({2})
def h : Finset V := (∅)
def shore : Finset V := ({12,13,14,15,16,17,18,19})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 37+u.card+2*t.card+0 ≤ 39+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 20 D) (correct : sem_Comp 20 adj D)
    (b : Bzero 20 D =0) (exactZ : ineligSet 20 D=z) : 37 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 20 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4095d0
end Residual

namespace Ag3
abbrev V := Fin 21
def neighbors : Array Nat := #[1589248, 1085440, 77824, 155648, 282624, 565248, 114688, 1245184, 425984, 851968, 659456, 1318912, 1046, 2092, 89, 354, 708, 1416, 2832, 1569, 2179]
def adj (u v : V) := neighbors[u.val]!.testBit v.val = true
instance (u v : V) : Decidable (adj u v) := by unfold adj; infer_instance

namespace Ex4095d1
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11})
def t : Finset V := ({12,13,15,16,17,18})
def u : Finset V := ({0})
def h : Finset V := (∅)
def shore : Finset V := ({12,13,14,15,16,17,18,19,20})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 38+u.card+2*t.card+1 ≤ 41+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 21 D) (correct : sem_Comp 21 adj D)
    (b : Bzero 21 D ≤ 1) (exactZ : ineligSet 21 D=z) : 38 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 21 D ⊆ z from (by rw [exactZ])) dataOK
  have allN : ∀ v∈z,∀ a,adj v a → a∈shore := by decide +kernel
  have p := maskOne hg live correct b shore t z stable sub (by rw [exactZ]) allN
  have num := nums
  omega
end Ex4095d1

namespace Ex2047d0
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10})
def t : Finset V := ({12,14,15,16,17,19})
def u : Finset V := (∅)
def h : Finset V := (∅)
def shore : Finset V := ({12,13,14,15,16,17,18,19,20})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 40+u.card+2*t.card+0 ≤ 41+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 21 D) (correct : sem_Comp 21 adj D)
    (b : Bzero 21 D =0) (exactZ : ineligSet 21 D=z) : 40 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 21 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex2047d0

namespace Ex2093056d0
def z : Finset V := ({12,13,14,15,16,17,18,19,20})
def t : Finset V := ({0,2,4,5,7,8})
def u : Finset V := (∅)
def h : Finset V := (∅)
def shore : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 38+u.card+2*t.card+0 ≤ 41+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 21 D) (correct : sem_Comp 21 adj D)
    (b : Bzero 21 D =0) (exactZ : ineligSet 21 D=z) : 38 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 21 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex2093056d0

namespace Ex4095d0
def z : Finset V := ({0,1,2,3,4,5,6,7,8,9,10,11})
def t : Finset V := ({12,13,15,16,17,18})
def u : Finset V := ({0})
def h : Finset V := (∅)
def shore : Finset V := ({12,13,14,15,16,17,18,19,20})
def exposure (f : V) : Finset V := ∅
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem dataOK : Data adj z t u h exposure := by
  unfold Data
  decide +kernel
theorem stable : ∀ a ∈ shore,∀ b ∈ shore,¬adj a b := by decide +kernel
theorem sub : t ⊆ shore := by decide +kernel
theorem nums : 39+u.card+2*t.card+0 ≤ 41+h.card+(masks adj t z).card := by decide +kernel
theorem floor {D : Dag} (hg : sem_Gr adj) (live : StrictLive 21 D) (correct : sem_Comp 21 adj D)
    (b : Bzero 21 D =0) (exactZ : ineligSet 21 D=z) : 39 ≤ D.length := by
  have c := charge hg live correct (show ineligSet 21 D ⊆ z from (by rw [exactZ])) dataOK
  have p := maskZero hg live correct b shore t z stable sub (by rw [exactZ])
  have num := nums
  omega
end Ex4095d0
end Ag3
end PEqualNP.Outside.L_meta_9792.GeneralPanel
