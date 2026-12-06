import Mathlib
import PEqualNP.Defs

-- Double negation of the checked local L-lib-26056 proof by nr8.

namespace PEqualNP.Outside.L_lib_26128_aux

open PEqualNP.UniformTemplate


private theorem fold_bit (p : ℕ → Bool) (s : List ℕ) (x j : ℕ) :
    ((s.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) x).testBit j) =
      (x.testBit j || (s.contains j && p j)) := by
  induction s generalizing x with
  | nil => simp
  | cons t s ih =>
    have hbit : (1 <<< t).testBit j=decide (t=j) := by rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases ht : t=j
    · subst t
      cases h : p j <;> simp [List.foldl_cons,ih,h,hbit]
    · have hj : (j==t)=false := beq_eq_false_iff_ne.mpr (Ne.symm ht)
      cases h : p t <;> simp only [List.foldl_cons,ih,h,Bool.false_eq_true,if_false,if_true,
        Nat.testBit_or,hbit,ht,decide_false,Bool.or_false,List.contains_cons,hj,Bool.false_or]

private theorem mask_bit (N : ℕ) (p : ℕ → Bool) (j : ℕ) :
    (maskOf N p).testBit j=(decide (j<N) && p j) := by
  rw [maskOf,fold_bit]
  simp

private def catalog : List (List ℕ) := [[0,2],[1,2],[0,4],[1,4],[0,6],[1,6],[0,8],[1,8],[2,4],[3,4],[2,6],[3,6],[2,8],[3,8],[4,6],[5,6],[4,8],[5,8],[6,8],[7,8],[0,2,4],[1,2,4],[0,3,4],[1,3,4],[0,2,6],[1,2,6],[0,3,6],[1,3,6],[0,2,8],[1,2,8],[0,3,8],[1,3,8],[0,4,6],[1,4,6],[0,5,6],[1,5,6],[0,4,8],[1,4,8],[0,5,8],[1,5,8],[0,6,8],[1,6,8],[0,7,8],[1,7,8],[2,4,6],[3,4,6],[2,5,6],[3,5,6],[2,4,8],[3,4,8],[2,5,8],[3,5,8],[2,6,8],[3,6,8],[2,7,8],[3,7,8],[4,6,8],[5,6,8],[4,7,8],[5,7,8]]

private def masks : List ℕ := [21845,43690,13107,52428,3855,61680,255,65280,39321,26214,42405,23130,43605,21930,50115,15420,52275,13260,61455,4080,4369,34952,8738,17476,1285,41120,2570,20560,85,43520,170,21760,771,49344,3084,12336,51,52224,204,13056,15,61440,240,3840,33153,16962,9252,6168,34833,17442,8772,4488,40965,20490,2640,1440,49155,12300,3120,960]

private def shapeMasks : List ℕ := [3,3,5,5,9,9,17,17,6,6,10,10,18,18,12,12,20,20,24,24,7,7,7,7,11,11,11,11,19,19,19,19,13,13,13,13,21,21,21,21,25,25,25,25,14,14,14,14,22,22,22,22,26,26,26,26,28,28,28,28]

private def proto : List (List (List ℕ) × List (List ℕ)) := [([[0,2,4],[0,3,4],[0,3,6],[1,2,8],[1,3,6],[1,7,8],[2,5,8],[5,7,8]],[[10,2,14],[0,3,4],[12,3,6],[11,2,8],[13,3,6],[1,7,8],[2,15,8],[5,7,8]]),
  ([[0,2,4],[0,3,4],[0,3,6],[1,2,8],[1,7,8],[2,5,8],[3,4,6],[5,7,8]],[[10,2,14],[0,3,4],[10,13,6],[11,2,8],[1,7,8],[12,15,8],[3,14,6],[5,7,8]]),
  ([[0,2,4],[0,3,4],[0,3,6],[1,3,8],[1,6,8],[3,4,6],[3,5,8],[5,6,8]],[[0,12,4],[10,13,4],[0,13,14],[11,13,8],[1,14,8],[3,4,6],[3,5,8],[5,6,8]]),
  ([[0,2,4],[0,3,4],[0,7,8],[1,2,6],[1,3,8],[1,7,8],[2,5,6],[3,5,8]],[[10,14,4],[12,15,4],[0,7,8],[11,14,6],[13,15,8],[1,7,8],[2,5,6],[3,5,8]]),
  ([[0,2,4],[0,3,4],[1,2,6],[1,3,6],[2,5,8],[2,7,8],[3,5,8],[3,7,8]],[[10,12,4],[0,13,4],[11,12,6],[1,13,6],[14,5,8],[2,7,8],[15,5,8],[3,7,8]]),
  ([[0,2,4],[0,3,6],[0,5,6],[1,2,8],[1,4,8],[2,7,8],[3,5,8],[4,7,8]],[[0,12,4],[0,13,6],[10,5,14],[11,2,8],[1,4,8],[2,15,8],[3,5,8],[4,7,8]])]

private def projections : List (List ℕ) := [[0,1,2,3,4,0,0,2],[0,1,2,3,4,0,1,2],[0,1,2,3,4,0,1,3],[0,1,2,3,4,0,0,1],[0,1,2,3,4,0,1,1],[0,1,2,3,4,0,1,3]]

private def table : List (ℕ × ℕ) := [
  (13248903512064,286636),
  (14018977726464,282636),
  (181155279142912,358819),
  (216057290686464,363811),
  (717053389438976,19283),
  (1279832211062784,19443),
  (2300736680493056,44283),
  (2335364883677184,44443),
  (2823734973956096,359619),
  (3028604913975296,379656),
  (3386530912534528,364611),
  (3555857112498176,378856),
  (9148806475022336,383816),
  (9150994769248256,91816),
  (9150996908343296,58433),
  (9153170161795072,183434),
  (9155360595116032,58432),
  (9607678641831936,119089),
  (10276344920276992,19090),
  (10276347059372032,353573),
  (11259737938067456,384616),
  (11261799396540416,96616),
  (11261799522369536,59425),
  (11267984275275776,184426),
  (11270045859577856,59424),
  (11332133780979712,23090),
  (11332133906808832,354533),
  (11402519705026560,144089),
  (11472854089465856,95656),
  (11472854215294976,54465),
  (12527869856055296,90856),
  (12527871995150336,53473),
  (18054814161174528,366816),
  (18054816300269568,166434),
  (18722655805898752,119090),
  (19180164312203264,19089),
  (19180166451298304,188077),
  (20266252615286784,363843),
  (20306339096952832,144090),
  (21427327700303872,353859),
  (21429518133624832,178474),
  (21431689247981568,365856),
  (21431691387076608,165474),
  (21433881820397568,78475),
  (27026831182921728,83435),
  (30401533016276992,53472),
  (36170360383602688,364643),
  (36600732053405696,371616),
  (36600732179234816,171426),
  (36671066437844992,319089),
  (36671066563674112,189069),
  (36741452361891840,148090),
  (36803540534951936,354659),
  (36805602119254016,179466),
  (36811786746331136,370656),
  (36811786872160256,170466),
  (36813848456462336,79467),
  (38325135652945920,123090),
  (45044981480554496,84427),
  (45249851420573696,54464),
  (54043505977196544,19411),
  (54043764681867264,44411),
  (54254304450576384,285676),
  (54747054778351616,19091),
  (56330738069405696,44091),
  (57420895421988864,277676),
  (144256478710071296,388808),
  (144258127948152832,92808),
  (144258677699772416,63233),
  (144260876622364672,188234),
  (144263075612065792,63232),
  (144821075754090496,19058),
  (144821625505710080,353381),
  (145313656325799936,119057),
  (146367025136009216,389608),
  (146369189266849792,97608),
  (146369223622393856,64225),
  (146375819081547776,189226),
  (146378017567932416,64224),
  (146404373504720896,23058),
  (146404407860264960,354341),
  (146509926688096256,144057),
  (146545110925967360,148056),
  (146545145281511424,54305),
  (147072874494033920,144056),
  (147073424245653504,53313),
  (153122424512053248,144408),
  (153122559803523072,19218),
  (153122680532369408,119217),
  (153122939404812288,148408),
  (153122947860529152,23218),
  (153122973730996224,144217),
  (153122982186713088,148216),
  (153123109022466048,144216),
  (153263676891070464,64065),
  (153263685346787328,359141),
  (153263719672971264,59105),
  (153268074803363840,132157),
  (153268083359744000,136157),
  (153270273793064960,182185),
  (155374224323641344,63073),
  (155374359615111168,358181),
  (155374908834054144,58113),
  (155383018269179904,132189),
  (155383155171262464,136189),
  (155385216755564544,182153),
  (162140616131608576,157923),
  (164381423511273472,188074),
  (164383621997658112,127357),
  (164392415943196672,61154),
  (164418806302638080,135357),
  (173388622698905600,63072),
  (173390821185290240,177385),
  (173397382288900096,152771),
  (173397416644444160,60386),
  (173399615130828800,186152),
  (180151132997287936,157763),
  (180285273581551616,189066),
  (180287472571252736,127389),
  (180291870483546112,61186),
  (180850421450932224,135389),
  (189292471762550784,64064),
  (189294670752251904,177353),
  (189296319923224576,152931),
  (189296869674844160,60354),
  (189299068664545280,185352),
  (288305146202423296,367808),
  (288305695954042880,167234),
  (288868094008360960,19057),
  (288868643759980544,183117),
  (289501412269752320,119058),
  (290482880542408704,358883),
  (290556944942366720,144058),
  (291116044587630592,353891),
  (291118243577331712,178314),
  (291119892748304384,19056),
  (291120442499923968,165314),
  (291122641489625088,78315),
  (297248587839963136,282923),
  (299490079730040832,183114),
  (299492141314342912,126557),
  (299500387651551232,57154),
  (299562492878651392,130557),
  (306244794595672064,19408),
  (306244929887141888,19217),
  (306245085109944320,119218),
  (306245343814615040,144218),
  (306245479106084864,19216),
  (308496594407260160,167074),
  (308496729698729984,178317),
  (308497278917672960,166114),
  (317504478105305088,83115),
  (333338940332310528,277931),
  (333339490083930112,52354),
  (432350515285721088,88235),
  (435163062909009920,53312),
  (443605250626027520,58112),
  (443607312210329600,176585),
  (443613496837406720,151779),
  (443613496963235840,55586),
  (443615558547537920,182152),
  (452611765303246848,88075),
  (468940059988459520,276779),
  (468940060114288640,51586),
  (477384309415608320,177352),
  (576601810841632768,359683),
  (577595449046728704,372608),
  (577595483402272768,172226),
  (577630633284599808,319057),
  (577630667640143872,184109),
  (577736186467975168,148058),
  (577762611115851776,354691),
  (577764809602236416,179306),
  (577771370705846272,23056),
  (577771405061390336,170306),
  (577773603547774976,79307),
  (578791719140589568,123058),
  (585474825656467456,282763),
  (585609009022631936,184106),
  (585611199455952896,126589),
  (585615563142725632,57186),
  (586736824484888576,130589),
  (604610451150471168,277771),
  (604610485506015232,52386),
  (612489825444954112,23408),
  (612489833900670976,319217),
  (612489859771138048,148218),
  (612489868226854912,23216),
  (612490118475808768,123218),
  (612630562931212288,172066),
  (612630571386929152,179309),
  (612630605713113088,171106),
  (621637803894112256,84107),
  (720584771571286016,89227),
  (720754097771249664,54304),
  (729723922220580864,59104),
  (729726112653901824,176553),
  (729728283768258560,151939),
  (729728285907353600,55554),
  (729730476340674560,180552),
  (738627756653281280,276939),
  (738627758792376320,51554),
  (747599773675028480,176552),
  (756745476129161216,89067),
  (864691438903885824,19219),
  (864691697608556544,44219),
  (864867737519783936,280716),
  (865957766526664704,19059),
  (867013299199279104,44059),
  (867505921181351936,276716)]


private def full : ℕ := 65535
private def mk (c : ℕ) : ℕ := masks.getD c 0
private def vm (c : ℕ) : ℕ := shapeMasks.getD c 0
private def diff (a b : ℕ) : ℕ := a &&& (full ^^^ b)
private def neZero (n : ℕ) : Bool := n != 0

private theorem full_bit (p : Fin 16) : full.testBit p.val=true := by
  revert p
  decide +kernel

private theorem diff_test (a b : ℕ) (p : Fin 16) :
    (diff a b).testBit p.val = (a.testBit p.val && !b.testBit p.val) := by
  simp [diff,Nat.testBit_and,Nat.testBit_xor,full_bit]

private theorem neZero_of_test {a : ℕ} {p : ℕ} (h : a.testBit p=true) : neZero a=true := by
  have hne : a≠0 := fun hz => by simp [hz] at h
  simpa [neZero] using hne

private def choices (h : ℕ → Bool) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | x::xs =>
    if h x then (x,xs)::choices h xs else (choices h xs).map (fun (y,t) => (y,x::t))

private theorem choice_find (h : ℕ → Bool) (R : List ℕ) (S : Finset ℕ)
    (hS : ∀ z∈S,z∈R) (hne : ∃ z∈S,h z=true) :
    ∃ c∈S, ∃ tail, (c,tail)∈choices h R ∧ ∀ x∈S.erase c,x∈tail := by
  induction R generalizing S with
  | nil =>
    obtain ⟨z,hz,_⟩ := hne
    exact False.elim (List.not_mem_nil (hS _ hz))
  | cons x xs ih =>
    by_cases hx : h x=true
    · by_cases hXS : x∈S
      · refine ⟨x,hXS,xs,by simp [choices,hx],?_⟩
        intro z hz
        obtain ⟨hz',hzS⟩ := Finset.mem_erase.mp hz
        exact (List.mem_cons.1 (hS _ hzS)).resolve_left hz'
      · have hrest : ∀ z∈S,z∈xs := fun z hz => (List.mem_cons.1 (hS z hz)).resolve_left
          (fun he => hXS (he ▸ hz))
        obtain ⟨c,hc,t,ht,hT⟩ := ih S hrest hne
        exact ⟨c,hc,t,by simp [choices,hx,ht],hT⟩
    · obtain ⟨c,hc,t,ht,hT⟩ := ih (S.erase x) (by
        intro z hz
        obtain ⟨hz',hzS⟩ := Finset.mem_erase.mp hz
        exact (List.mem_cons.1 (hS _ hzS)).resolve_left hz') (by
        obtain ⟨z,hz,hZ⟩ := hne
        exact ⟨z,Finset.mem_erase.2 ⟨fun h' => hx (h' ▸ hZ),hz⟩,hZ⟩)
      refine ⟨c,Finset.mem_of_mem_erase hc,x::t,by
        simp only [choices,hx,Bool.false_eq_true,if_false,List.mem_map]
        exact ⟨(c,t),ht,rfl⟩,?_⟩
      intro z hz
      by_cases he : z=x
      · simp [he]
      · exact List.mem_cons_of_mem _ (hT _ (by simpa [Finset.mem_erase,he] using hz))

private def pivot (cover : ℕ) : Option (Fin 16) :=
  (List.finRange 16).find? (fun p => !cover.testBit p.val)

private theorem pivot_gap {cv : ℕ} {p : Fin 16} (h : pivot cv=some p) :
    cv.testBit p.val=false := by
  have hh := List.find?_some h
  simpa using hh

private theorem pivot_done {cv : ℕ} (h : pivot cv=none) (p : Fin 16) :
    cv.testBit p.val=true := by
  unfold pivot at h
  have hh := List.find?_eq_none.1 h p (List.mem_finRange p)
  simpa using hh

private def packet (key : ℕ) : Option ℕ :=
  match table.find? (fun r => r.1=key) with
  | some p => some p.2
  | none => none

-- Branch on an uncovered assignment, retaining a possible private witness for
-- every clause already chosen.  Only minimal covers can pass these filters.
private def verdict : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | fuel,key,cover,used,priv,R =>
    match pivot cover with
    | none => if fuel=0 ∧ used=31 then (packet key).isSome else true
    | some p =>
      match fuel with
      | 0 => true
      | k+1 =>
        ((choices (fun c => (mk c).testBit p.val) (R.filter fun c =>
          neZero (diff (mk c) cover) && priv.all (fun m => neZero (diff m (mk c))))).all
          (fun (c,R') => verdict k (key ||| 2^c) (cover ||| mk c) (used ||| vm c)
            (diff (mk c) cover :: priv.map (fun m => diff m (mk c))) R'))

private def start (root : ℕ) : List ℕ :=
  (List.range 60).filter (fun c => !(mk c).testBit 0 && (decide (root=0) || decide (20 ≤ c)))

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 50000 in
private theorem run_bin : verdict 7 1 (mk 0) (vm 0) [mk 0] (start 0) = true := by decide +kernel

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 50000 in
private theorem run_tern : verdict 7 (2^20) (mk 20) (vm 20) [mk 20] (start 20) = true := by decide +kernel

private def Form (T : Finset ℕ) (v : ℕ → Fin 16) : Prop :=
  (∀ p : Fin 16, ∃ c∈T,(mk c).testBit p.val=true) ∧
  ∀ c∈T, (mk c).testBit (v c).val=true ∧ ∀ d∈T, d≠c → (mk d).testBit (v c).val=false

private def View (C : Finset ℕ) (cv u key : ℕ) : Prop :=
  (∀ p : Fin 16, cv.testBit p.val=true ↔ ∃ c∈C,(mk c).testBit p.val=true) ∧
  (∀ i : ℕ, u.testBit i=true ↔ ∃ c∈C,(vm c).testBit i=true) ∧
  ∀ i : ℕ, key.testBit i=true ↔ i∈C

private theorem view_single (c : ℕ) : View {c} (mk c) (vm c) (2^c) := by
  refine ⟨?_,?_,?_⟩
  · intro p; simp
  · intro p; simp
  · intro p; simpa [Nat.testBit_two_pow] using (eq_comm : c=p ↔ p=c)

private theorem view_insert {C : Finset ℕ} {cv u key : ℕ} (h : View C cv u key) (c : ℕ) :
    View (insert c C) (cv ||| mk c) (u ||| vm c) (key ||| 2^c) := by
  have H {P : ℕ → Prop} : (∃ d∈C,P d) ∨ P c ↔ ∃ d∈insert c C,P d := by
    simp only [Finset.mem_insert]
    exact ⟨fun t => t.elim (fun ⟨a,hA,hA'⟩ => ⟨a,Or.inr hA,hA'⟩) (fun h => ⟨c,Or.inl rfl,h⟩),
      fun ⟨a,hh,hH⟩ => hh.elim (fun e => Or.inr (e ▸ hH)) (fun hp => Or.inl ⟨a,hp,hH⟩)⟩
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [Nat.testBit_or,Bool.or_eq_true,h.1]
    exact H
  · intro p
    rw [Nat.testBit_or,Bool.or_eq_true,h.2.1]
    exact H
  · intro i
    rw [Nat.testBit_or,Bool.or_eq_true,h.2.2,Nat.testBit_two_pow,decide_eq_true_eq,Finset.mem_insert]
    aesop

private theorem exclusion {T C : Finset ℕ} {v : ℕ → Fin 16} (hT : Form T v) (hC : C ⊆ T)
    {cv u key : ℕ} (h : View C cv u key) {c : ℕ} (hc : c∈T \ C) :
    cv.testBit (v c).val = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hh
  obtain ⟨d,hd,hD⟩ := (h.1 _).1 hh
  have hd' : d≠c := fun he => (Finset.mem_sdiff.1 hc).2 (he ▸ hd)
  have h0 := (hT.2 c (Finset.mem_sdiff.1 hc).1).2 d (hC hd) hd'
  simp [h0] at hD

private theorem decode_verified {T C : Finset ℕ} (v : ℕ → Fin 16) (hT : Form T v)
    (hSZ : T.card=8)
    (hU : ∀ u : ℕ, (∃ c∈T,(vm c).testBit u=true) ↔ u<5)
    (fuel cv u key : ℕ) (priv R : List ℕ)
    (hC : C ⊆ T) (hV : View C cv u key) (hD : C.card+fuel=8)
    (hR : ∀ z∈T\C,z∈R)
    (hPriv : ∀ m∈priv,∃ z∈C,m.testBit (v z).val=true)
    (hh : verdict fuel key cv u priv R=true) :
    ∃ tab sign, packet tab = some sign ∧ ∀ c : ℕ,tab.testBit c=true ↔ c∈T := by
  induction fuel generalizing C cv u key priv R with
  | zero =>
    by_cases h : C=T
    · subst C
      cases hp : pivot cv with
      | none =>
        have hU' : u=31 := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hb : (31 : ℕ).testBit i=true ↔ i<5 := by
            rw [show (31 : ℕ)=2^5-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
          exact Bool.eq_iff_iff.mpr (((hV.2.1 i).trans (hU i)).trans hb.symm)
        simp [verdict,hp,hU'] at hh
        cases hk : packet key with
        | none => simp [hk] at hh
        | some q => exact ⟨key,q,hk,hV.2.2⟩
      | some p =>
        have hC := (hV.1 p).2 (hT.1 p)
        have hh := pivot_gap hp
        simp [hC] at hh
    · have := Finset.eq_of_subset_of_card_le hC (by omega : T.card ≤ C.card)
      contradiction
  | succ k ih =>
    cases hp : pivot cv with
    | none =>
      have he : T ⊆ C := by
        intro c hc
        by_contra hn
        have := exclusion hT hC hV (Finset.mem_sdiff.2 ⟨hc,hn⟩)
        simp [pivot_done hp] at this
      have hh := Finset.card_le_card he
      omega
    | some p =>
      let U := T \ C
      let allowed := R.filter fun c => neZero (diff (mk c) cv) &&
        priv.all (fun m => neZero (diff m (mk c)))
      have hA (c : ℕ) (hc : c∈U) : c∈allowed := by
        have hT' := (Finset.mem_sdiff.1 hc).1
        have hN : neZero (diff (mk c) cv)=true := neZero_of_test (p := (v c).val) (by
          rw [diff_test,(hT.2 c hT').1,exclusion hT hC hV hc]
          decide)
        have hN' : priv.all (fun m => neZero (diff m (mk c)))=true := by
          apply List.all_eq_true.2
          intro m hm
          obtain ⟨z,hz,hf⟩ := hPriv m hm
          have hn : c≠z := fun he => (Finset.mem_sdiff.1 hc).2 (he ▸ hz)
          exact neZero_of_test (p := (v z).val) (by rw [diff_test,hf,(hT.2 z (hC hz)).2 c hT' hn]; decide)
        exact List.mem_filter.2 ⟨hR _ hc,by simp [hN,hN']⟩
      obtain ⟨c,hc,hPC⟩ := hT.1 p
      have hNew : c∈U := Finset.mem_sdiff.2 ⟨hc,fun hc' => Bool.false_ne_true
        ((pivot_gap hp).symm.trans ((hV.1 p).2 ⟨c,hc',hPC⟩))⟩
      obtain ⟨d,hd,R',hChoice,hKeep⟩ := choice_find (fun c => (mk c).testBit p.val) allowed U hA ⟨c,hNew,hPC⟩
      have hb : verdict k (key ||| 2^d) (cv ||| mk d) (u ||| vm d)
          (diff (mk d) cv :: priv.map (fun m => diff m (mk d))) R' = true := by
        have hAll : (choices (fun c => (mk c).testBit p.val) allowed).all
            (fun (d,R') => verdict k (key ||| 2^d) (cv ||| mk d) (u ||| vm d)
              (diff (mk d) cv :: priv.map (fun m => diff m (mk d))) R') = true := by
          rw [verdict,hp] at hh
          exact hh
        exact List.all_eq_true.1 hAll _ hChoice
      have hdC : d∉C := (Finset.mem_sdiff.1 hd).2
      have hdT : d∈T := (Finset.mem_sdiff.1 hd).1
      apply ih (C := insert d C) (cv := cv ||| mk d) (u := u ||| vm d) (key := key ||| 2^d)
        (priv := diff (mk d) cv :: priv.map (fun m => diff m (mk d))) (R := R')
        (Finset.insert_subset_iff.2 ⟨hdT,hC⟩) (view_insert hV d)
      · rw [Finset.card_insert_of_notMem hdC]
        omega
      · intro z hz
        exact hKeep _ (by simp [Finset.mem_sdiff,Finset.mem_erase,U] at hz ⊢; tauto)
      · intro m hm
        rcases List.mem_cons.1 hm with rfl|hm
        · exact ⟨d,Finset.mem_insert_self ..,by rw [diff_test,(hT.2 d hdT).1,exclusion hT hC hV hd]; decide⟩
        · obtain ⟨v',hv',he⟩ := List.mem_map.1 hm
          obtain ⟨w,hw,h'⟩ := hPriv v' hv'
          have hn : d≠w := fun he => hdC (he ▸ hw)
          exact ⟨w,Finset.mem_insert_of_mem hw,by rw [←he,diff_test,h',(hT.2 w (hC hw)).2 d hdT hn]; decide⟩
      · exact hb


private def evalLit (A : ℕ → Bool) (l : ℕ) : Bool := A (l/2) != (l % 2 == 1)
private def NAE (A : ℕ → Bool) (L : List ℕ) : Prop :=
  ∃ l∈L, ∃ s∈L, evalLit A l≠evalLit A s

private def mono (A : ℕ → Bool) (L : List ℕ) : Bool :=
  L.all fun l => evalLit A l == evalLit A (L.headD 0)

private theorem mono_iff (A : ℕ → Bool) (L : List ℕ) :
    mono A L=true ↔ ¬NAE A L := by
  simp only [mono,List.all_eq_true,beq_iff_eq,NAE]
  constructor
  · rintro h ⟨a,ha,b,hb,hn⟩
    exact hn ((h a ha).trans (h b hb).symm)
  · intro h l hl
    have hn : L≠[] := by rintro rfl; contradiction
    have he : L.headD 0∈L := by cases L <;> simp_all
    by_contra ht
    exact h ⟨l,hl,L.headD 0,he,ht⟩

private def bits (a v : ℕ) : Bool := Nat.testBit (2*a) v

private def trueBits (l : ℕ) : ℕ :=
  let t := ([0,43690,52428,61680,65280] : List ℕ).getD (l/2) 0
  if l%2=1 then full ^^^ t else t

private def profile (L : List ℕ) : ℕ :=
  (L.foldl (fun a l => a &&& trueBits l) full) |||
    (L.foldl (fun a l => a &&& (full ^^^ trueBits l)) full)

private def supportMask (L : List ℕ) : ℕ :=
  PEqualNP.UniformTemplate.maskOf 5 (fun a => L.any (fun z => z/2 == a))

private theorem oneMask (v : ℕ) (a : Fin 16) :
    (([0,43690,52428,61680,65280] : List ℕ).getD v 0).testBit a.val=bits a.val v := by
  by_cases hv : v<5
  · have h : ∀ v : Fin 5,∀ a : Fin 16,
      (([0,43690,52428,61680,65280] : List ℕ).getD v.val 0).testBit a.val=bits a.val v.val := by decide
    exact h ⟨v,hv⟩ a
  · rw [List.getD_eq_default _ _ (by simpa using hv)]
    have ha : 2*a.val<2^5 := by have := a.isLt; omega
    have he : ((2*a.val) % 2^5).testBit v = (decide (v<5) && (2*a.val).testBit v) :=
      Nat.testBit_mod_two_pow ..
    rw [Nat.mod_eq_of_lt ha] at he
    simpa [hv,bits] using he.symm

private theorem litMask (l : ℕ) (a : Fin 16) : (trueBits l).testBit a.val=evalLit (bits a.val) l := by
  unfold trueBits
  by_cases ha : l%2=1
  · rw [if_pos ha,Nat.testBit_xor,full_bit,oneMask]
    change _ = (bits a.val (l/2) != (l%2==1))
    rw [beq_iff_eq.mpr ha]
    cases bits a.val (l/2) <;> rfl
  · rw [if_neg ha,oneMask]
    change _ = (bits a.val (l/2) != (l%2==1))
    rw [beq_eq_false_iff_ne.mpr ha]
    cases bits a.val (l/2) <;> rfl

private theorem mask_fold (L : List ℕ) (m : ℕ → ℕ) (a : ℕ) (v : ℕ) :
    ((L.foldl (fun a l => a &&& m l) a).testBit v) =
      (a.testBit v && L.all (fun l => (m l).testBit v)) := by
  induction L generalizing a with
  | nil => simp
  | cons x t ih => simp [List.foldl_cons,ih,Nat.testBit_and,Bool.and_assoc]

private theorem profile_bit (L : List ℕ) (a : Fin 16) :
    (profile L).testBit a.val=mono (bits a.val) L := by
  simp only [profile,Nat.testBit_or,mask_fold,full_bit,Bool.true_and,Nat.testBit_xor,
    Bool.true_xor,litMask,mono]
  cases L with
  | nil => rfl
  | cons b bs =>
    cases h : evalLit (bits a.val) b <;> simp [h]

private theorem support_bit (L : List ℕ) (a : ℕ) :
    (supportMask L).testBit a=true ↔ a<5 ∧ ∃ z∈L,z/2=a := by
  simp [supportMask,mask_bit,List.any_eq_true]

private theorem eval_eq_of_vars {L : List ℕ} {A B : ℕ → Bool}
    (h : ∀ l∈L, A (l/2)=B (l/2)) : NAE A L ↔ NAE B L := by
  constructor
  · rintro ⟨a,ha,b,hb,hn⟩
    exact ⟨a,ha,b,hb,by simpa [evalLit,h a ha,h b hb] using hn⟩
  · rintro ⟨a,ha,b,hb,hn⟩
    exact ⟨a,ha,b,hb,by simpa [evalLit,h a ha,h b hb] using hn⟩

private theorem complement_nae (A : ℕ → Bool) (e : Bool) (L : List ℕ) :
    NAE (fun v => A v != e) L ↔ NAE A L := by
  have hh : ∀ a b c d e : Bool,
      ((a != e) != c) ≠ ((b != e) != d) ↔ (a != c) ≠ (b != d) := by decide
  unfold NAE
  apply exists_congr
  intro a
  apply and_congr_right'
  apply exists_congr
  intro b
  apply and_congr_right'
  exact hh ..

private theorem bits_complete5 : ∀ A : Fin 5 → Bool, ∃ p : Fin 16,
    ∀ v : Fin 5, A v=(bits p.val v.val != A 0) := by decide +kernel

private theorem bits_complete8 : ∀ A : Fin 8 → Bool, ∃ p : Fin 128,
    ∀ v : Fin 8, A v=(bits p.val v.val != A 0) := by decide +kernel

private theorem profile_equal (L M : List ℕ) (hl : ∀ a∈L,a/2<5) (hm : ∀ b∈M,b/2<5)
    (he : profile L=profile M) (A : ℕ → Bool) : NAE A L ↔ NAE A M := by
  classical
  obtain ⟨p,hp⟩ := bits_complete5 (fun x => A x.val)
  have hl' := eval_eq_of_vars (A := A) (B := fun v => bits p.val v != A 0) (fun a ha => hp ⟨a/2,hl a ha⟩)
  have hm' := eval_eq_of_vars (A := A) (B := fun v => bits p.val v != A 0) (fun b hb => hp ⟨b/2,hm b hb⟩)
  have hh := congrArg (fun x : ℕ => x.testBit p.val) he
  rw [profile_bit,profile_bit] at hh
  have h : ¬ NAE (bits p.val) L ↔ ¬ NAE (bits p.val) M := by
    rw [←mono_iff,←mono_iff,hh]
  have h' : NAE (bits p.val) L ↔ NAE (bits p.val) M := by simpa only [not_not] using not_congr h
  exact hl'.trans ((complement_nae _ _ _).trans (h'.trans
    ((complement_nae _ _ _).symm.trans hm'.symm)))

private def mappedLit (f : ℕ → ℕ) (s : ℕ → Bool) (l : ℕ) : ℕ :=
  2*f (l/2)+((l % 2 == 1) != s (l/2)).toNat

private theorem mapped_parts (f : ℕ → ℕ) (s : ℕ → Bool) (l : ℕ) :
    mappedLit f s l / 2 = f (l/2) ∧
      (mappedLit f s l % 2 == 1) = ((l % 2 == 1) != s (l/2)) := by
  unfold mappedLit
  generalize he : ((l % 2 == 1) != s (l/2))=b
  cases b <;> constructor <;> simp <;> omega

private theorem mapped_false (f : ℕ → ℕ) (l : ℕ) :
    mappedLit f (fun _ => false) l = 2*f (l/2)+l%2 := by
  unfold mappedLit
  have : l%2 < 2 := Nat.mod_lt _ (by decide)
  have hl : l%2=0 ∨ l%2=1 := by omega
  rcases hl with hl|hl <;> simp [hl]

private theorem bne_false' (x : Bool) : (x != false)=x := by cases x <;> rfl

private theorem mapped_eval (f : ℕ → ℕ) (s : ℕ → Bool) (A : ℕ → Bool) (l : ℕ) :
    evalLit A (mappedLit f s l) = evalLit (fun v => A (f v) != s v) l := by
  unfold evalLit
  rw [(mapped_parts f s l).1,(mapped_parts f s l).2]
  have he : ∀ a b c : Bool,(a != (b != c))=((a != c) != b) := by decide
  exact he ..

private theorem mapped_nae (f : ℕ → ℕ) (s : ℕ → Bool) (A : ℕ → Bool) (L : List ℕ) :
    NAE A (L.map (mappedLit f s)) ↔ NAE (fun v => A (f v) != s v) L := by
  constructor
  · rintro ⟨a,ha,b,hb,hn⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hb
    exact ⟨x,hx,y,hy,by simpa only [mapped_eval] using hn⟩
  · rintro ⟨a,ha,b,hb,hn⟩
    exact ⟨mappedLit f s a,List.mem_map_of_mem ha,mappedLit f s b,
      List.mem_map_of_mem hb,by simpa only [mapped_eval] using hn⟩

private def hist (c : ℕ) := catalog.getD c []

set_option maxHeartbeats 4000000 in
private theorem hist_certificate : ∀ c : Fin 60,
    mk c.val=profile (hist c.val) ∧ vm c.val=supportMask (hist c.val) ∧
    (∀ v : Fin 10,(v.val∈hist c.val) → v.val/2<5) ∧
    ((hist c.val).length=2 ↔ c.val<20) := by decide +kernel

private def idx (l : List ℕ) : ℕ :=
  (List.range 60).find? (fun c => mk c==profile l) |>.getD 60

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
private theorem catalog2 : ∀ a b : Fin 10, a.val/2≠b.val/2 →
    let C := [a.val,b.val]
    idx C < 20 ∧ mk (idx C)=profile C ∧ vm (idx C)=supportMask C := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 30000 in
private theorem catalog3 : ∀ a b c : Fin 10, a.val/2≠b.val/2 → a.val/2≠c.val/2 → b.val/2≠c.val/2 →
    let C := [a.val,b.val,c.val]
    20 ≤ idx C ∧ idx C<60 ∧ mk (idx C)=profile C ∧ vm (idx C)=supportMask C := by decide +kernel

private def orig (q : ℕ) : List (List ℕ) := (proto.getD (q % 8) ([],[])).1
private def lifted (q : ℕ) : List (List ℕ) := (proto.getD (q % 8) ([],[])).2
private def perm (q v : ℕ) : ℕ := (q/8 % 3125) / 5^v % 5
private def signQ (q v : ℕ) : Bool := bits (q/8/3125) v
private def targets (q j : ℕ) : List ℕ := (orig q |>.getD j []).map (mappedLit (perm q) (signQ q))
private def pid (q j : ℕ) : ℕ := idx (targets q j)

private def protoProj (q w : ℕ) : ℕ := (projections.getD (q % 8) []).getD w 0
private def proj (q w : ℕ) : ℕ := perm q (protoProj q w)
private def findNew (q j v : ℕ) : ℕ :=
  ((lifted q).getD j []).find? (fun l => proj q (l/2)==v) |>.getD 0 |>.div 2

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 25000 in
private theorem proto_cert : ∀ p : Fin 6,
    let M := (proto.getD p.val ([],[])).1
    let N := (proto.getD p.val ([],[])).2
    let P := fun v : ℕ => (projections.getD p.val []).getD v 0
    (∀ a : Fin 128, ∃ j : Fin 8, mono (bits a.val) (N.getD j.val [])=true) ∧
    (∀ v : Fin 8, ∃ j : Fin 8, ∃ l : Fin 16, l.val∈N.getD j.val [] ∧ l.val/2=v.val) ∧
    (∀ j : Fin 8, (N.getD j.val []).map (mappedLit P (fun _ => false)) = M.getD j.val []) ∧
    (∀ j : Fin 8, ∀ r : Fin 16, r.val∈N.getD j.val [] → (r.val/2<8 ∧ P (r.val/2)<5)) ∧
    (∀ j : Fin 8, ∀ c d : Fin 16, c.val∈N.getD j.val [] → d.val∈N.getD j.val [] →
      P (c.val/2)=P (d.val/2) → c=d) ∧
    (∀ j : Fin 8, (N.getD j.val []).all (fun l => decide (l<16))=true) := by
  decide +kernel

private def keyOf (q : ℕ) : ℕ :=
  (List.finRange 8).foldl (fun n j => n ||| 2^pid q j.val) 0

private def packetOK (key q : ℕ) : Prop :=
  q % 8<6 ∧ keyOf q=key ∧ (∀ u v : Fin 5,perm q u.val=perm q v.val → u=v) ∧
  (∀ j : Fin 8,pid q j.val <60 ∧ mk (pid q j.val)=profile (targets q j.val) ∧
    vm (pid q j.val)=supportMask (targets q j.val)) ∧
  (∀ j l : Fin 8,pid q j.val=pid q l.val → j=l)

private instance (k q : ℕ) : Decidable (packetOK k q) := by unfold packetOK; infer_instance

set_option maxHeartbeats 26000000 in
set_option maxRecDepth 45000 in
private theorem checkedTable : table.all (fun a => decide (packetOK a.1 a.2))=true := by decide +kernel

private theorem packet_valid {k q : ℕ} (h : packet k=some q) : packetOK k q := by
  unfold packet at h
  cases he : table.find? (fun r => r.1=k) with
  | none => simp [he] at h
  | some a =>
    obtain ⟨x,y⟩ := a
    have hx := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    have hh := List.all_eq_true.1 checkedTable _ hm
    simp only [he,Option.some.injEq] at h
    simp_all only [decide_eq_true_eq]

private theorem key_bit (p : ℕ) (i : ℕ) :
    (keyOf p).testBit i = true ↔ ∃ j : Fin 8, pid p j.val=i := by
  have hh (l : List (Fin 8)) (a : ℕ) :
      ((l.foldl (fun n j => n ||| 2^pid p j.val) a).testBit i=true) ↔
        a.testBit i=true ∨ ∃ j∈l,pid p j.val=i := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      simp only [List.mem_cons, or_assoc]
      aesop
  simpa [keyOf] using hh (List.finRange 8) 0


private def VBound (n : ℕ) (L : List ℕ) : Prop := ∀ z∈L,z/2<n

private theorem lists2 {L : List ℕ} (h : L.length=2) : ∃ a b,L=[a,b] := by
  cases L with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      have hl : l.length=0 := by change l.length+1+1=2 at h; omega
      rw [List.length_eq_zero_iff.1 hl]
      exact ⟨a,b,rfl⟩

private theorem lists3 {L : List ℕ} (h : L.length=3) : ∃ a b c,L=[a,b,c] := by
  cases L with
  | nil => simp at h
  | cons a l =>
    have hl : l.length=2 := by simp at h; omega
    obtain ⟨b,c,rfl⟩ := lists2 hl
    exact ⟨a,b,c,rfl⟩

private theorem idx_certificate (L : List ℕ) (hb : VBound 5 L) (hd : (L.map (· /2)).Nodup)
    (hl : L.length=2 ∨ L.length=3) :
    idx L<60 ∧ (idx L<20 ↔ L.length=2) ∧ mk (idx L)=profile L ∧ vm (idx L)=supportMask L := by
  rcases hl with h|h
  · obtain ⟨a,b,rfl⟩ := lists2 h
    have ha := hb a (by simp)
    have hB := hb b (by simp)
    have hn : a/2≠b/2 := by simpa using hd
    obtain ⟨he,hp,hs⟩ := catalog2 ⟨a,by omega⟩ ⟨b,by omega⟩ hn
    exact ⟨he.trans (by decide : (20:ℕ)<60),by simp [he],hp,hs⟩
  · obtain ⟨a,b,c,rfl⟩ := lists3 h
    have ha := hb a (by simp)
    have hB := hb b (by simp)
    have hc := hb c (by simp)
    have hn : a/2≠b/2 ∧ a/2≠c/2 ∧ b/2≠c/2 := by simpa [and_assoc] using hd
    obtain ⟨h0,h1,hp,hs⟩ := catalog3 ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hn.1 hn.2.1 hn.2.2
    exact ⟨h1,by simp [not_lt_of_ge h0],hp,hs⟩

private def fw (σ : Equiv.Perm (Fin 5)) (v : ℕ) : ℕ := (σ (Fin.ofNat 5 v)).val
private def bw (σ : Equiv.Perm (Fin 5)) (v : ℕ) : ℕ := fw σ.symm v

private theorem fw_lt (σ : Equiv.Perm (Fin 5)) (v : ℕ) : fw σ v<5 := (σ (Fin.ofNat 5 v)).isLt
private theorem bw_fw (σ : Equiv.Perm (Fin 5)) {v : ℕ} (h : v<5) : bw σ (fw σ v)=v := by
  have h₁ (a : Fin 5) : Fin.ofNat 5 a.val=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  change (σ.symm (Fin.ofNat 5 (σ (Fin.ofNat 5 v)).val)).val=v
  rw [h₁,σ.symm_apply_apply]
  exact Nat.mod_eq_of_lt h

private theorem fw_bw (σ : Equiv.Perm (Fin 5)) {v : ℕ} (h : v<5) : fw σ (bw σ v)=v :=
  bw_fw σ.symm h

private theorem fw_inj (σ : Equiv.Perm (Fin 5)) {a b : ℕ} (ha : a<5) (hb : b<5) :
    fw σ a=fw σ b → a=b := by
  intro h
  exact (bw_fw σ ha).symm.trans ((congrArg (bw σ) h).trans (bw_fw σ hb))

private theorem pick2 (a b : Fin 5) (h : a≠b) :
    ∃ σ : Equiv.Perm (Fin 5), σ a=0 ∧ σ b=1 := by
  let e := Equiv.swap a 0
  have he : e a=0 := Equiv.swap_apply_left ..
  have hn : e b≠0 := fun h0 => h ((e.injective (h0.trans he.symm)).symm)
  let q := Equiv.swap (e b) 1
  refine ⟨e.trans q,?_ ,?_⟩
  · change q (e a)=0
    rw [he]
    exact Equiv.swap_apply_of_ne_of_ne hn.symm (by decide)
  · exact Equiv.swap_apply_left ..

private theorem pick3 (a b c : Fin 5) (ha : a≠b) (hb : a≠c) (hc : b≠c) :
    ∃ σ : Equiv.Perm (Fin 5), σ a=0 ∧ σ b=1 ∧ σ c=2 := by
  obtain ⟨e,h1,h2⟩ := pick2 a b ha
  have h10 : e c≠0 := fun h => hb ((e.injective (h.trans h1.symm)).symm)
  have h11 : e c≠1 := fun h => hc ((e.injective (h.trans h2.symm)).symm)
  let q := Equiv.swap (e c) 2
  refine ⟨e.trans q,?_ ,?_ ,?_⟩
  · change q (e a)=0
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne h10.symm (by decide)
  · change q (e b)=1
    rw [h2]
    exact Equiv.swap_apply_of_ne_of_ne h11.symm (by decide)
  · exact Equiv.swap_apply_left ..

private theorem rootCert2 : ∀ a b : Fin 10, a.val/2=0 → b.val/2=1 →
    mono (bits 0) [a.val,b.val]=true → idx [a.val,b.val]=0 := by decide +kernel

private theorem rootCert3 : ∀ a b c : Fin 10, a.val/2=0 → b.val/2=1 → c.val/2=2 →
    mono (bits 0) [a.val,b.val,c.val]=true → idx [a.val,b.val,c.val]=20 := by decide +kernel

private theorem root_normal (L : List ℕ) (B : ℕ → Bool) (hb : VBound 5 L)
    (hd : (L.map (· /2)).Nodup) (h : ¬ NAE B L) (hl : L.length=2 ∨ L.length=3) :
    ∃ σ : Equiv.Perm (Fin 5),
      idx (L.map (mappedLit (fw σ) B)) = (if L.length=2 then 0 else 20) := by
  have hzero (σ : Equiv.Perm (Fin 5)) :
      mono (bits 0) (L.map (mappedLit (fw σ) B))=true := by
    apply (mono_iff _ _).2
    rw [mapped_nae]
    simpa [bits] using h
  have hw (σ : Equiv.Perm (Fin 5)) (l : ℕ) : mappedLit (fw σ) B l<10 := by
    have h0 := (mapped_parts (fw σ) B l).1
    have h1 := fw_lt σ (l/2)
    omega
  rcases hl with hl|hl
  · obtain ⟨a,b,rfl⟩ := lists2 hl
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hneq : a/2≠b/2 := by simpa using hd
    obtain ⟨σ,hA,hB⟩ := pick2 ⟨a/2,ha⟩ ⟨b/2,hb'⟩ (fun he => hneq (congrArg Fin.val he))
    have A : fw σ (a/2)=0 := by
      unfold fw
      rw [show Fin.ofNat 5 (a/2)=⟨a/2,ha⟩ from Fin.ext (Nat.mod_eq_of_lt ha),hA]
      rfl
    have B' : fw σ (b/2)=1 := by
      unfold fw
      rw [show Fin.ofNat 5 (b/2)=⟨b/2,hb'⟩ from Fin.ext (Nat.mod_eq_of_lt hb'),hB]
      rfl
    exact ⟨σ,rootCert2 ⟨_,hw σ a⟩ ⟨_,hw σ b⟩
      ((mapped_parts ..).1.trans A) ((mapped_parts ..).1.trans B') (hzero σ)⟩
  · obtain ⟨a,b,c,rfl⟩ := lists3 hl
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hc := hb c (by simp)
    have hneq : a/2≠b/2 ∧ a/2≠c/2 ∧ b/2≠c/2 := by simpa [and_assoc] using hd
    obtain ⟨σ,hA,hB,hC⟩ := pick3 ⟨a/2,ha⟩ ⟨b/2,hb'⟩ ⟨c/2,hc⟩
      (fun he => hneq.1 (congrArg Fin.val he)) (fun he => hneq.2.1 (congrArg Fin.val he))
      (fun he => hneq.2.2 (congrArg Fin.val he))
    have fw' (x : ℕ) (hx : x<5) : fw σ x=(σ ⟨x,hx⟩).val := by
      unfold fw
      rw [show Fin.ofNat 5 x=⟨x,hx⟩ from Fin.ext (Nat.mod_eq_of_lt hx)]
    exact ⟨σ,rootCert3 ⟨_,hw σ a⟩ ⟨_,hw σ b⟩ ⟨_,hw σ c⟩
      ((mapped_parts ..).1.trans ((fw' _ ha).trans (congrArg Fin.val hA)))
      ((mapped_parts ..).1.trans ((fw' _ hb').trans (congrArg Fin.val hB)))
      ((mapped_parts ..).1.trans ((fw' _ hc).trans (congrArg Fin.val hC))) (hzero σ)⟩

private theorem normalize_nae (σ : Equiv.Perm (Fin 5)) (B D : ℕ → Bool) (L : List ℕ)
    (hb : VBound 5 L) :
    NAE (fun v => D (bw σ v) != B (bw σ v)) (L.map (mappedLit (fw σ) B)) ↔ NAE D L := by
  rw [mapped_nae]
  apply eval_eq_of_vars
  intro l hl
  rw [bw_fw σ (hb l hl)]
  have hh : ∀ a b : Bool,((a != b) != b) = a := by decide
  exact hh ..

private theorem extract_profiles (L : Fin 8 → List ℕ) (hb : ∀ c,VBound 5 (L c))
    (hs : ∀ c,(L c).length=2 ∨ (L c).length=3)
    (hd : ∀ c,((L c).map (· /2)).Nodup)
    (huse : ∀ v<5,∃ c,∃ l∈L c,l/2=v)
    (hbad : ¬ ∃ A,∀ c,NAE A (L c))
    (hmin : ∀ c,∃ A,∀ d, d≠c → NAE A (L d)) :
    ∃ (σ : Equiv.Perm (Fin 5)) (B : ℕ → Bool) (key q : ℕ),
      packet key=some q ∧
      let L' := fun c => (L c).map (mappedLit (fw σ) B)
      (∀ c, idx (L' c)<60 ∧ mk (idx (L' c))=profile (L' c) ∧ vm (idx (L' c))=supportMask (L' c)) ∧
      (∀ i, key.testBit i=true ↔ ∃ c : Fin 8,idx (L' c)=i) ∧
      Function.Injective (fun c => idx (L' c)) := by
  classical
  have hroot : ∃ c : Fin 8, (L c).length=2 ∨ ∀ d : Fin 8,(L d).length=3 := by
    by_cases h : ∃ c : Fin 8,(L c).length=2
    · obtain ⟨c,hc⟩ := h; exact ⟨c,Or.inl hc⟩
    · exact ⟨0,Or.inr (fun d => (hs d).resolve_left fun he => h ⟨d,he⟩)⟩
  obtain ⟨c0,hCt⟩ := hroot
  obtain ⟨B,hB⟩ := hmin c0
  have hB0 : ¬ NAE B (L c0) := by
    intro h
    apply hbad
    refine ⟨B,fun d => ?_⟩
    by_cases he : d=c0
    · simpa [he]
    · exact hB _ he
  obtain ⟨σ,hσ⟩ := root_normal (L c0) B (hb c0) (hd c0) hB0 (hs c0)
  let D (c : Fin 8) := (L c).map (mappedLit (fw σ) B)
  have bD (c : Fin 8) : VBound 5 (D c) := by
    rintro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.1 hx
    rw [(mapped_parts ..).1]
    exact fw_lt _ _
  have dD (c : Fin 8) : ((D c).map (· /2)).Nodup := by
    have hm : ((D c).map (· /2))=((L c).map (· /2)).map (fw σ) := by
      simp [D,List.map_map,Function.comp_def,mapped_parts]
    rw [hm]
    apply List.Nodup.map_on _ (hd c)
    intro a ha b hb' hEq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hb'
    exact fw_inj σ (hb c x hx) (hb c y hy) hEq
  have hI (c : Fin 8) := idx_certificate (D c) (bD c) (dD c) (by simpa [D] using hs c)
  let idD (c : Fin 8) := idx (D c)
  let T := (Finset.univ : Finset (Fin 8)).image idD
  have badD (a : Fin 16) : ∃ c : Fin 8,(mk (idD c)).testBit a.val=true := by
    by_contra h
    apply hbad
    refine ⟨fun v => bits a.val (fw σ v) != B v,fun c => (mapped_nae ..).1 ?_⟩
    by_contra hn
    exact h ⟨c,by rw [(hI c).2.2.1,profile_bit]; exact (mono_iff ..).2 hn⟩
  have privD (c : Fin 8) : ∃ a : Fin 16,(mk (idD c)).testBit a.val=true ∧
      ∀ d : Fin 8,d≠c → (mk (idD d)).testBit a.val=false := by
    obtain ⟨A,hA⟩ := hmin c
    have badA : ¬ NAE A (L c) := by
      intro hh
      apply hbad
      refine ⟨A,fun d => ?_⟩
      by_cases he : d=c
      · simpa [he]
      · exact hA d he
    let P (u : ℕ) := A (bw σ u) != B (bw σ u)
    obtain ⟨a,ha⟩ := bits_complete5 (fun v => P v.val)
    have hF (d : Fin 8) : NAE (bits a.val) (D d) ↔ NAE A (L d) := by
      refine (complement_nae _ (P 0) _).symm.trans ((eval_eq_of_vars (fun l hl => ?_)).trans
        (normalize_nae σ B A (L d) (hb d)))
      exact (ha ⟨l/2,bD d l hl⟩).symm
    refine ⟨a,?_,?_⟩
    · rw [(hI c).2.2.1,profile_bit,mono_iff,hF]
      exact badA
    · intro d hd
      rw [(hI d).2.2.1,profile_bit]
      exact Bool.eq_false_of_not_eq_true (fun he => (mono_iff ..).1 he ((hF d).2 (hA d hd)))
  have hdI : Function.Injective idD := by
    intro i j h
    by_contra hd
    obtain ⟨a,ha,hf⟩ := privD i
    have hh := hf j (Ne.symm hd)
    rw [h,hh] at ha
    contradiction
  have hCard : T.card=8 := by simp [T,Finset.card_image_of_injective _ hdI]
  have hasId (c : ℕ) : c∈T ↔ ∃ j : Fin 8,idD j=c := by simp [T]
  let θ (c : ℕ) : Fin 8 := if hc : c∈T then Classical.choose ((hasId c).1 hc) else 0
  have hθ (c : ℕ) (hc : c∈T) : idD (θ c)=c := by
    simp only [θ,dif_pos hc]
    exact Classical.choose_spec ((hasId c).1 hc)
  let V (c : ℕ) : Fin 16 := Classical.choose (privD (θ c))
  have valid : Form T V := by
    refine ⟨?_,?_⟩
    · intro a
      obtain ⟨c,hc⟩ := badD a
      exact ⟨idD c,(hasId _).2 ⟨c,rfl⟩,hc⟩
    · intro c hc
      obtain ⟨hp,hn⟩ := Classical.choose_spec (privD (θ c))
      change (mk (idD (θ c))).testBit (V c).val=true at hp
      change ∀ d : Fin 8,d≠θ c → (mk (idD d)).testBit (V c).val=false at hn
      rw [hθ c hc] at hp
      refine ⟨hp,fun d hd hne => ?_⟩
      rw [←hθ d hd]
      apply hn
      intro he
      exact hne ((hθ d hd).symm.trans ((congrArg idD he).trans (hθ c hc)))
  have hUsed (u : ℕ) : (∃ c∈T,(vm c).testBit u=true) ↔ u<5 := by
    constructor
    · rintro ⟨c,hc,hc'⟩
      obtain ⟨j,rfl⟩ := (hasId c).1 hc
      rw [(hI j).2.2.2,support_bit] at hc'
      exact hc'.1
    · intro hu
      obtain ⟨c,l,hl,he⟩ := huse (bw σ u) (fw_lt _ _)
      refine ⟨idD c,(hasId _).2 ⟨c,rfl⟩,?_⟩
      rw [(hI c).2.2.2,support_bit]
      exact ⟨hu,mappedLit (fw σ) B l,List.mem_map_of_mem hl,by rw [(mapped_parts ..).1,he,fw_bw σ hu]⟩
  let root := if (L c0).length=2 then 0 else 20
  have hRoot : idD c0=root := hσ
  have hrt : root∈T := (hasId _).2 ⟨c0,hRoot⟩
  have allowed (i : ℕ) (hi : i∈T\{root}) : i∈start root := by
    obtain ⟨j,rfl⟩ := (hasId _).1 (Finset.mem_sdiff.1 hi).1
    have hne : j≠c0 := fun he => (Finset.mem_sdiff.1 hi).2 (Finset.mem_singleton.2 (by rwa [he]))
    have hshape : root=0 ∨ 20 ≤ idD j := by
      rcases hCt with hl|hl
      · exact Or.inl (if_pos hl)
      · exact Or.inr (not_lt.1 (fun hlt => by have h' := (hI j).2.1.1 hlt; simp [D,hl] at h'))
    have hMono : (mk (idD j)).testBit 0=false := by
      have hM : NAE (bits 0) (D j) := by
        apply (mapped_nae ..).2
        simpa [bits] using hB j hne
      rw [(hI j).2.2.1]
      change (profile (D j)).testBit (0 : Fin 16).val = false
      rw [profile_bit]
      exact Bool.eq_false_of_not_eq_true (fun h => (mono_iff ..).1 h hM)
    simp only [start,List.mem_filter,List.mem_range,hMono,Bool.not_false,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨(hI j).1,hshape⟩
  have hVerdict : verdict 7 (2^root) (mk root) (vm root) [mk root] (start root)=true := by
    by_cases h : (L c0).length=2
    · simpa [root,h] using run_bin
    · simpa [root,h] using run_tern
  obtain ⟨key,q,hp,hKey⟩ := decode_verified V valid hCard hUsed 7 (mk root) (vm root) (2^root)
    [mk root] (start root) (Finset.singleton_subset_iff.2 hrt) (view_single root) (by simp) allowed
    (fun m hm => by
      have hM : m=mk root := by simpa using hm
      subst m
      exact ⟨root,Finset.mem_singleton_self _,(valid.2 root hrt).1⟩) hVerdict
  refine ⟨σ,B,key,q,hp,fun c => ⟨(hI c).1,(hI c).2.2⟩,fun i => (hKey i).trans (hasId i),hdI⟩


private theorem weave (L : Fin 8 → List ℕ) (hb : ∀ c,VBound 5 (L c))
    (hs : ∀ c,(L c).length=2 ∨ (L c).length=3)
    (hd : ∀ c,((L c).map (· /2)).Nodup)
    (huse : ∀ v<5,∃ c,∃ l∈L c,l/2=v)
    (hbad : ¬ ∃ A,∀ c,NAE A (L c))
    (hmin : ∀ c,∃ A,∀ d, d≠c → NAE A (L d)) :
    ∃ (C : Fin 8 → List ℕ) (f : ℕ → ℕ) (g : Fin 8 → Fin 8),
      (∀ c,VBound 8 (C c)) ∧
      (∀ v<8,∃ c,∃ l∈C c,l/2=v) ∧
      (¬ ∃ A,∀ c,NAE A (C c)) ∧
      (∀ c,∃ A,∀ d, d≠c → NAE A (C d)) ∧
      (∀ c,(C c).map (mappedLit f (fun _ => false))=L (g c)) := by
  classical
  obtain ⟨σ,B,key,q,hp,hc,hK,hInj⟩ := extract_profiles L hb hs hd huse hbad hmin
  let norm := fun c => (L c).map (mappedLit (fw σ) B)
  have hQ := packet_valid hp
  have pcert := proto_cert ⟨q%8,hQ.1⟩
  have hmatch (j : Fin 8) : ∃ c : Fin 8, idx (norm c)=pid q j.val := by
    apply (hK _).1
    rw [←hQ.2.1]
    exact (key_bit q _).2 ⟨j,rfl⟩
  choose g hg using hmatch
  have hgI : Function.Injective g := by
    intro a b h
    apply hQ.2.2.2.2 a b
    rw [←hg a,←hg b,h]
  have sameMask (j : Fin 8) : profile (norm (g j))=profile (targets q j.val) :=
    ((hc (g j)).2.1).symm.trans (by rw [hg]; exact (hQ.2.2.2.1 j).2.1)
  have sameVars (j : Fin 8) : supportMask (norm (g j))=supportMask (targets q j.val) :=
    ((hc (g j)).2.2).symm.trans (by rw [hg]; exact (hQ.2.2.2.1 j).2.2)
  let C0 (j : Fin 8) := (lifted q).getD j.val []
  have hSyntax (j : Fin 8) : (C0 j).map (mappedLit (protoProj q) (fun _ => false))=(orig q).getD j.val [] :=
    pcert.2.2.1 j
  have small (j : Fin 8) (z : ℕ) (hz : z∈C0 j) : z<16 :=
    of_decide_eq_true (List.all_eq_true.1 (pcert.2.2.2.2.2 j) z hz)
  have bounds (j : Fin 8) (z : ℕ) (hz : z∈C0 j) : z/2<8 ∧ protoProj q (z/2)<5 :=
    pcert.2.2.2.1 j ⟨z,small j z hz⟩ hz
  have fresh (w : ℕ) (hw : w<8) : ∃ j : Fin 8,∃ z∈C0 j,z/2=w := by
    obtain ⟨j,z,hz,he⟩ := pcert.2.1 ⟨w,hw⟩
    exact ⟨j,z.val,hz,he⟩
  have hvar (j : Fin 8) (v : ℕ) :
      (∃ l∈targets q j.val,l/2=v) ↔ ∃ z∈C0 j,proj q (z/2)=v := by
    unfold targets
    rw [←hSyntax]
    simp only [List.map_map,Function.comp_def,List.mem_map]
    constructor
    · rintro ⟨a,⟨z,hz,rfl⟩,he⟩
      rw [(mapped_parts ..).1,(mapped_parts ..).1] at he
      exact ⟨z,hz,he⟩
    · rintro ⟨z,hz,he⟩
      refine ⟨_,⟨z,hz,rfl⟩,?_⟩
      rwa [(mapped_parts ..).1,(mapped_parts ..).1]
  have hproj (j : Fin 8) (x y : ℕ) (hx : x∈C0 j) (hy : y∈C0 j)
      (he : proj q (x/2)=proj q (y/2)) : x=y := by
    have hh := hQ.2.2.1 ⟨protoProj q (x/2),(bounds j x hx).2⟩
      ⟨protoProj q (y/2),(bounds j y hy).2⟩ he
    have hh' : protoProj q (x/2)=protoProj q (y/2) := congrArg Fin.val hh
    exact congrArg Fin.val (pcert.2.2.2.2.1 j ⟨x,small j x hx⟩
      ⟨y,small j y hy⟩ hx hy hh')
  let nt (j : Fin 8) (v : ℕ) := if h : ∃ z∈C0 j, proj q (z/2)=v then
    (Classical.choose h)/2 else 0
  have identified (j : Fin 8) (v : ℕ) (h : ∃ z∈C0 j,proj q (z/2)=v) :
      nt j v<8 ∧ proj q (nt j v)=v := by
    have hZ := Classical.choose_spec h
    rw [show nt j v=(Classical.choose h)/2 from dif_pos h]
    exact ⟨(bounds j _ hZ.1).1,hZ.2⟩
  have known (j : Fin 8) (z : ℕ) (hz : z∈C0 j) : nt j (proj q (z/2))=z/2 := by
    have h : ∃ w∈C0 j,proj q (w/2)=proj q (z/2) := ⟨z,hz,rfl⟩
    rw [show nt j (proj q (z/2))=(Classical.choose h)/2 from dif_pos h,
      hproj j _ z (Classical.choose_spec h).1 hz (Classical.choose_spec h).2]
  have supplied (j : Fin 8) (v : ℕ) (h : (supportMask (norm (g j))).testBit v=true) :
      ∃ z∈C0 j,proj q (z/2)=v := by
    rw [sameVars j,support_bit] at h
    exact (hvar j v).1 h.2
  have get (j : Fin 8) (l : ℕ) (hl : l∈L (g j)) :
      nt j (fw σ (l/2))<8 ∧ proj q (nt j (fw σ (l/2)))=fw σ (l/2) := by
    apply identified
    apply supplied
    rw [support_bit]
    exact ⟨fw_lt _ _,mappedLit (fw σ) B l,List.mem_map_of_mem hl,(mapped_parts ..).1⟩
  let f (w : ℕ) := bw σ (proj q w)
  let C (j : Fin 8) := (L (g j)).map (mappedLit (fun v => nt j (fw σ v)) (fun _ => false))
  have hFold (j : Fin 8) : (C j).map (mappedLit f (fun _ => false))=L (g j) := by
    unfold C
    rw [List.map_map]
    calc
      _ = (L (g j)).map id := by
        apply List.map_congr_left
        intro l hl
        simp only [Function.comp_apply,id_eq]
        have hP := (get j l hl).2
        have hp := mapped_parts (fun v => nt j (fw σ v)) (fun _ => false) l
        have he : f (nt j (fw σ (l/2)))=l/2 := by
          change bw σ (proj q (nt j (fw σ (l/2))))=l/2
          rw [hP,bw_fw σ (hb (g j) l hl)]
        have hs' : mappedLit (fun v => nt j (fw σ v)) (fun _ => false) l % 2=l%2 := by
          rw [mapped_false]
          omega
        rw [mapped_false,hp.1,he,hs']
        omega
      _ = _ := List.map_id _
  have allVar (w : ℕ) (hw : w<8) : ∃ j : Fin 8,∃ l∈C j,l/2=w := by
    obtain ⟨j,z,hz,hv⟩ := fresh w hw
    have hP : proj q w<5 := Nat.mod_lt _ (by decide)
    have hOcc : (supportMask (targets q j.val)).testBit (proj q w)=true :=
      (support_bit _ _).2 ⟨hP,(hvar j _).2 ⟨z,hz,congrArg (proj q) hv⟩⟩
    rw [←sameVars j,support_bit] at hOcc
    obtain ⟨l,hL,he⟩ := hOcc.2
    obtain ⟨t,hT,rfl⟩ := List.mem_map.1 hL
    refine ⟨j,_,List.mem_map_of_mem hT,?_⟩
    rw [(mapped_parts ..).1,←(mapped_parts (fw σ) B t).1,he,←hv,known j z hz,hv]
  have noColor : ¬ ∃ A,∀ j,NAE A (C j) := by
    rintro ⟨A,ha⟩
    let D (j : Fin 8) (v : ℕ) := A (nt j v) != B (bw σ v)
    let A0 (w : ℕ) := (A w != B (bw σ (proj q w))) != signQ q (protoProj q w)
    have hA (j : Fin 8) : NAE A0 (C0 j) := by
      have hD : NAE (D j) (norm (g j)) := by
        apply (mapped_nae ..).2
        have ha' : NAE (fun v => A (nt j (fw σ v)) != false) (L (g j)) := (mapped_nae ..).1 (ha j)
        have he : ∀ l ∈ L (g j), (D j (fw σ (l/2)) != B (l/2)) =
            (A (nt j (fw σ (l/2))) != false) := by
          intro l hl
          unfold D
          rw [bw_fw σ (hb (g j) l hl)]
          have he : ∀ x b : Bool, ((x != b) != b) = (x != false) := by decide
          exact he ..
        exact (eval_eq_of_vars he).2 ha'
      have hc₁ : VBound 5 (norm (g j)) := by
        rintro z hz
        obtain ⟨l,hl,rfl⟩ := List.mem_map.1 hz
        rw [(mapped_parts ..).1]
        exact fw_lt _ _
      have hc₂ : VBound 5 (targets q j.val) := by
        rintro z hz
        obtain ⟨l,hl,rfl⟩ := List.mem_map.1 hz
        rw [(mapped_parts ..).1]
        exact Nat.mod_lt _ (by decide)
      have hh := (profile_equal _ _ hc₁ hc₂ (sameMask j) (D j)).1 hD
      unfold targets at hh
      have hh' := (mapped_nae ..).1 hh
      rw [←hSyntax] at hh'
      have hV := (mapped_nae ..).1 hh'
      apply (eval_eq_of_vars (B := A0) (fun l hl => ?_)).1 hV
      simp only [D,A0,bne_false',proj]
      have hK : nt j (perm q (protoProj q (l/2)))=l/2 := known j l hl
      rw [hK]
    obtain ⟨a,hF⟩ := bits_complete8 (fun w => A0 w.val)
    obtain ⟨j,hJ⟩ := pcert.1 a
    have h := (eval_eq_of_vars (A := A0) (B := fun w => bits a.val w != A0 0)
      (fun l hl => hF ⟨l/2,(bounds j l hl).1⟩)).1 (hA j)
    exact (mono_iff _ _).1 hJ ((complement_nae _ _ _).1 h)
  refine ⟨C,f,g,?_,allVar,noColor,?_,hFold⟩
  · intro j l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hl
    rw [(mapped_parts ..).1]
    exact (get j x hx).1
  · intro j
    obtain ⟨A,ha⟩ := hmin (g j)
    refine ⟨fun w => A (f w) != false,fun k hk => (mapped_nae ..).1 ?_⟩
    rw [hFold]
    exact ha _ (fun he => hk (hgI he))

private theorem naeIndex (A : ℕ → Bool) (L : List ℕ) :
    NAE A L ↔ ∃ p, p<L.length ∧ ∃ q, q<L.length ∧
      (A ((L.getD p 0)/2) != ((L.getD p 0)%2==1)) ≠
      (A ((L.getD q 0)/2) != ((L.getD q 0)%2==1)) := by
  constructor
  · rintro ⟨x,hx,y,hy,hn⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.1 hy
    refine ⟨p,hp,q,hq,?_⟩
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq]
    exact hn
  · rintro ⟨p,hp,q,hq,hn⟩
    rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] at hn
    exact ⟨L[p],List.getElem_mem hp,L[q],List.getElem_mem hq,hn⟩

private theorem imageEven (f : ℕ → ℕ) (l : ℕ) :
    2 * ((2*f (l/2))/2)+(2*f (l/2) % 2+l % 2) % 2=mappedLit f (fun _ => false) l := by
  rw [mapped_false]
  omega

end PEqualNP.Outside.L_lib_26128_aux

theorem PEqualNP.Outside.L_lib_26128 :
    ¬ (¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) →
  bad Cl → minl Cl → n = 5 → Cl.length = n + 3 →
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length)) := by
  intro noFold
  apply noFold
  intro Cl n naeL bad minl img onto sq fold hS hUse hBad hMin hn hLen
  subst n
  have hLen' : Cl.length=8 := hLen
  let L (c : Fin 8) := Cl.getD c.val []
  have hb (c : Fin 8) : L_lib_26128_aux.VBound 5 (L c) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.1 hz
    have hc : c.val<Cl.length := by rw [hLen']; exact c.isLt
    have hh := ((hS c.val hc).2 p hp).1
    change (L c).getD p 0 / 2 < 5 at hh
    rwa [List.getD_eq_getElem _ _ hp] at hh
  have hs (c : Fin 8) : (L c).length=2 ∨ (L c).length=3 :=
    (hS c.val (by rw [hLen']; exact c.isLt)).1
  have hd (c : Fin 8) : ((L c).map (· /2)).Nodup := by
    have hc : c.val<Cl.length := by rw [hLen']; exact c.isLt
    apply List.nodup_iff_injective_get.2
    intro i j he
    have hI : i.val<(L c).length := by simpa using i.isLt
    have hJ : j.val<(L c).length := by simpa using j.isLt
    have hh : (L c).getD i.val 0 / 2=(L c).getD j.val 0 / 2 := by
      rw [List.getD_eq_getElem _ _ hI,List.getD_eq_getElem _ _ hJ]
      simpa only [List.get_eq_getElem,List.getElem_map] using he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (((hS c.val hc).2 j.val hJ).2 i.val h hh)
    · exact h
    · exact False.elim (((hS c.val hc).2 i.val hI).2 j.val h hh.symm)
  have hU (v : ℕ) (hv : v<5) : ∃ c : Fin 8,∃ l∈L c,l/2=v := by
    obtain ⟨c,hc,p,hp,hp'⟩ := hUse v hv
    rw [hLen'] at hc
    exact ⟨⟨c,hc⟩,(Cl.getD c []).getD p 0,
      by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp,hp'⟩
  have hB : ¬ ∃ A,∀ c,L_lib_26128_aux.NAE A (L c) := by
    rintro ⟨A,hA⟩
    apply hBad
    refine ⟨A,fun c hc => ?_⟩
    rw [hLen'] at hc
    exact (L_lib_26128_aux.naeIndex _ _).1 (hA ⟨c,hc⟩)
  have hm (c : Fin 8) : ∃ A,∀ d : Fin 8,d≠c → L_lib_26128_aux.NAE A (L d) := by
    obtain ⟨A,hA⟩ := hMin c.val (by rw [hLen']; exact c.isLt)
    exact ⟨A,fun d hn => (L_lib_26128_aux.naeIndex _ _).2
      (hA d.val (by rw [hLen']; exact d.isLt) (fun he => hn (Fin.ext he)))⟩
  obtain ⟨X,f,g,hX,hY,hNeg,hMinimal,hMap⟩ := L_lib_26128_aux.weave L hb hs hd hU hB hm
  let Cp := List.ofFn X
  have hc : Cp.length=8 := by simp [Cp]
  have row (i : ℕ) (hi : i<Cp.length) : Cp.getD i []=X ⟨i,by omega⟩ := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_ofFn hi
  refine ⟨Cp,fun v => 2*f v,?_,by omega⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro c hcp p hp
    have hi : c<8 := by omega
    rw [row c hcp] at hp ⊢
    rw [hc]
    exact hX ⟨c,hi⟩ _ (by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
  · intro v hv
    rw [hc] at hv
    obtain ⟨c,l,hl,he⟩ := hY v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 hl
    have hcp : c.val<Cp.length := by rw [hc]; exact c.isLt
    refine ⟨c.val,hcp,i,?_,?_⟩
    · rwa [row c.val hcp]
    · rw [row c.val hcp,List.getD_eq_getElem _ _ hi]
      exact he
  · rintro ⟨A,hA⟩
    apply hNeg
    refine ⟨A,fun j => ?_⟩
    have hj : j.val<Cp.length := by rw [hc]; exact j.isLt
    have h := (L_lib_26128_aux.naeIndex _ _).2 (hA j.val hj)
    rwa [row j.val hj] at h
  · intro c h
    obtain ⟨A,hA⟩ := hMinimal ⟨c,by omega⟩
    refine ⟨A,fun d hd hne => (L_lib_26128_aux.naeIndex _ _).1 ?_⟩
    rw [row d hd]
    exact hA ⟨d,by omega⟩ (fun he => hne (congrArg Fin.val he))
  · intro c h
    let j : Fin 8 := ⟨c,by omega⟩
    refine ⟨(g j).val,by rw [hLen']; exact (g j).isLt,?_⟩
    rw [row c h]
    change (X j).map (img (fun v => 2*f v))=L (g j)
    have hEq : img (fun v => 2*f v) =L_lib_26128_aux.mappedLit f (fun _ => false) :=
      funext (L_lib_26128_aux.imageEven f)
    exact hEq.symm ▸ hMap j
