import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_150_aux

open PEqualNP.ProofComplexity

abbrev Row := Fin 4
abbrev Hole := Fin 3
abbrev V := Row × Hole
abbrev C := Clause V

def rowAx (i : Row) : C := (Finset.univ : Finset Hole).image (fun j => ((i, j), true))

def colAx (i k : Row) (j : Hole) : C := {((i, j), false), ((k, j), false)}

def Coll (N : C) : Prop := ∃ (i k : Row) (j : Hole), i ≠ k ∧ N = colAx i k j

def SatOn (a : V → Bool) (A : Finset C) : Prop :=
  ∀ R ∈ A, R ∈ PHP 4 3 → ClauseSat a R

def Absorbs (π : List C) (A : Finset C) : Prop :=
  ∀ a : V → Bool, SatOn a A → ∀ R ∈ π, ClauseSat a R

def Controls (π : List C) (U : Finset C) : Prop :=
  ∀ a : V → Bool, (∀ B ∈ PHP 4 3, ¬ Coll B → ClauseSat a B) →
    (∀ B ∈ U, Coll B → ClauseSat a B) →
    ∀ R ∈ π, ¬ Coll R → ClauseSat a R

theorem satResolve {a : V → Bool} {P N R : C} {v : V}
    (hR : R = P.erase (v, true) ∪ N.erase (v, false))
    (hP : ClauseSat a P) (hN : ClauseSat a N) : ClauseSat a R := by
  obtain ⟨p, hp, hpa⟩ := hP
  by_cases h : p = (v, true)
  · subst p
    obtain ⟨n, hn, hna⟩ := hN
    have hn' : n ≠ (v, false) := by
      intro e
      subst n
      change a v = false at hna
      change a v = true at hpa
      simp [hpa] at hna
    refine ⟨n, ?_, hna⟩
    rw [hR]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hn', hn⟩)
  · refine ⟨p, ?_, hpa⟩
    rw [hR]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hp⟩)

theorem collisionNoPos {N : C} (hN : Coll N) (v : V) : (v, true) ∉ N := by
  obtain ⟨i, k, j, _, rfl⟩ := hN
  simp [colAx]

theorem collisionNonempty {N : C} (hN : Coll N) : N ≠ ∅ := by
  obtain ⟨i, k, j, _, rfl⟩ := hN
  simp [colAx]

theorem collisionPHP {B : C} (hB : Coll B) : B ∈ PHP 4 3 := by
  obtain ⟨i, k, j, hik, rfl⟩ := hB
  exact Or.inr ⟨i, k, j, hik, rfl⟩

theorem emptyUnsat (a : V → Bool) : ¬ ClauseSat a (∅ : C) := by
  rintro ⟨l, hl, _⟩
  simp at hl

theorem phpCases {B : C} : B ∈ PHP 4 3 ↔ (∃ r : Row, B = rowAx r) ∨ Coll B := by
  change ((∃ r : Row, B = rowAx r) ∨ (∃ i k : Row, ∃ j : Hole, i ≠ k ∧ B = colAx i k j)) ↔ _
  rfl

def rowMatch (i : Row) (v : V) : Bool :=
  (v.1 != i) && ((if v.1.val < i.val then v.1.val else v.1.val - 1) == v.2.val)

theorem rowMatch_spec :
    ∀ i : Row,
      (∀ j : Hole, rowMatch i (i, j) = false) ∧
      (∀ r : Row, r ≠ i → ∃ j : Hole, rowMatch i (r, j) = true) ∧
      (∀ r s : Row, ∀ j : Hole, rowMatch i (r, j) = true → rowMatch i (s, j) = true → r = s) := by
  decide +kernel

def colMatch (i k : Row) (j : Hole) (v : V) : Bool :=
  if v.1 == i || v.1 == k then v.2 == j
  else if v.2 == j then false
  else
    let rk := v.1.val - (if i.val < v.1.val then 1 else 0) - (if k.val < v.1.val then 1 else 0)
    let hq := v.2.val - (if j.val < v.2.val then 1 else 0)
    rk == hq

theorem colMatch_spec :
    ∀ i k : Row, ∀ j : Hole, i ≠ k →
      colMatch i k j (i, j) = true ∧
      colMatch i k j (k, j) = true ∧
      (∀ r : Row, ∃ q : Hole, colMatch i k j (r, q) = true) ∧
      (∀ r s : Row, ∀ q : Hole, r ≠ s →
        colMatch i k j (r, q) = true → colMatch i k j (s, q) = true →
        q = j ∧ ((r = i ∧ s = k) ∨ (r = k ∧ s = i))) := by
  decide +kernel

theorem satRowOf {a : V → Bool} {r : Row} {j : Hole} (h : a (r, j) = true) :
    ClauseSat a (rowAx r) :=
  ⟨((r, j), true), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, h⟩

theorem satColOf {a : V → Bool} {r s : Row} {j : Hole}
    (h : ¬ (a (r, j) = true ∧ a (s, j) = true)) : ClauseSat a (colAx r s j) := by
  by_cases hr : a (r, j) = true
  · by_cases hs : a (s, j) = true
    · exact (h ⟨hr, hs⟩).elim
    · exact ⟨((s, j), false), by simp [colAx], Bool.eq_false_iff.mpr hs⟩
  · exact ⟨((r, j), false), by simp [colAx], Bool.eq_false_iff.mpr hr⟩

theorem critical {B : C} (hB : B ∈ PHP 4 3) :
    ∃ a : V → Bool, ¬ ClauseSat a B ∧ ∀ D ∈ PHP 4 3, D ≠ B → ClauseSat a D := by
  rcases phpCases.mp hB with ⟨i, rfl⟩ | ⟨i, k, j, hik, rfl⟩
  · obtain ⟨h0, hrow, hinj⟩ := rowMatch_spec i
    refine ⟨rowMatch i, ?_, ?_⟩
    · rintro ⟨l, hl, hal⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      have := h0 j
      simp [this] at hal
    · intro D hD hne
      rcases phpCases.mp hD with ⟨r, rfl⟩ | ⟨r, s, q, hrs, rfl⟩
      · have hri : r ≠ i := fun e => hne (congrArg rowAx e)
        obtain ⟨j, hj⟩ := hrow r hri
        exact satRowOf hj
      · exact satColOf (fun ⟨hr, hs⟩ => hrs (hinj r s q hr hs))
  · obtain ⟨hi, hk, hrow, hinj⟩ := colMatch_spec i k j hik
    refine ⟨colMatch i k j, ?_, ?_⟩
    · rintro ⟨l, hl, hal⟩
      simp only [colAx, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [hi] at hal
      · simp [hk] at hal
    · intro D hD hne
      rcases phpCases.mp hD with ⟨r, rfl⟩ | ⟨r, s, q, hrs, rfl⟩
      · obtain ⟨q, hq⟩ := hrow r
        exact satRowOf hq
      · apply satColOf
        intro ⟨hr, hs⟩
        obtain ⟨hqj, ⟨hri, hsk⟩ | ⟨hrk, hsi⟩⟩ := hinj r s q hrs hr hs
        · rw [hri, hsk, hqj] at hne; exact hne rfl
        · rw [hrk, hsi, hqj] at hne; exact hne (Finset.pair_comm ((k, j), false) ((i, j), false))

def collisionBank : Finset C :=
  ((Finset.univ : Finset (Row × Row × Hole)).filter (fun p => p.1 < p.2.1)).image
    (fun p => colAx p.1 p.2.1 p.2.2)

theorem mem_collisionBank (B : C) : B ∈ collisionBank ↔ Coll B := by
  unfold collisionBank
  constructor
  · intro hB
    obtain ⟨⟨i, k, j⟩, hp, he⟩ := Finset.mem_image.mp hB
    exact ⟨i, k, j, ne_of_lt (Finset.mem_filter.mp hp).2, he.symm⟩
  · rintro ⟨i, k, j, hik, rfl⟩
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact Finset.mem_image.mpr ⟨(i, k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨(k, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      exact Finset.pair_comm ((k, j), false) ((i, j), false)

theorem collisionBank_card : collisionBank.card = 18 := by decide +kernel

def axiomBank : Finset C :=
  (Finset.univ.image (fun r : Row => rowAx r)) ∪ collisionBank

theorem mem_axiomBank (B : C) : B ∈ axiomBank ↔ B ∈ PHP 4 3 := by
  rw [phpCases]
  simp only [axiomBank, Finset.mem_union, mem_collisionBank, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h

theorem axiomBank_card : axiomBank.card = 22 := by decide +kernel

theorem requiredAxioms {π : List C} {A : Finset C} (hs : Absorbs π A)
    (he : (∅ : C) ∈ π) : axiomBank ⊆ A := by
  classical
  intro B hB
  by_contra hm
  obtain ⟨a, _, hrest⟩ := critical ((mem_axiomBank B).mp hB)
  apply emptyUnsat a (hs a ?_ ∅ he)
  intro D hDA hDP
  exact hrest D hDP (fun e => hm (e ▸ hDA))

theorem requiredCollisions {π : List C} {U : Finset C} (hc : Controls π U)
    (he : (∅ : C) ∈ π) : collisionBank ⊆ U := by
  classical
  intro B hB
  have hcolB : Coll B := (mem_collisionBank B).mp hB
  by_contra hm
  obtain ⟨a, _, hrest⟩ := critical (collisionPHP hcolB)
  have hr : ∀ D ∈ PHP 4 3, ¬ Coll D → ClauseSat a D := by
    intro D hDP hDC
    exact hrest D hDP (fun e => hDC (e.symm ▸ hcolB))
  have hu : ∀ D ∈ U, Coll D → ClauseSat a D := by
    intro D hDU hDC
    exact hrest D (collisionPHP hDC) (fun e => hm (e ▸ hDU))
  exact emptyUnsat a (hc a hr hu ∅ he (fun h => collisionNonempty h rfl))


def fBits : Nat := (((((((((419296182304 + (1047435174304 <<< 48)) + ((9499930791968 + (1256814862368 <<< 48)) <<< 96)) + (((9838159462496 + (1256814805920 <<< 48)) + ((9703874625568 + (1396334707484 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (0 <<< 48)) + ((0 + (8589934592 <<< 48)) <<< 96)) + (((0 + (549755813888 <<< 48)) + ((8796126838784 + (67633152 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((419296719072 + (1047435174304 <<< 48)) + ((13818520691104 + (1116121653792 <<< 48)) <<< 96)) + (((13547937751456 + (1048475894688 <<< 48)) + ((40001648218464 + (1117112025882 <<< 48)) <<< 96)) <<< 192)) + ((((8796093022208 + (279172874242 <<< 48)) + ((8870181208064 + (759303786688 <<< 48)) <<< 96)) + (((9140764147712 + (218137899328 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((962609549344 + (1256815371232 <<< 48)) + ((18774846361632 + (1598181938012 <<< 48)) <<< 96)) + (((5852362761115 + (1326524441948 <<< 48)) + ((19190300865435 + (1462873187355 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (137438957633 <<< 48)) + ((17597555015680 + (4329046144 <<< 48)) <<< 96)) + (((69793218560 + (488553054209 <<< 48)) + ((22546431344832 + (150475670016 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((9560043839648 + (1324444062496 <<< 48)) + ((36158743290400 + (1453142893275 <<< 48)) <<< 96)) + (((22755240620382 + (1320099054234 <<< 48)) + ((9908944151323 + (1186855457753 <<< 48)) <<< 96)) <<< 192)) + ((((17868188024833 + (626093732036 <<< 48)) + ((13747167428800 + (696053694723 <<< 48)) <<< 96)) + (((13540975181824 + (487580250438 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) + (((((((15569256544 + (1256815391392 <<< 48)) + ((5108259677083 + (1326524486300 <<< 48)) <<< 96)) + (((18504263401824 + (1124661777500 <<< 48)) + ((18716780717019 + (1259935958427 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (2147487809 <<< 48)) + ((69793218560 + (488553054209 <<< 48)) <<< 96)) + (((17935783690240 + (274911993856 <<< 48)) + ((22411139887104 + (826933019136 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((9289460883872 + (1189152604768 <<< 48)) + ((22552303391454 + (914224620570 <<< 48)) <<< 96)) + (((35955806077600 + (641394062235 <<< 48)) + ((9638361219739 + (1186855449689 <<< 48)) <<< 96)) <<< 192)) + ((((17665250820097 + (490802262212 <<< 48)) + ((13405683712000 + (419934523590 <<< 48)) <<< 96)) + (((13408938766336 + (560762208771 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((9634081407008 + (1396334711644 <<< 48)) + ((10325555475355 + (1462873715735 <<< 48)) <<< 96)) + (((9919681061851 + (1259936482775 <<< 48)) + ((18709315384276 + (907648500762 <<< 48)) <<< 96)) <<< 192)) + ((((69793218563 + (349100834820 <<< 48)) + ((22135289679936 + (564856643976 <<< 48)) <<< 96)) + (((22473518354496 + (970731053448 <<< 48)) + ((4956561096965 + (279426384130 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((31624331613535 + (837938381854 <<< 48)) + ((14374636647193 + (904394507035 <<< 48)) <<< 96)) + (((13968762257881 + (701457286171 <<< 48)) + ((22548882703126 + (1047251194962 <<< 48)) <<< 96)) <<< 192)) + ((((13961932836929 + (767944315207 <<< 48)) + ((5157250417154 + (694897111308 <<< 48)) <<< 96)) + (((4616084553986 + (491959894476 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) <<< 3072)) + ((((((((419296719072 + (1047435174304 <<< 48)) + ((5029943861408 + (1324444332511 <<< 48)) <<< 96)) + (((5232881050016 + (1189152846559 <<< 48)) + ((5515242198367 + (837939938077 <<< 48)) <<< 96)) <<< 192)) + ((((13543105626112 + (349049983041 <<< 48)) + ((556298928128 + (143965552704 <<< 48)) <<< 96)) + (((421007458304 + (414548496384 <<< 48)) + ((17871392473088 + (279207240065 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((9703942283680 + (1117161837408 <<< 48)) + ((14025719836768 + (1181570098016 <<< 48)) <<< 96)) + (((13619845403104 + (843341419424 <<< 48)) + ((22897998209696 + (1186922566747 <<< 48)) <<< 96)) <<< 192)) + ((((4816923537601 + (488636956933 <<< 48)) + ((13676350816327 + (557407305733 <<< 48)) <<< 96)) + (((13270476394759 + (489761538565 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((9767292789152 + (1116121895264 <<< 48)) + ((18566523691552 + (1453143941853 <<< 48)) <<< 96)) + (((9500904411870 + (914225398494 <<< 48)) + ((31899176956697 + (904393462491 <<< 48)) <<< 96)) <<< 192)) + ((((17940179845121 + (418843480325 <<< 48)) + ((22409143136320 + (695987101894 <<< 48)) <<< 96)) + (((421041541377 + (558530830727 <<< 48)) + ((57662235517376 + (423122710790 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((18568755048544 + (1181569827230 <<< 48)) + ((18498878219104 + (914090939163 <<< 48)) <<< 96)) + (((13963408998944 + (977458217692 <<< 48)) + ((62413829366431 + (912027345555 <<< 48)) <<< 96)) <<< 192)) + ((((17944507855041 + (490884833539 <<< 48)) + ((13612010717576 + (622905020680 <<< 48)) <<< 96)) + (((214883397956 + (283535753672 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) + (((((((9361418379680 + (1048476144224 <<< 48)) + ((9906778845534 + (1320099820062 <<< 48)) <<< 96)) + (((18363586478752 + (641395110813 <<< 48)) + ((31628594037209 + (701456233563 <<< 48)) <<< 96)) <<< 192)) + ((((17872534110209 + (418843476293 <<< 48)) + ((556333023297 + (558530846855 <<< 48)) <<< 96)) + (((22409143128256 + (560695619974 <<< 48)) + ((57594589770368 + (693705654470 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((18501109289440 + (843341128478 <<< 48)) + ((14031054733856 + (977458213660 <<< 48)) <<< 96)) + (((18431232496288 + (1319965344603 <<< 48)) + ((62616766555039 + (1182610269075 <<< 48)) <<< 96)) <<< 192)) + ((((18147445059777 + (626176311427 <<< 48)) + ((553112064452 + (554118705416 <<< 48)) <<< 96)) + (((13544364990728 + (284676342088 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((18430141419872 + (1117113311644 <<< 48)) + ((27573037343515 + (1186854404891 <<< 48)) <<< 96)) + (((27437745881755 + (1186854388763 <<< 48)) + ((9982882136854 + (1047251943954 <<< 48)) <<< 96)) <<< 192)) + ((((22409126346752 + (139804549257 <<< 48)) + ((18220476817798 + (489795907974 <<< 48)) <<< 96)) + (((18220476817798 + (557441638854 <<< 48)) + ((698069053897 + (134234375 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((27575217595040 + (1186922287963 <<< 48)) + ((18565317059231 + (912029959130 <<< 48)) <<< 96)) + (((18294734103455 + (1182612910874 <<< 48)) + ((768063624020 + (436253396 <<< 48)) <<< 96)) <<< 192)) + ((((22548680028357 + (767910494467 <<< 48)) + ((966502670662 + (83923589 <<< 48)) <<< 96)) + (((290045317510 + (83927621 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) <<< 3072)) <<< 6144)) + (((((((((0 + (0 <<< 48)) + ((69809995776 + (137438953472 <<< 48)) <<< 96)) + (((69809995776 + (2147483648 <<< 48)) + ((8796160131075 + (349100314688 <<< 48)) <<< 96)) <<< 192)) + ((((524288 + (0 <<< 48)) + ((0 + (524288 <<< 48)) <<< 96)) + (((0 + (524288 <<< 48)) + ((22199612211200 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((69809995776 + (349050786112 <<< 48)) + ((4746023534593 + (418844266758 <<< 48)) <<< 96)) + (((4678377799681 + (418844262726 <<< 48)) + ((139737694208 + (139805876616 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (139653820608 <<< 48)) + ((0 + (487529918469 <<< 48)) <<< 96)) + (((0 + (419884171461 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((0 + (8589934592 <<< 48)) + ((8798240768000 + (4329570624 <<< 48)) <<< 96)) + (((8796109799424 + (488552534080 <<< 48)) + ((22409127399488 + (564856627654 <<< 48)) <<< 96)) <<< 192)) + ((((8796093022208 + (0 <<< 48)) + ((17593260048384 + (348983918656 <<< 48)) <<< 96)) + (((22058952032256 + (209380966464 <<< 48)) + ((26737279500352 + (213709512832 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((4399120252928 + (143965323654 <<< 48)) + ((18007825068096 + (695987364233 <<< 48)) <<< 96)) + (((9210675347521 + (558530331016 <<< 48)) + ((31273905840518 + (489795129929 <<< 48)) <<< 96)) <<< 192)) + ((((4398046511104 + (142926160130 <<< 48)) + ((17870369849664 + (622838169926 <<< 48)) <<< 96)) + (((8935763345408 + (280313999552 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) + (((((((0 + (549755813888 <<< 48)) + ((8796109799424 + (488552534080 <<< 48)) <<< 96)) + (((8933532237824 + (274912530432 <<< 48)) + ((22409127399488 + (970731057286 <<< 48)) <<< 96)) <<< 192)) + ((((8796093022208 + (0 <<< 48)) + ((21991306297344 + (209380970496 <<< 48)) <<< 96)) + (((17660905783296 + (348983922688 <<< 48)) + ((26737279504384 + (484292436352 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((4466765987840 + (414548255238 <<< 48)) + ((8940092395777 + (558530322952 <<< 48)) <<< 96)) + (((17804887855296 + (560695894409 <<< 48)) + ((31206260105606 + (557440864841 <<< 48)) <<< 96)) <<< 192)) + ((((4398046511104 + (345863372930 <<< 48)) + ((8935763345408 + (347959734464 <<< 48)) <<< 96)) + (((17802724134912 + (284609499398 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((8796093284352 + (67633154 <<< 48)) + ((13752485806272 + (150476194176 <<< 48)) <<< 96)) + (((13752485818368 + (826933535232 <<< 48)) + ((31065533071621 + (279424827914 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (1323200 <<< 48)) + ((22404697686080 + (213709771074 <<< 48)) <<< 96)) + (((22134114750464 + (484292710722 <<< 48)) + ((349085397440 + (50352455 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((13612915621888 + (279207493890 <<< 48)) + ((22200787706304 + (423124824457 <<< 48)) <<< 96)) + (((22268433429120 + (693707760073 <<< 48)) + ((279292965321 + (134259336 <<< 48)) <<< 96)) <<< 192)) + ((((418810429440 + (349034533186 <<< 48)) + ((484341985476 + (33575111 <<< 48)) <<< 96)) + (((213759045828 + (33567047 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) <<< 3072)) + ((((((((33554432 + (279173398528 <<< 48)) + ((26597725831169 + (626093211715 <<< 48)) <<< 96)) + (((26597725831169 + (490801729795 <<< 48)) + ((13543223857217 + (767944340164 <<< 48)) <<< 96)) <<< 192)) + ((((4607426166784 + (139653545984 <<< 48)) + ((17733953519616 + (142925365248 <<< 48)) <<< 96)) + (((17869244989440 + (345862569984 <<< 48)) + ((22339232989184 + (349033226627 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((9075350057153 + (488636703111 <<< 48)) + ((4539831038145 + (490885632520 <<< 48)) <<< 96)) + (((4675122507969 + (626177114440 <<< 48)) + ((9075317289157 + (767911297542 <<< 48)) <<< 96)) <<< 192)) + ((((17731823079488 + (349067812995 <<< 48)) + ((9141905809408 + (279240790080 <<< 48)) <<< 96)) + (((8938968580480 + (279240773952 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((9142911631360 + (759303770432 <<< 48)) + ((9350194659520 + (696053956803 <<< 48)) <<< 96)) + (((13541059067904 + (419934515521 <<< 48)) + ((26873813025282 + (694895816900 <<< 48)) <<< 96)) <<< 192)) + ((((13400381849600 + (487529119744 <<< 48)) + ((13474487599424 + (622838431941 <<< 48)) <<< 96)) + (((4607426166784 + (347959992453 <<< 48)) + ((346936586436 + (33583301 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((18142026285127 + (557407039558 <<< 48)) + ((9144120656264 + (622905286987 <<< 48)) <<< 96)) + (((13679605862852 + (554117923016 <<< 48)) + ((629297406278 + (83943688 <<< 48)) <<< 96)) <<< 192)) + ((((13538811469824 + (279240528004 <<< 48)) + ((209430790273 + (151007427 <<< 48)) <<< 96)) + (((207265730625 + (100667586 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) + (((((((9007620161536 + (218137907264 <<< 48)) + ((13405767598080 + (487580258497 <<< 48)) <<< 96)) + (((9079611731968 + (560762466819 <<< 48)) + ((26670875836674 + (491958579908 <<< 48)) <<< 96)) <<< 192)) + ((((13197444644864 + (419883384832 <<< 48)) + ((4607426166784 + (280314257541 <<< 48)) <<< 96)) + (((13542133354496 + (284609753349 <<< 48)) + ((211645116612 + (33567173 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((17600860393735 + (489761280454 <<< 48)) + ((13476668666180 + (283534963208 <<< 48)) <<< 96)) + (((9076474929416 + (284676608395 <<< 48)) + ((696943137158 + (83903368 <<< 48)) <<< 96)) <<< 192)) + ((((13268228505984 + (279240515908 <<< 48)) + ((71974260801 + (100675650 <<< 48)) <<< 96)) + (((209430782209 + (151007427 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) + ((((((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) + (((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) + (((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) + (((((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) + (((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) + ((((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) + (((0 + (0 <<< 48)) + ((0 + (0 <<< 48)) <<< 96)) <<< 192)) <<< 384)) <<< 768)) <<< 1536)) <<< 3072)) <<< 6144)) <<< 12288))

def fVal (c : Nat) : Nat := (fBits >>> (6 * c)) &&& 63

def pLut (p : Fin 24) : Nat :=
  match p.val with
  | 0 => 1070935975390360080
  | 1 => 1070860917687202320
  | 2 => 1061403209575322640
  | 3 => 1061290623020586000
  | 4 => 1042262620242090000
  | 5 => 1042225091390511120
  | 6 => 1003380950171922720
  | 7 => 1003305892468764960
  | 8 => 989081801449366560
  | 9 => 988950450468840480
  | 10 => 969941212116133920
  | 11 => 969884918838765600
  | 12 => 858738133920010560
  | 13 => 858625547365273920
  | 14 => 853971751012491840
  | 15 => 853840400031965760
  | 16 => 825260867012642880
  | 17 => 825242102586853440
  | 18 => 569377443713028480
  | 19 => 569339914861449600
  | 20 => 564611060805509760
  | 21 => 564554767528141440
  | 22 => 555040766138893440
  | _ => 555022001713104000


def mapNib (lut nib : Nat) : Nat := (lut >>> (4 * nib)) &&& 15

def pack3 (n0 n1 n2 : Nat) : Nat := n0 ||| (n1 <<< 4) ||| (n2 <<< 8)

def nib (c : Nat) (j : Hole) : Nat := (c >>> (4 * j.val)) &&& 15

def bitIn (m : Nat) (p : Row) : Bool := ((m >>> p.val) &&& 1) == 1

def is3 (x : Nat) : Bool := x == 7 || x == 11 || x == 13 || x == 14

def isReach3 (c0 c1 c2 : Nat) : Bool :=
  c0 != 15 && c1 != 15 && c2 != 15 && !(is3 c0 && is3 c1 && is3 c2)

def isReach (c : Nat) : Bool :=
  c < 4096 && isReach3 (c &&& 15) ((c >>> 4) &&& 15) ((c >>> 8) &&& 15)

def no15 (c : Nat) : Bool :=
  c < 4096 && (c &&& 15) < 15 && ((c >>> 4) &&& 15) < 15 && ((c >>> 8) &&& 15) < 15

def applyH6 (ht n0 n1 n2 : Nat) : Nat :=
  match ht with
  | 0 => pack3 n0 n1 n2
  | 1 => pack3 n0 n2 n1
  | 2 => pack3 n1 n0 n2
  | 3 => pack3 n1 n2 n0
  | 4 => pack3 n2 n0 n1
  | _ => pack3 n2 n1 n0

def actG3 (p : Fin 24) (h : Fin 6) (n0 n1 n2 : Nat) : Nat :=
  let lut := pLut p
  applyH6 h.val (mapNib lut n0) (mapNib lut n1) (mapNib lut n2)

def actG (p : Fin 24) (h : Fin 6) (c : Nat) : Nat :=
  actG3 p h (c &&& 15) ((c >>> 4) &&& 15) ((c >>> 8) &&& 15)


def compPNat (p1 p2 : Fin 24) : Nat :=
  match p1.val with
  | 0 => if p2.val < 12 then (407901468851537952 >>> (5 * p2.val)) &&& 31 else (854193664183220652 >>> (5 * (p2.val - 12))) &&& 31
  | 1 => if p2.val < 12 then (333664609412222977 >>> (5 * p2.val)) &&& 31 else (631047566933021298 >>> (5 * (p2.val - 12))) &&& 31
  | 2 => if p2.val < 12 then (631047566276984930 >>> (5 * p2.val)) &&& 31 else (779956804605223142 >>> (5 * (p2.val - 12))) &&& 31
  | 3 => if p2.val < 12 then (556810706801005635 >>> (5 * p2.val)) &&& 31 else (407901469405862483 >>> (5 * (p2.val - 12))) &&& 31
  | 4 => if p2.val < 12 then (854193663665767588 >>> (5 * p2.val)) &&& 31 else (556810707078064327 >>> (5 * (p2.val - 12))) &&& 31
  | 5 => if p2.val < 12 then (779956804226452613 >>> (5 * p2.val)) &&& 31 else (333664609827864973 >>> (5 * (p2.val - 12))) &&& 31
  | 6 => if p2.val < 12 then (184755371601338598 >>> (5 * p2.val)) &&& 31 else (819218270138053102 >>> (5 * (p2.val - 12))) &&& 31
  | 7 => if p2.val < 12 then (110518512162023623 >>> (5 * p2.val)) &&& 31 else (596072172887853748 >>> (5 * (p2.val - 12))) &&& 31
  | 8 => if p2.val < 12 then (596072172472211752 >>> (5 * p2.val)) &&& 31 else (705613396552288288 >>> (5 * (p2.val - 12))) &&& 31
  | 9 => if p2.val < 12 then (482467299163712777 >>> (5 * p2.val)) &&& 31 else (184755371878604437 >>> (5 * (p2.val - 12))) &&& 31
  | 10 => if p2.val < 12 then (819218269860994410 >>> (5 * p2.val)) &&& 31 else (482467299025129473 >>> (5 * (p2.val - 12))) &&& 31
  | 11 => if p2.val < 12 then (705613396589159755 >>> (5 * p2.val)) &&& 31 else (110518512300606927 >>> (5 * (p2.val - 12))) &&& 31
  | 12 => if p2.val < 12 then (149779977796565420 >>> (5 * p2.val)) &&& 31 else (744874862085118248 >>> (5 * (p2.val - 12))) &&& 31
  | 13 => if p2.val < 12 then (36175104524730765 >>> (5 * p2.val)) &&& 31 else (372926075360595702 >>> (5 * (p2.val - 12))) &&& 31
  | 14 => if p2.val < 12 then (372926075222012398 >>> (5 * p2.val)) &&& 31 else (670638002507120738 >>> (5 * (p2.val - 12))) &&& 31
  | 15 => if p2.val < 12 then (259321201913513423 >>> (5 * p2.val)) &&& 31 else (149779977833436887 >>> (5 * (p2.val - 12))) &&& 31
  | 16 => if p2.val < 12 then (744874862223701552 >>> (5 * p2.val)) &&& 31 else (259321201497871427 >>> (5 * (p2.val - 12))) &&& 31
  | 17 => if p2.val < 12 then (670638002784386577 >>> (5 * p2.val)) &&& 31 else (36175104247672073 >>> (5 * (p2.val - 12))) &&& 31
  | 18 => if p2.val < 12 then (75436570159272562 >>> (5 * p2.val)) &&& 31 else (521728764557860202 >>> (5 * (p2.val - 12))) &&& 31
  | 19 => if p2.val < 12 then (1199710719957587 >>> (5 * p2.val)) &&& 31 else (298582667307660848 >>> (5 * (p2.val - 12))) &&& 31
  | 20 => if p2.val < 12 then (298582667584719540 >>> (5 * p2.val)) &&& 31 else (447491904979862692 >>> (5 * (p2.val - 12))) &&& 31
  | 21 => if p2.val < 12 then (224345808108740245 >>> (5 * p2.val)) &&& 31 else (75436569780502033 >>> (5 * (p2.val - 12))) &&& 31
  | 22 => if p2.val < 12 then (521728764973502198 >>> (5 * p2.val)) &&& 31 else (224345807452703877 >>> (5 * (p2.val - 12))) &&& 31
  | _ => if p2.val < 12 then (447491905534187223 >>> (5 * p2.val)) &&& 31 else (1199710202504523 >>> (5 * (p2.val - 12))) &&& 31

theorem compPNat_lt : ∀ p1 p2 : Fin 24, compPNat p1 p2 < 24 := by decide +kernel

def compP (p1 p2 : Fin 24) : Fin 24 := ⟨compPNat p1 p2, compPNat_lt p1 p2⟩

def invP (p : Fin 24) : Fin 24 :=
  match p.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨7, by decide⟩
  | 8 => ⟨12, by decide⟩
  | 9 => ⟨18, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨19, by decide⟩
  | 12 => ⟨8, by decide⟩
  | 13 => ⟨10, by decide⟩
  | 14 => ⟨14, by decide⟩
  | 15 => ⟨20, by decide⟩
  | 16 => ⟨16, by decide⟩
  | 17 => ⟨22, by decide⟩
  | 18 => ⟨9, by decide⟩
  | 19 => ⟨11, by decide⟩
  | 20 => ⟨15, by decide⟩
  | 21 => ⟨21, by decide⟩
  | 22 => ⟨17, by decide⟩
  | _ => ⟨23, by decide⟩

def compHNat (h1 h2 : Fin 6) : Nat :=
  match h1.val with
  | 0 => (181896 >>> (3 * h2.val)) &&& 7
  | 1 => (152769 >>> (3 * h2.val)) &&& 7
  | 2 => (104994 >>> (3 * h2.val)) &&& 7
  | 3 => (67691 >>> (3 * h2.val)) &&& 7
  | 4 => (45396 >>> (3 * h2.val)) &&& 7
  | _ => (8989 >>> (3 * h2.val)) &&& 7

theorem compHNat_lt : ∀ h1 h2 : Fin 6, compHNat h1 h2 < 6 := by decide +kernel

def compH (h1 h2 : Fin 6) : Fin 6 := ⟨compHNat h1 h2, compHNat_lt h1 h2⟩

def invH (h : Fin 6) : Fin 6 :=
  match h.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => ⟨5, by decide⟩


theorem compP_invR : ∀ p1 p2 : Fin 24, compP (compP p1 p2) (invP p2) = p1 := by decide +kernel
theorem compP_invL : ∀ p1 p2 : Fin 24, compP (compP p1 (invP p2)) p2 = p1 := by decide +kernel
theorem compH_invR : ∀ h1 h2 : Fin 6, compH (compH h1 h2) (invH h2) = h1 := by decide +kernel
theorem compH_invL : ∀ h1 h2 : Fin 6, compH (compH h1 (invH h2)) h2 = h1 := by decide +kernel

theorem mapNib_lt15 : ∀ p : Fin 24, ∀ x : Fin 15, mapNib (pLut p) x.val < 15 := by decide +kernel

theorem mapNib_comp : ∀ p1 p2 : Fin 24, ∀ x : Fin 15,
    mapNib (pLut p1) (mapNib (pLut p2) x.val) = mapNib (pLut (compP p1 p2)) x.val := by
  decide +kernel

theorem nib_pack3 : ∀ a b c : Fin 15,
    (pack3 a.val b.val c.val &&& 15) = a.val ∧
    ((pack3 a.val b.val c.val >>> 4) &&& 15) = b.val ∧
    ((pack3 a.val b.val c.val >>> 8) &&& 15) = c.val ∧
    pack3 a.val b.val c.val < 4096 := by
  decide +kernel

def hCoord (h : Fin 6) (q : Fin 3) : Fin 3 :=
  match h.val, q.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

theorem hCoord_comp : ∀ h1 h2 : Fin 6, ∀ q : Fin 3,
    hCoord (compH h1 h2) q = hCoord h2 (hCoord h1 q) := by
  decide +kernel

theorem applyH6_eq_pack3 (h : Fin 6) (a : Fin 3 → Nat) :
    applyH6 h.val (a 0) (a 1) (a 2) = pack3 (a (hCoord h 0)) (a (hCoord h 1)) (a (hCoord h 2)) := by
  fin_cases h <;> rfl

theorem actG_no15 (p : Fin 24) (h : Fin 6) (c : Nat) (hc : no15 c = true) :
    no15 (actG p h c) = true := by
  simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  obtain ⟨⟨⟨_, h0⟩, h1⟩, h2⟩ := hc
  let a : Fin 3 → Nat := fun q =>
    match q.val with
    | 0 => mapNib (pLut p) (c &&& 15)
    | 1 => mapNib (pLut p) ((c >>> 4) &&& 15)
    | _ => mapNib (pLut p) ((c >>> 8) &&& 15)
  have ha : ∀ q : Fin 3, a q < 15 := by
    intro q
    fin_cases q
    · exact mapNib_lt15 p ⟨c &&& 15, h0⟩
    · exact mapNib_lt15 p ⟨(c >>> 4) &&& 15, h1⟩
    · exact mapNib_lt15 p ⟨(c >>> 8) &&& 15, h2⟩
  have hact : actG p h c = pack3 (a (hCoord h 0)) (a (hCoord h 1)) (a (hCoord h 2)) := by
    change applyH6 h.val (a 0) (a 1) (a 2) = _
    exact applyH6_eq_pack3 h a
  rw [hact]
  have hp := nib_pack3 ⟨a (hCoord h 0), ha _⟩ ⟨a (hCoord h 1), ha _⟩ ⟨a (hCoord h 2), ha _⟩
  exact ⟨⟨⟨hp.2.2.2, by rw [hp.1]; exact ha _⟩, by rw [hp.2.1]; exact ha _⟩, by rw [hp.2.2.1]; exact ha _⟩

theorem actG_comp (p1 p2 : Fin 24) (h1 h2 : Fin 6) (c : Nat) (hc : no15 c = true) :
    actG p1 h1 (actG p2 h2 c) = actG (compP p1 p2) (compH h1 h2) c := by
  simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_, h0⟩, h1c⟩, h2c⟩ := hc
  let b : Fin 3 → Nat := fun q =>
    match q.val with
    | 0 => c &&& 15
    | 1 => (c >>> 4) &&& 15
    | _ => (c >>> 8) &&& 15
  have hb : ∀ q : Fin 3, b q < 15 := by
    intro q; fin_cases q <;> assumption
  let a2 : Fin 3 → Nat := fun q => mapNib (pLut p2) (b q)
  have ha2 : ∀ q : Fin 3, a2 q < 15 := fun q => mapNib_lt15 p2 ⟨b q, hb q⟩
  have hinner : actG p2 h2 c = pack3 (a2 (hCoord h2 0)) (a2 (hCoord h2 1)) (a2 (hCoord h2 2)) := by
    change applyH6 h2.val (a2 0) (a2 1) (a2 2) = _
    exact applyH6_eq_pack3 h2 a2
  rw [hinner]
  have hp := nib_pack3 ⟨a2 (hCoord h2 0), ha2 _⟩ ⟨a2 (hCoord h2 1), ha2 _⟩ ⟨a2 (hCoord h2 2), ha2 _⟩
  unfold actG actG3
  rw [hp.1, hp.2.1, hp.2.2.1]
  let a1 : Fin 3 → Nat := fun q => mapNib (pLut p1) (a2 (hCoord h2 q))
  change applyH6 h1.val (a1 0) (a1 1) (a1 2) = _
  rw [applyH6_eq_pack3 h1 a1]
  let a12 : Fin 3 → Nat := fun q => mapNib (pLut (compP p1 p2)) (b q)
  change _ = applyH6 (compH h1 h2).val (a12 0) (a12 1) (a12 2)
  rw [applyH6_eq_pack3 (compH h1 h2) a12]
  have heq : ∀ q : Fin 3, a1 (hCoord h1 q) = a12 (hCoord (compH h1 h2) q) := by
    intro q
    rw [hCoord_comp h1 h2 q]
    exact mapNib_comp p1 p2 ⟨b (hCoord h2 (hCoord h1 q)), hb _⟩
  rw [heq 0, heq 1, heq 2]

theorem and15_lt (x : Nat) : (x &&& 15) < 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem and1_lt (x : Nat) : (x &&& 1) < 2 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem isReach_no15 {c : Nat} (hc : isReach c = true) : no15 c = true := by
  simp only [isReach, isReach3, no15, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc ⊢
  obtain ⟨hlt, ⟨⟨⟨h0, h1⟩, h2⟩, _⟩⟩ := hc
  have hm0 : (c &&& 15) < 16 := and15_lt c
  have hm1 : ((c >>> 4) &&& 15) < 16 := and15_lt (c >>> 4)
  have hm2 : ((c >>> 8) &&& 15) < 16 := and15_lt (c >>> 8)
  exact ⟨⟨⟨hlt, by omega⟩, by omega⟩, by omega⟩


def hElem (t : Fin 4) : Fin 24 × Fin 6 :=
  match t.val with
  | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1 => (⟨6, by decide⟩, ⟨0, by decide⟩)
  | 2 => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | _ => (⟨7, by decide⟩, ⟨1, by decide⟩)

def reps36 (k : Fin 36) : Fin 24 × Fin 6 :=
  match k.val with
  | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 3 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 4 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 5 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 6 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 7 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | 8 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 9 => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | 10 => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | 11 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 12 => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | 13 => (⟨4, by decide⟩, ⟨2, by decide⟩)
  | 14 => (⟨4, by decide⟩, ⟨4, by decide⟩)
  | 15 => (⟨5, by decide⟩, ⟨0, by decide⟩)
  | 16 => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | 17 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 18 => (⟨12, by decide⟩, ⟨0, by decide⟩)
  | 19 => (⟨12, by decide⟩, ⟨2, by decide⟩)
  | 20 => (⟨12, by decide⟩, ⟨4, by decide⟩)
  | 21 => (⟨13, by decide⟩, ⟨0, by decide⟩)
  | 22 => (⟨13, by decide⟩, ⟨2, by decide⟩)
  | 23 => (⟨13, by decide⟩, ⟨4, by decide⟩)
  | 24 => (⟨16, by decide⟩, ⟨0, by decide⟩)
  | 25 => (⟨16, by decide⟩, ⟨2, by decide⟩)
  | 26 => (⟨16, by decide⟩, ⟨4, by decide⟩)
  | 27 => (⟨18, by decide⟩, ⟨0, by decide⟩)
  | 28 => (⟨18, by decide⟩, ⟨2, by decide⟩)
  | 29 => (⟨18, by decide⟩, ⟨4, by decide⟩)
  | 30 => (⟨19, by decide⟩, ⟨0, by decide⟩)
  | 31 => (⟨19, by decide⟩, ⟨2, by decide⟩)
  | 32 => (⟨19, by decide⟩, ⟨4, by decide⟩)
  | 33 => (⟨22, by decide⟩, ⟨0, by decide⟩)
  | 34 => (⟨22, by decide⟩, ⟨2, by decide⟩)
  | _ => (⟨22, by decide⟩, ⟨4, by decide⟩)

def cosetMap (x : Fin 4 × Fin 36) : Fin 24 × Fin 6 :=
  (compP (hElem x.1).1 (reps36 x.2).1, compH (hElem x.1).2 (reps36 x.2).2)

def cosetInvRow (p : Fin 24) : Nat :=
  match p.val with
  | 0 => 84672260426496
  | 1 => 81386560309251
  | 2 => 94593786270726
  | 3 => 97905256584969
  | 4 => 88022386036236
  | 5 => 91333856350479
  | 6 => 124409904197412
  | 7 => 121124204080167
  | 8 => 134331430041642
  | 9 => 137642900355885
  | 10 => 127760029807152
  | 11 => 131071500121395
  | 12 => 111138252743442
  | 13 => 114449723057685
  | 14 => 150875896514358
  | 15 => 154187366828601
  | 16 => 117761193371928
  | 17 => 157498837142844
  | 18 => 101281152391707
  | 19 => 104592622705950
  | 20 => 141018796162623
  | 21 => 144330266476866
  | 22 => 107904093020193
  | _ => 147641736791109


def cosetInvCode (g : Fin 24 × Fin 6) : Nat :=
  (cosetInvRow g.1 >>> (8 * g.2.val)) &&& 255

theorem cosetInv_lt : ∀ g : Fin 24 × Fin 6, cosetInvCode g < 144 := by decide +kernel

def cosetInv (g : Fin 24 × Fin 6) : Fin 4 × Fin 36 :=
  (⟨cosetInvCode g / 36, by have := cosetInv_lt g; omega⟩,
   ⟨cosetInvCode g % 36, Nat.mod_lt _ (by decide)⟩)

theorem cosetMap_left_inv : ∀ x : Fin 4 × Fin 36, cosetInv (cosetMap x) = x := by decide +kernel
theorem cosetMap_right_inv : ∀ g : Fin 24 × Fin 6, cosetMap (cosetInv g) = g := by decide +kernel

def checkRange (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => P k && checkRange P k

theorem checkRange_sound {P : Nat → Bool} {n : Nat} (h : checkRange P n = true) :
    ∀ x, x < n → P x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro x hx
    by_cases hxk : x = k
    · exact hxk ▸ h.1
    · exact ih h.2 x (by omega)

set_option maxRecDepth 20000 in
theorem fVal_hElem_check :
    checkRange (fun c => !no15 c ||
      (fVal (actG (hElem 0).1 (hElem 0).2 c) == fVal c &&
       fVal (actG (hElem 1).1 (hElem 1).2 c) == fVal c &&
       fVal (actG (hElem 2).1 (hElem 2).2 c) == fVal c &&
       fVal (actG (hElem 3).1 (hElem 3).2 c) == fVal c)) 4096 = true := by
  decide +kernel

theorem fVal_hElem (c : Nat) (hlt : c < 4096) (hc : no15 c = true) (t : Fin 4) :
    fVal (actG (hElem t).1 (hElem t).2 c) = fVal c := by
  have h := checkRange_sound fVal_hElem_check c hlt
  simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  fin_cases t
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

set_option maxRecDepth 20000 in
theorem fVal_le_32_check : checkRange (fun c => decide (fVal c ≤ 32)) 4096 = true := by
  decide +kernel

theorem fVal_le_32 (c : Nat) (hlt : c < 4096) : fVal c ≤ 32 :=
  of_decide_eq_true (checkRange_sound fVal_le_32_check c hlt)

theorem actG_zero : ∀ g : Fin 24 × Fin 6, actG g.1 g.2 0 = 0 := by decide +kernel

theorem fVal_zero : fVal 0 = 32 := by decide +kernel

def maxOver (g : Fin 24 × Fin 6) : List Nat → Nat
  | [] => 0
  | x :: xs => max (fVal (actG g.1 g.2 x)) (maxOver g xs)

theorem le_maxOver {g : Fin 24 × Fin 6} {x : Nat} {L : List Nat} (hx : x ∈ L) :
    fVal (actG g.1 g.2 x) ≤ maxOver g L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact le_trans (ih hx) (Nat.le_max_right _ _)

def Psi144 (L : List Nat) : Nat :=
  ∑ g : Fin 24 × Fin 6, maxOver g L

def deltaTerm (g : Fin 24 × Fin 6) (c d e : Nat) : Nat :=
  fVal (actG g.1 g.2 e) - max (fVal (actG g.1 g.2 c)) (fVal (actG g.1 g.2 d))

def delta144 (c d e : Nat) : Nat :=
  ∑ g : Fin 24 × Fin 6, deltaTerm g c d e

def delta36 (c d e : Nat) : Nat :=
  ∑ k : Fin 36, deltaTerm (reps36 k) c d e

theorem Psi144_cons_le {L : List Nat} {c d e : Nat} (hc : c ∈ L) (hd : d ∈ L) :
    Psi144 (e :: L) ≤ Psi144 L + delta144 c d e := by
  unfold Psi144 delta144
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have h1 := le_maxOver (g := g) hc
  have h2 := le_maxOver (g := g) hd
  change max (fVal (actG g.1 g.2 e)) (maxOver g L) ≤ maxOver g L + deltaTerm g c d e
  unfold deltaTerm
  omega

def initBoxes : List Nat := [273, 546, 1092, 2184]

theorem Psi144_init : Psi144 initBoxes = 0 := by decide +kernel

theorem initBoxes_reach : ∀ x ∈ initBoxes, isReach x = true := by decide +kernel

theorem Psi144_zero_le {L : List Nat} (h0 : 0 ∈ L) : 4608 ≤ Psi144 L := by
  unfold Psi144
  have hle : ∑ _g : Fin 24 × Fin 6, (32 : Nat) ≤ ∑ g : Fin 24 × Fin 6, maxOver g L := by
    apply Finset.sum_le_sum
    intro g _
    have h1 := le_maxOver (g := g) h0
    rw [actG_zero g, fVal_zero] at h1
    exact h1
  have hsum : ∑ _g : Fin 24 × Fin 6, (32 : Nat) = 4608 := by decide +kernel
  omega

theorem delta144_actG (p0 : Fin 24) (h0 : Fin 6) (c d e : Nat)
    (hc : no15 c = true) (hd : no15 d = true) (he : no15 e = true) :
    delta144 (actG p0 h0 c) (actG p0 h0 d) (actG p0 h0 e) = delta144 c d e := by
  unfold delta144
  let eqv : (Fin 24 × Fin 6) ≃ (Fin 24 × Fin 6) :=
    ⟨fun g => (compP g.1 p0, compH g.2 h0),
     fun g => (compP g.1 (invP p0), compH g.2 (invH h0)),
     fun g => Prod.ext (compP_invR g.1 p0) (compH_invR g.2 h0),
     fun g => Prod.ext (compP_invL g.1 p0) (compH_invL g.2 h0)⟩
  refine Finset.sum_equiv eqv (fun _ => by simp) (fun g _ => ?_)
  unfold deltaTerm
  simp only [eqv, Equiv.coe_fn_mk]
  rw [actG_comp g.1 p0 g.2 h0 c hc, actG_comp g.1 p0 g.2 h0 d hd, actG_comp g.1 p0 g.2 h0 e he]

theorem delta144_eq_4_delta36 (c d e : Nat)
    (hc : no15 c = true) (hd : no15 d = true) (he : no15 e = true) :
    delta144 c d e = 4 * delta36 c d e := by
  unfold delta144 delta36
  let eqv : (Fin 4 × Fin 36) ≃ (Fin 24 × Fin 6) :=
    ⟨cosetMap, cosetInv, cosetMap_left_inv, cosetMap_right_inv⟩
  have hsum : ∑ g : Fin 24 × Fin 6, deltaTerm g c d e =
      ∑ x : Fin 4 × Fin 36, deltaTerm (cosetMap x) c d e :=
    (Finset.sum_equiv eqv (fun _ => by simp) (fun _ _ => rfl)).symm
  rw [hsum]
  have hterm : ∀ x : Fin 4 × Fin 36, deltaTerm (cosetMap x) c d e = deltaTerm (reps36 x.2) c d e := by
    intro ⟨t, k⟩
    unfold deltaTerm cosetMap
    have hact : ∀ u : Nat, no15 u = true →
        fVal (actG (compP (hElem t).1 (reps36 k).1) (compH (hElem t).2 (reps36 k).2) u) =
        fVal (actG (reps36 k).1 (reps36 k).2 u) := by
      intro u hu
      rw [← actG_comp (hElem t).1 (reps36 k).1 (hElem t).2 (reps36 k).2 u hu]
      have hu' := actG_no15 (reps36 k).1 (reps36 k).2 u hu
      have hlt : actG (reps36 k).1 (reps36 k).2 u < 4096 := by
        simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hu'; exact hu'.1.1.1
      exact fVal_hElem (actG (reps36 k).1 (reps36 k).2 u) hlt hu' t
    rw [hact e he, hact c hc, hact d hd]
  have hrew : ∑ x : Fin 4 × Fin 36, deltaTerm (cosetMap x) c d e =
      ∑ x : Fin 4 × Fin 36, deltaTerm (reps36 x.2) c d e :=
    Finset.sum_congr rfl (fun x _ => hterm x)
  rw [hrew, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


def permSpec : List (Nat × Nat) := [
  (1070935975390360080, 0),
  (1070935975390360080, 1),
  (1070935975390360080, 2),
  (1070860917687202320, 0),
  (1070860917687202320, 1),
  (1070860917687202320, 2),
  (1061403209575322640, 0),
  (1061403209575322640, 1),
  (1061403209575322640, 2),
  (1061290623020586000, 0),
  (1061290623020586000, 1),
  (1061290623020586000, 2),
  (1042262620242090000, 0),
  (1042262620242090000, 1),
  (1042262620242090000, 2),
  (1042225091390511120, 0),
  (1042225091390511120, 1),
  (1042225091390511120, 2),
  (858738133920010560, 0),
  (858738133920010560, 1),
  (858738133920010560, 2),
  (858625547365273920, 0),
  (858625547365273920, 1),
  (858625547365273920, 2),
  (825260867012642880, 0),
  (825260867012642880, 1),
  (825260867012642880, 2),
  (569377443713028480, 0),
  (569377443713028480, 1),
  (569377443713028480, 2),
  (569339914861449600, 0),
  (569339914861449600, 1),
  (569339914861449600, 2),
  (555040766138893440, 0),
  (555040766138893440, 1),
  (555040766138893440, 2)
]

def applySpec3 (s : Nat × Nat) (n0 n1 n2 : Nat) : Nat :=
  let lut := s.1
  let m0 := mapNib lut n0
  let m1 := mapNib lut n1
  let m2 := mapNib lut n2
  match s.2 with
  | 0 => m0 ||| (m1 <<< 4) ||| (m2 <<< 8)
  | 1 => m1 ||| (m0 <<< 4) ||| (m2 <<< 8)
  | _ => m2 ||| (m0 <<< 4) ||| (m1 <<< 8)

def subOf (m : Nat) : List Nat := (if m < 7 then (if m < 3 then (if m < 1 then [0] else (if m < 2 then [0, 1] else [0, 2])) else (if m < 5 then (if m < 4 then [0, 1, 2, 3] else [0, 4]) else (if m < 6 then [0, 1, 4, 5] else [0, 2, 4, 6]))) else (if m < 11 then (if m < 9 then (if m < 8 then [0, 1, 2, 3, 4, 5, 6, 7] else [0, 8]) else (if m < 10 then [0, 1, 8, 9] else [0, 2, 8, 10])) else (if m < 13 then (if m < 12 then [0, 1, 2, 3, 8, 9, 10, 11] else [0, 4, 8, 12]) else (if m < 14 then [0, 1, 4, 5, 8, 9, 12, 13] else [0, 2, 4, 6, 8, 10, 12, 14]))))
def supOf (m : Nat) : List Nat := (if m < 7 then (if m < 3 then (if m < 1 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] else (if m < 2 then [1, 3, 5, 7, 9, 11, 13] else [2, 3, 6, 7, 10, 11, 14])) else (if m < 5 then (if m < 4 then [3, 7, 11] else [4, 5, 6, 7, 12, 13, 14]) else (if m < 6 then [5, 7, 13] else [6, 7, 14]))) else (if m < 11 then (if m < 9 then (if m < 8 then [7] else [8, 9, 10, 11, 12, 13, 14]) else (if m < 10 then [9, 11, 13] else [10, 11, 14])) else (if m < 13 then (if m < 12 then [11] else [12, 13, 14]) else (if m < 14 then [13] else [14]))))


def makeFc (c0 c1 c2 : Nat) : List (Nat × Nat) → List ((Nat × Nat) × Nat)
  | [] => []
  | s :: rest =>
    let fc := fVal (applySpec3 s c0 c1 c2)
    let tail := makeFc c0 c1 c2 rest
    if fc < 32 then (s, fc) :: tail else tail

def insertDesc (x : (Nat × Nat) × Nat × Nat) : List ((Nat × Nat) × Nat × Nat) → List ((Nat × Nat) × Nat × Nat)
  | [] => [x]
  | y :: ys => if x.2.2 - x.2.1 >= y.2.2 - y.2.1 then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List ((Nat × Nat) × Nat × Nat) → List ((Nat × Nat) × Nat × Nat)
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def scanE (e0 e1 e2 : Nat) : List ((Nat × Nat) × Nat) → Nat × List ((Nat × Nat) × Nat × Nat)
  | [] => (0, [])
  | (s, fc) :: rest =>
    let fe := fVal (applySpec3 s e0 e1 e2)
    let r := scanE e0 e1 e2 rest
    if fe > fc then (r.1 + (fe - fc), (s, fc, fe) :: r.2) else r

def hasCredit (d0 d1 d2 : Nat) : List ((Nat × Nat) × Nat × Nat) → Nat → Bool
  | [], need => need == 0
  | (s, fc, fe) :: rest, need =>
    if need == 0 then true
    else
      let fd := fVal (applySpec3 s d0 d1 d2)
      let cred := min fe fd - fc
      if need <= cred then true
      else hasCredit d0 d1 d2 rest (need - cred)

def checkD0 (act : List ((Nat × Nat) × Nat × Nat)) (need e0 d1 d2 : Nat) : List Nat → Bool
  | [] => true
  | d0 :: rest =>
    let ok :=
      if (e0 &&& d0) == d0 then true
      else if (d0 == 0 && d1 == 0 && d2 == 0) || !isReach3 d0 d1 d2 then true
      else hasCredit d0 d1 d2 act need
    ok && checkD0 act need e0 d1 d2 rest

def checkD2L (act : List ((Nat × Nat) × Nat × Nat)) (need e0 base2 d1 : Nat) : List Nat → Bool
  | [] => true
  | s :: rest =>
    checkD0 act need e0 d1 (base2 ||| s) [0,2,4,6,8,10,12,14] && checkD2L act need e0 base2 d1 rest

def checkD1L (act : List ((Nat × Nat) × Nat × Nat)) (need e0 base1 base2 : Nat) (s2s : List Nat) : List Nat → Bool
  | [] => true
  | s :: rest =>
    checkD2L act need e0 base2 (base1 ||| s) s2s && checkD1L act need e0 base1 base2 s2s rest

def checkCE (fcL : List ((Nat × Nat) × Nat)) (c1 c2 e0 e1 e2 : Nat) (s1s s2s : List Nat) : Bool :=
  let r := scanE e0 e1 e2 fcL
  if r.1 <= 104 then true
  else checkD1L (sortDesc r.2) (r.1 - 104) e0 (e1 ^^^ c1) (e2 ^^^ c2) s2s s1s

def checkC (c : Nat) : Bool :=
  let c0 := c &&& 15; let c1 := (c >>> 4) &&& 15; let c2 := (c >>> 8) &&& 15
  let e0 := c0 &&& 14
  let fcL := makeFc c0 c1 c2 permSpec
  let s1s := subOf c1; let s2s := subOf c2
  (supOf c1).all fun e1 => (supOf c2).all fun e2 => checkCE fcL c1 c2 e0 e1 e2 s1s s2s

def checkList : List Nat → Bool
  | [] => true
  | c :: cs => checkC c && checkList cs

def sumMap {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumMap w xs

theorem sumMap_insertDesc (w : ((Nat × Nat) × Nat × Nat) → Nat) (x : (Nat × Nat) × Nat × Nat)
    (xs : List ((Nat × Nat) × Nat × Nat)) :
    sumMap w (insertDesc x xs) = w x + sumMap w xs := by
  induction xs with
  | nil => simp [insertDesc, sumMap]
  | cons y ys ih =>
    unfold insertDesc
    split
    · simp [sumMap]
    · simp only [sumMap, ih]; omega

theorem sumMap_sortDesc (w : ((Nat × Nat) × Nat × Nat) → Nat) (xs : List ((Nat × Nat) × Nat × Nat)) :
    sumMap w (sortDesc xs) = sumMap w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDesc, sumMap_insertDesc, sumMap, ih]

def wUpper (x : (Nat × Nat) × Nat × Nat) : Nat := x.2.2 - x.2.1
def wDelta (d0 d1 d2 : Nat) (x : (Nat × Nat) × Nat × Nat) : Nat :=
  x.2.2 - max x.2.1 (fVal (applySpec3 x.1 d0 d1 d2))
def wCredit (d0 d1 d2 : Nat) (x : (Nat × Nat) × Nat × Nat) : Nat :=
  min x.2.2 (fVal (applySpec3 x.1 d0 d1 d2)) - x.2.1

theorem delta_add_credit (d0 d1 d2 : Nat) (xs : List ((Nat × Nat) × Nat × Nat))
    (hxs : ∀ x ∈ xs, x.2.1 ≤ x.2.2) :
    sumMap (wDelta d0 d1 d2) xs + sumMap (wCredit d0 d1 d2) xs = sumMap wUpper xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.2.1 ≤ x.2.2 := hxs x (List.mem_cons_self ..)
    have htail := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    simp only [sumMap, wDelta, wCredit, wUpper] at htail ⊢
    omega

theorem delta_le_upper (d0 d1 d2 : Nat) (xs : List ((Nat × Nat) × Nat × Nat)) :
    sumMap (wDelta d0 d1 d2) xs ≤ sumMap wUpper xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumMap, wDelta, wUpper]
    omega

theorem hasCredit_sound (d0 d1 d2 : Nat) (xs : List ((Nat × Nat) × Nat × Nat)) :
    ∀ need, hasCredit d0 d1 d2 xs need = true → need ≤ sumMap (wCredit d0 d1 d2) xs := by
  induction xs with
  | nil =>
    intro need h
    simp only [hasCredit, beq_iff_eq] at h
    simp [h, sumMap]
  | cons x xs ih =>
    rcases x with ⟨s, fc, fe⟩
    intro need h
    unfold hasCredit at h
    split at h
    · rename_i hz
      simp only [beq_iff_eq] at hz
      omega
    · dsimp only at h
      split at h
      · rename_i hle
        simp only [sumMap, wCredit]
        omega
      · have ih' := ih _ h
        simp only [sumMap, wCredit] at ih' ⊢
        omega

def deltaFc (e0 e1 e2 d0 d1 d2 : Nat) : List ((Nat × Nat) × Nat) → Nat
  | [] => 0
  | (s, fc) :: rest =>
    (fVal (applySpec3 s e0 e1 e2) - max fc (fVal (applySpec3 s d0 d1 d2))) +
    deltaFc e0 e1 e2 d0 d1 d2 rest

theorem scanE_spec (e0 e1 e2 d0 d1 d2 : Nat) (fcL : List ((Nat × Nat) × Nat)) :
    (scanE e0 e1 e2 fcL).1 = sumMap wUpper (scanE e0 e1 e2 fcL).2 ∧
    (∀ x ∈ (scanE e0 e1 e2 fcL).2, x.2.1 ≤ x.2.2) ∧
    deltaFc e0 e1 e2 d0 d1 d2 fcL = sumMap (wDelta d0 d1 d2) (scanE e0 e1 e2 fcL).2 := by
  induction fcL with
  | nil => simp [scanE, sumMap, deltaFc]
  | cons p rest ih =>
    rcases p with ⟨s, fc⟩
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [scanE]
    split
    · rename_i hgt
      refine ⟨?_, ?_, ?_⟩
      · simp only [sumMap, wUpper, h1]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · dsimp only; omega
        · exact h2 x hx
      · simp only [deltaFc, sumMap, wDelta, h3]
    · rename_i hng
      refine ⟨h1, h2, ?_⟩
      simp only [deltaFc, h3]
      omega

def deltaSpecs (c0 c1 c2 e0 e1 e2 d0 d1 d2 : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | s :: rest =>
    (fVal (applySpec3 s e0 e1 e2) -
      max (fVal (applySpec3 s c0 c1 c2)) (fVal (applySpec3 s d0 d1 d2))) +
    deltaSpecs c0 c1 c2 e0 e1 e2 d0 d1 d2 rest

theorem pack3_lt4096_fin : ∀ a b c : Fin 16,
    (a.val ||| (b.val <<< 4) ||| (c.val <<< 8)) < 4096 := by
  decide +kernel

theorem applySpec3_lt4096 (s : Nat × Nat) (n0 n1 n2 : Nat) :
    applySpec3 s n0 n1 n2 < 4096 := by
  unfold applySpec3 mapNib
  have h0 : ((s.1 >>> (4 * n0)) &&& 15) < 16 := and15_lt _
  have h1 : ((s.1 >>> (4 * n1)) &&& 15) < 16 := and15_lt _
  have h2 : ((s.1 >>> (4 * n2)) &&& 15) < 16 := and15_lt _
  split
  · exact pack3_lt4096_fin ⟨_, h0⟩ ⟨_, h1⟩ ⟨_, h2⟩
  · exact pack3_lt4096_fin ⟨_, h1⟩ ⟨_, h0⟩ ⟨_, h2⟩
  · exact pack3_lt4096_fin ⟨_, h2⟩ ⟨_, h0⟩ ⟨_, h1⟩

theorem deltaSpecs_eq_makeFc (c0 c1 c2 e0 e1 e2 d0 d1 d2 : Nat) (ss : List (Nat × Nat)) :
    deltaSpecs c0 c1 c2 e0 e1 e2 d0 d1 d2 ss =
    deltaFc e0 e1 e2 d0 d1 d2 (makeFc c0 c1 c2 ss) := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [deltaSpecs, makeFc]
    split
    · simp only [deltaFc, ih]
    · rename_i hge
      have hfe : fVal (applySpec3 s e0 e1 e2) ≤ 32 :=
        fVal_le_32 (applySpec3 s e0 e1 e2) (applySpec3_lt4096 s e0 e1 e2)
      rw [ih]
      omega

theorem checkD0_sound {act : List ((Nat × Nat) × Nat × Nat)} {need e0 d1 d2 d0 : Nat}
    {ds : List Nat} (h : checkD0 act need e0 d1 d2 ds = true) (hd0 : d0 ∈ ds)
    (hne : (e0 &&& d0) ≠ d0) (hnz : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0))
    (hr : isReach3 d0 d1 d2 = true) :
    hasCredit d0 d1 d2 act need = true := by
  induction ds with
  | nil => cases hd0
  | cons x xs ih =>
    simp only [checkD0, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd0 with rfl | hd0
    · have h1 := h.1
      have hne' : ((e0 &&& d0) == d0) = false := beq_false_of_ne hne
      have hnz' : (d0 == 0 && d1 == 0 && d2 == 0) = false := by
        cases h0 : (d0 == 0) <;> cases h1' : (d1 == 0) <;> cases h2' : (d2 == 0) <;> simp_all
      simp only [hne', hnz', hr, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
    · exact ih h.2 hd0

theorem checkD2L_sound {act : List ((Nat × Nat) × Nat × Nat)} {need e0 base2 d1 s2 : Nat}
    {s2s : List Nat} (h : checkD2L act need e0 base2 d1 s2s = true) (hs2 : s2 ∈ s2s) :
    checkD0 act need e0 d1 (base2 ||| s2) [0,2,4,6,8,10,12,14] = true := by
  induction s2s with
  | nil => cases hs2
  | cons x xs ih =>
    simp only [checkD2L, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs2 with rfl | hs2
    · exact h.1
    · exact ih h.2 hs2

theorem checkD1L_sound {act : List ((Nat × Nat) × Nat × Nat)} {need e0 base1 base2 s1 : Nat}
    {s2s s1s : List Nat} (h : checkD1L act need e0 base1 base2 s2s s1s = true) (hs1 : s1 ∈ s1s) :
    checkD2L act need e0 base2 (base1 ||| s1) s2s = true := by
  induction s1s with
  | nil => cases hs1
  | cons x xs ih =>
    simp only [checkD1L, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs1 with rfl | hs1
    · exact h.1
    · exact ih h.2 hs1

theorem subOf_complete : ∀ m x : Fin 15, (x.val &&& m.val) = x.val → x.val ∈ subOf m.val := by
  decide +kernel

theorem supOf_complete : ∀ m e : Fin 15, (e.val &&& m.val) = m.val → e.val ∈ supOf m.val := by
  decide +kernel

theorem or_decomp : ∀ c e d : Fin 15, (c.val ||| d.val) = e.val →
    (e.val &&& c.val) = c.val ∧
    (d.val &&& c.val) < 15 ∧
    ((d.val &&& c.val) &&& c.val) = (d.val &&& c.val) ∧
    ((e.val ^^^ c.val) ||| (d.val &&& c.val)) = d.val := by
  decide +kernel

theorem d0_mem : ∀ d0 : Fin 15, (d0.val &&& 1) = 0 → d0.val ∈ [0,2,4,6,8,10,12,14] := by
  decide +kernel

theorem list_all_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : l.all p = true) (hx : x ∈ l) : p x = true := by
  exact List.all_eq_true.mp h x hx

theorem checkC_sound {c d0 d1 d2 : Nat} (hc : checkC c = true)
    (hc1 : ((c >>> 4) &&& 15) < 15) (hc2 : ((c >>> 8) &&& 15) < 15)
    (hd0 : d0 < 15) (hd1 : d1 < 15) (hd2 : d2 < 15)
    (he1 : (((c >>> 4) &&& 15) ||| d1) < 15) (he2 : (((c >>> 8) &&& 15) ||| d2) < 15)
    (hd0_even : (d0 &&& 1) = 0)
    (hnotSub : ((((c &&& 15) &&& 14) &&& d0) ≠ d0))
    (hnz : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0))
    (hr : isReach3 d0 d1 d2 = true) :
    deltaSpecs (c &&& 15) ((c >>> 4) &&& 15) ((c >>> 8) &&& 15)
      ((c &&& 15) &&& 14) (((c >>> 4) &&& 15) ||| d1) (((c >>> 8) &&& 15) ||| d2)
      d0 d1 d2 permSpec ≤ 104 := by
  set c0 := c &&& 15
  set c1 := (c >>> 4) &&& 15
  set c2 := (c >>> 8) &&& 15
  set e0 := c0 &&& 14
  set e1 := c1 ||| d1
  set e2 := c2 ||| d2
  have hdec1 := or_decomp ⟨c1, hc1⟩ ⟨e1, he1⟩ ⟨d1, hd1⟩ rfl
  have hdec2 := or_decomp ⟨c2, hc2⟩ ⟨e2, he2⟩ ⟨d2, hd2⟩ rfl
  have he1_mem : e1 ∈ supOf c1 := supOf_complete ⟨c1, hc1⟩ ⟨e1, he1⟩ hdec1.1
  have he2_mem : e2 ∈ supOf c2 := supOf_complete ⟨c2, hc2⟩ ⟨e2, he2⟩ hdec2.1
  unfold checkC at hc
  have hce1 := list_all_mem hc he1_mem
  have hce := list_all_mem hce1 he2_mem
  rw [deltaSpecs_eq_makeFc]
  set fcL := makeFc c0 c1 c2 permSpec
  obtain ⟨hsu, hle_act, hdel⟩ := scanE_spec e0 e1 e2 d0 d1 d2 fcL
  rw [hdel]
  unfold checkCE at hce
  change (if (scanE e0 e1 e2 fcL).1 ≤ 104 then true
    else checkD1L (sortDesc (scanE e0 e1 e2 fcL).2) ((scanE e0 e1 e2 fcL).1 - 104) e0
      (e1 ^^^ c1) (e2 ^^^ c2) (subOf c2) (subOf c1)) = true at hce
  by_cases hle104 : (scanE e0 e1 e2 fcL).1 ≤ 104
  · have := delta_le_upper d0 d1 d2 (scanE e0 e1 e2 fcL).2
    omega
  · simp only [hle104, ↓reduceIte] at hce
    have hs1_mem : (d1 &&& c1) ∈ subOf c1 := subOf_complete ⟨c1, hc1⟩ ⟨d1 &&& c1, hdec1.2.1⟩ hdec1.2.2.1
    have hs2_mem : (d2 &&& c2) ∈ subOf c2 := subOf_complete ⟨c2, hc2⟩ ⟨d2 &&& c2, hdec2.2.1⟩ hdec2.2.2.1
    have h2l := checkD1L_sound hce hs1_mem
    rw [hdec1.2.2.2] at h2l
    have h0l := checkD2L_sound h2l hs2_mem
    rw [hdec2.2.2.2] at h0l
    have hcred := checkD0_sound h0l (d0_mem ⟨d0, hd0⟩ hd0_even) hnotSub hnz hr
    have hcr_le := hasCredit_sound d0 d1 d2 (sortDesc (scanE e0 e1 e2 fcL).2) _ hcred
    rw [sumMap_sortDesc] at hcr_le
    have hsum := delta_add_credit d0 d1 d2 (scanE e0 e1 e2 fcL).2 hle_act
    omega

theorem permSpec_eq_map :
    permSpec = (List.finRange 36).map (fun k : Fin 36 => (pLut (reps36 k).1, (reps36 k).2.val / 2)) := by
  decide +kernel

theorem reps36_h_even : ∀ k : Fin 36,
    (reps36 k).2.val = 0 ∨ (reps36 k).2.val = 2 ∨ (reps36 k).2.val = 4 := by
  decide +kernel

theorem applySpec3_eq_actG3 (k : Fin 36) (n0 n1 n2 : Nat) :
    applySpec3 (pLut (reps36 k).1, (reps36 k).2.val / 2) n0 n1 n2 =
    actG3 (reps36 k).1 (reps36 k).2 n0 n1 n2 := by
  rcases reps36_h_even k with h | h | h <;> simp [applySpec3, actG3, applyH6, pack3, h]

theorem delta36_eq_deltaSpecs (c d e : Nat) :
    delta36 c d e =
    deltaSpecs (c &&& 15) ((c >>> 4) &&& 15) ((c >>> 8) &&& 15)
      (e &&& 15) ((e >>> 4) &&& 15) ((e >>> 8) &&& 15)
      (d &&& 15) ((d >>> 4) &&& 15) ((d >>> 8) &&& 15) permSpec := by
  rw [permSpec_eq_map]
  unfold delta36
  have haux : ∀ ks : List (Fin 36),
      (ks.map (fun k => deltaTerm (reps36 k) c d e)).sum =
      deltaSpecs (c &&& 15) ((c >>> 4) &&& 15) ((c >>> 8) &&& 15)
        (e &&& 15) ((e >>> 4) &&& 15) ((e >>> 8) &&& 15)
        (d &&& 15) ((d >>> 4) &&& 15) ((d >>> 8) &&& 15)
        (ks.map (fun k => (pLut (reps36 k).1, (reps36 k).2.val / 2))) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      simp only [List.map_cons, List.sum_cons, deltaSpecs, ih]
      congr 1
      unfold deltaTerm actG
      rw [applySpec3_eq_actG3, applySpec3_eq_actG3, applySpec3_eq_actG3]
  rw [← haux (List.finRange 36)]
  rfl


def chunk0 : List Nat := [273]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk0 : checkList chunk0 = true := by decide +kernel


def chunk1 : List Nat := [7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk1 : checkList chunk1 = true := by decide +kernel


def chunk2 : List Nat := [39, 619, 1633, 637, 995, 1905, 3811]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk2 : checkList chunk2 = true := by decide +kernel


def chunk3 : List Nat := [23, 613, 829, 1639, 727, 999, 1913]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk3 : checkList chunk3 = true := by decide +kernel


def chunk4 : List Nat := [17, 363, 377, 855, 1709, 977, 1725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk4 : checkList chunk4 = true := by decide +kernel


def chunk5 : List Nat := [19, 599, 231, 1641, 733, 1005, 1969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk5 : checkList chunk5 = true := by decide +kernel


def chunk6 : List Nat := [51, 307, 711, 1697, 739, 1651, 1973]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk6 : checkList chunk6 = true := by decide +kernel


def chunk7 : List Nat := [3, 119, 615, 877, 627, 979, 1761]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk7 : checkList chunk7 = true := by decide +kernel


def chunk8 : List Nat := [35, 359, 617, 961, 629, 981, 1763]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk8 : checkList chunk8 = true := by decide +kernel


def chunk9 : List Nat := [583, 545, 317, 865, 873, 483, 891, 1719]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk9 : checkList chunk9 = true := by decide +kernel


def chunk10 : List Nat := [1, 97, 603, 821, 867, 375, 883, 1659, 3809]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk10 : checkList chunk10 = true := by decide +kernel


def chunk11 : List Nat := [45, 105, 717, 819, 859, 371, 881, 1657, 2025]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk11 : checkList chunk11 = true := by decide +kernel


def chunk12 : List Nat := [295, 547, 563, 817, 851, 1703, 885, 1713]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk12 : checkList chunk12 = true := by decide +kernel


def chunk13 : List Nat := [49, 551, 355, 709, 225, 967, 633, 989, 1769]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk13 : checkList chunk13 = true := by decide +kernel


def chunk14 : List Nat := [37, 279, 705, 611, 823, 963, 631, 983, 1767]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk14 : checkList chunk14 = true := by decide +kernel


def chunk15 : List Nat := [33, 549, 601, 621, 721, 869, 379, 887, 1715]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk15 : checkList chunk15 = true := by decide +kernel


def chunk16 : List Nat := [53, 585, 121, 309, 849, 871, 481, 889, 1717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk16 : checkList chunk16 = true := by decide +kernel


def chunk17 : List Nat := [291, 55, 305, 605, 625, 857, 369, 749, 2017]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk17 : checkList chunk17 = true := by decide +kernel


def chunk18 : List Nat := [587, 103, 593, 567, 723, 875, 487, 893, 1721]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk18 : checkList chunk18 = true := by decide +kernel


def chunk19 : List Nat := [99, 579, 353, 311, 965, 1635, 725, 997, 1907]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk19 : checkList chunk19 = true := by decide +kernel


def chunk20 : List Nat := [293, 275, 595, 597, 115, 1643, 737, 1649, 1971]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk20 : checkList chunk20 = true := by decide +kernel


def chunk21 : List Nat := [289, 577, 361, 707, 123, 973, 635, 993, 1771]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk21 : checkList chunk21 = true := by decide +kernel


def chunk22 : List Nat := [301, 107, 113, 565, 227, 1699, 741, 1655, 2019]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk22 : checkList chunk22 = true := by decide +kernel


def chunk23 : List Nat := [557, 61, 561, 573, 609, 1701, 743, 1723]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t_chunk23 : checkList chunk23 = true := by decide +kernel


def allCReps : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23

theorem checkList_mem {l : List Nat} {c : Nat} (h : checkList l = true) (hc : c ∈ l) :
    checkC c = true := by
  induction l with
  | nil => cases hc
  | cons x xs ih =>
    simp only [checkList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih h.2 hc

theorem checkList_append {l1 l2 : List Nat} (h1 : checkList l1 = true) (h2 : checkList l2 = true) :
    checkList (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    simp only [List.cons_append, checkList, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem checkList_allCReps : checkList allCReps = true := by
  unfold allCReps
  repeat apply checkList_append
  · exact t_chunk0
  · exact t_chunk1
  · exact t_chunk2
  · exact t_chunk3
  · exact t_chunk4
  · exact t_chunk5
  · exact t_chunk6
  · exact t_chunk7
  · exact t_chunk8
  · exact t_chunk9
  · exact t_chunk10
  · exact t_chunk11
  · exact t_chunk12
  · exact t_chunk13
  · exact t_chunk14
  · exact t_chunk15
  · exact t_chunk16
  · exact t_chunk17
  · exact t_chunk18
  · exact t_chunk19
  · exact t_chunk20
  · exact t_chunk21
  · exact t_chunk22
  · exact t_chunk23


-- Glue operation and symmetry canonicalization
def glue (c d : Nat) (j : Hole) (i : Row) : Nat :=
  let c0 := c &&& 15; let c1 := (c >>> 4) &&& 15; let c2 := (c >>> 8) &&& 15
  let d0 := d &&& 15; let d1 := (d >>> 4) &&& 15; let d2 := (d >>> 8) &&& 15
  let m := 15 ^^^ (1 <<< i.val)
  match j.val with
  | 0 => pack3 (c0 &&& m) (c1 ||| d1) (c2 ||| d2)
  | 1 => pack3 (c0 ||| d0) (c1 &&& m) (c2 ||| d2)
  | _ => pack3 (c0 ||| d0) (c1 ||| d1) (c2 &&& m)

def ValidStep (c d e : Nat) : Prop :=
  isReach c = true ∧ isReach d = true ∧ c ≠ 0 ∧ d ≠ 0 ∧
  ∃ (j : Hole) (i : Row),
    bitIn (nib c j) i = true ∧
    bitIn (nib d j) i = false ∧
    e = glue c d j i ∧
    isReach e = true ∧
    (nib e j &&& nib d j) ≠ nib d j

def pSwap0 (i : Row) : Fin 24 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨14, by decide⟩
  | _ => ⟨21, by decide⟩

def hSwap0 (j : Hole) : Fin 6 :=
  match j.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | _ => ⟨4, by decide⟩

def stab12 (idx : Fin 12) : Fin 24 × Fin 6 :=
  match idx.val with
  | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3 => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | 4 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 5 => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 6 => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | 7 => (⟨3, by decide⟩, ⟨1, by decide⟩)
  | 8 => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | 9 => (⟨4, by decide⟩, ⟨1, by decide⟩)
  | 10 => (⟨5, by decide⟩, ⟨0, by decide⟩)
  | _ => (⟨5, by decide⟩, ⟨1, by decide⟩)

def isStabP (p : Fin 24) : Bool := (mapNib (pLut p) 1) == 1

theorem stab12_fixes_0 : ∀ idx : Fin 12,
    mapNib (pLut (stab12 idx).1) 1 = 1 ∧ hCoord (stab12 idx).2 0 = 0 := by
  decide +kernel

theorem pSwap0_maps_i : ∀ i : Row, mapNib (pLut (pSwap0 i)) (1 <<< i.val) = 1 := by
  decide +kernel

theorem hSwap0_maps_j : ∀ j : Hole, hCoord (hSwap0 j) 0 = j := by
  decide +kernel

-- Bitwise lemmas for mapNib under arbitrary p : Fin 24
theorem mapNib_or : ∀ p : Fin 24, ∀ a b : Fin 15, (a.val ||| b.val) < 15 →
    mapNib (pLut p) (a.val ||| b.val) = (mapNib (pLut p) a.val ||| mapNib (pLut p) b.val) := by
  decide +kernel

theorem mapNib_and : ∀ p : Fin 24, ∀ a b : Fin 15,
    mapNib (pLut p) (a.val &&& b.val) = (mapNib (pLut p) a.val &&& mapNib (pLut p) b.val) := by
  decide +kernel

theorem mapNib_erase_bit : ∀ p : Fin 24, ∀ i : Row, ∀ a : Fin 15,
    mapNib (pLut p) (1 <<< i.val) = 1 →
    mapNib (pLut p) (a.val &&& (15 ^^^ (1 <<< i.val))) = (mapNib (pLut p) a.val &&& 14) := by
  decide +kernel

theorem mapNib_bit0 : ∀ p : Fin 24, ∀ i : Row, ∀ a : Fin 15,
    mapNib (pLut p) (1 <<< i.val) = 1 →
    ((mapNib (pLut p) a.val &&& 1) == 1) = bitIn a.val i := by
  decide +kernel

theorem mapNib_zero : ∀ p : Fin 24, ∀ a : Fin 15,
    mapNib (pLut p) a.val = 0 ↔ a.val = 0 := by
  decide +kernel

theorem mapNib_is3 : ∀ p : Fin 24, ∀ a : Fin 15,
    is3 (mapNib (pLut p) a.val) = is3 a.val := by
  decide +kernel

theorem mapNib_inj : ∀ p : Fin 24, ∀ a b : Fin 15,
    mapNib (pLut p) a.val = mapNib (pLut p) b.val → a.val = b.val := by
  decide +kernel

theorem actG_isReach (p : Fin 24) (h : Fin 6) (c : Nat) (hc : isReach c = true) :
    isReach (actG p h c) = true := by
  have hno := isReach_no15 hc
  have hno' := actG_no15 p h c hno
  simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hno hno'
  simp only [isReach, isReach3, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq] at hc ⊢
  obtain ⟨_, ⟨⟨⟨_, _⟩, _⟩, hnot3⟩⟩ := hc
  refine ⟨hno'.1.1.1, ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩⟩
  let b : Fin 3 → Nat := fun q =>
    match q.val with | 0 => c &&& 15 | 1 => (c >>> 4) &&& 15 | _ => (c >>> 8) &&& 15
  have hb : ∀ q : Fin 3, b q < 15 := by intro q; fin_cases q <;> [exact hno.1.1.2; exact hno.1.2; exact hno.2]
  let a : Fin 3 → Nat := fun q => mapNib (pLut p) (b q)
  have ha : ∀ q : Fin 3, a q < 15 := fun q => mapNib_lt15 p ⟨b q, hb q⟩
  have hact : actG p h c = pack3 (a (hCoord h 0)) (a (hCoord h 1)) (a (hCoord h 2)) := by
    change applyH6 h.val (a 0) (a 1) (a 2) = _; exact applyH6_eq_pack3 h a
  rw [hact]
  have hp := nib_pack3 ⟨a (hCoord h 0), ha _⟩ ⟨a (hCoord h 1), ha _⟩ ⟨a (hCoord h 2), ha _⟩
  rw [hp.1, hp.2.1, hp.2.2.1]
  have his3 : ∀ q : Fin 3, is3 (a q) = is3 (b q) := fun q => mapNib_is3 p ⟨b q, hb q⟩
  rw [his3, his3, his3]
  fin_cases h <;> simp [hCoord, b] at hnot3 ⊢ <;> tauto

set_option maxRecDepth 20000 in
theorem actG_id_check : checkRange (fun u => !no15 u || (actG 0 0 u == u)) 4096 = true := by
  decide +kernel

theorem actG_id (u : Nat) (hlt : u < 4096) (hno : no15 u = true) : actG 0 0 u = u := by
  have h := checkRange_sound actG_id_check u hlt
  simp only [hno, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

theorem actG_ne_zero (p : Fin 24) (h : Fin 6) (c : Nat) (hno : no15 c = true) (hne : c ≠ 0) :
    actG p h c ≠ 0 := by
  intro heq
  have h2 := actG_comp (invP p) p (invH h) h c hno
  rw [heq, actG_zero (invP p, invH h)] at h2
  have hidP : compP (invP p) p = 0 := by
    have : ∀ x : Fin 24, compP (invP x) x = 0 := by decide +kernel
    exact this p
  have hidH : compH (invH h) h = 0 := by
    have : ∀ x : Fin 6, compH (invH x) x = 0 := by decide +kernel
    exact this h
  rw [hidP, hidH] at h2
  have hlt : c < 4096 := by simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hno; exact hno.1.1.1
  rw [actG_id c hlt hno] at h2
  exact hne h2.symm

def repBits : Nat := ((((((35914525573258 + (8362 <<< 48)) + ((176818826 + ((0 + (592705486848 <<< 48)) <<< 48)) <<< 96)) + (((592705486848 + (548020394 <<< 48)) + ((11587998580736 + ((0 + (0 <<< 48)) <<< 48)) <<< 96)) <<< 240)) + ((((138 + (35915064541184 <<< 48)) + ((46910348593802 + ((10922 + (35914516529152 <<< 48)) <<< 48)) <<< 96)) + (((548020394 + ((0 + (11587821772970 <<< 48)) <<< 48)) + ((715795114 + ((0 + (35915064549546 <<< 48)) <<< 48)) <<< 144)) <<< 240)) <<< 480)) + (((((0 + (0 <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 96)) + (((0 + ((0 + (0 <<< 48)) <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 144)) <<< 240)) + ((((0 + (0 <<< 48)) + ((176818826 + ((46910180818944 + (11587821764608 <<< 48)) <<< 48)) <<< 96)) + (((0 + ((0 + (2241972928512 <<< 48)) <<< 48)) + ((0 + ((42 + (522 <<< 48)) <<< 48)) <<< 144)) <<< 240)) <<< 528)) <<< 1008)) + ((((((0 + (0 <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 96)) + (((0 + (0 <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 96)) <<< 240)) + ((((0 + (0 <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 96)) + (((0 + ((0 + (0 <<< 48)) <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 144)) <<< 240)) <<< 480)) + (((((0 + (0 <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 96)) + (((0 + ((0 + (0 <<< 48)) <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 144)) <<< 240)) + ((((0 + (0 <<< 48)) + ((0 + ((0 + (655360 <<< 48)) <<< 48)) <<< 96)) + (((0 + ((0 + (0 <<< 48)) <<< 48)) + ((0 + ((0 + (0 <<< 48)) <<< 48)) <<< 144)) <<< 240)) <<< 528)) <<< 1008)) <<< 2064))

def isRepBit (c : Nat) : Bool := ((repBits >>> c) &&& 1) == 1

def bestStabAux (c1 : Nat) : Nat → Fin 12 → Nat → Fin 12
  | 0, best, _ => best
  | k + 1, best, bestV =>
    if hk : k < 12 then
      let idx : Fin 12 := ⟨k, hk⟩
      let v := actG (stab12 idx).1 (stab12 idx).2 c1
      if v < bestV then bestStabAux c1 k idx v else bestStabAux c1 k best bestV
    else bestStabAux c1 k best bestV

def bestStabIdx (c1 : Nat) : Fin 12 :=
  bestStabAux c1 12 0 4096

set_option maxRecDepth 20000 in
theorem stab_min_in_repBits :
    checkRange (fun c1 => !isReach c1 || ((c1 &&& 1) != 1) ||
      isRepBit (actG (stab12 (bestStabIdx c1)).1 (stab12 (bestStabIdx c1)).2 c1)) 4096 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem repBits_in_allCReps :
    checkRange (fun c => !isRepBit c || allCReps.elem c) 4096 = true := by
  decide +kernel

theorem exists_stab_rep (c1 : Nat) (hlt : c1 < 4096) (hrc : isReach c1 = true) (hodd : (c1 &&& 1) = 1) :
    ∃ idx : Fin 12, actG (stab12 idx).1 (stab12 idx).2 c1 ∈ allCReps := by
  refine ⟨bestStabIdx c1, ?_⟩
  have h1 := checkRange_sound stab_min_in_repBits c1 hlt
  simp only [hrc, Bool.not_true, Bool.false_or, hodd, bne_self_eq_false] at h1
  have hact_lt : actG (stab12 (bestStabIdx c1)).1 (stab12 (bestStabIdx c1)).2 c1 < 4096 := by
    have hno := actG_no15 (stab12 (bestStabIdx c1)).1 (stab12 (bestStabIdx c1)).2 c1 (isReach_no15 hrc)
    simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hno; exact hno.1.1.1
  have h2 := checkRange_sound repBits_in_allCReps _ hact_lt
  simp only [h1, Bool.not_true, Bool.false_or] at h2
  exact List.mem_of_elem_eq_true h2

theorem nib_actG (p : Fin 24) (h : Fin 6) (c : Nat) (hc : no15 c = true) (q : Hole) :
    nib (actG p h c) q = mapNib (pLut p) (nib c (hCoord h q)) := by
  simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hc
  let b : Fin 3 → Nat := fun r =>
    match r.val with | 0 => c &&& 15 | 1 => (c >>> 4) &&& 15 | _ => (c >>> 8) &&& 15
  have hb : ∀ r : Fin 3, b r < 15 := by intro r; fin_cases r <;> [exact hc.1.1.2; exact hc.1.2; exact hc.2]
  have hbn : ∀ r : Fin 3, b r = nib c r := by intro r; fin_cases r <;> rfl
  let a : Fin 3 → Nat := fun r => mapNib (pLut p) (b r)
  have ha : ∀ r : Fin 3, a r < 15 := fun r => mapNib_lt15 p ⟨b r, hb r⟩
  have hact : actG p h c = pack3 (a (hCoord h 0)) (a (hCoord h 1)) (a (hCoord h 2)) := by
    change applyH6 h.val (a 0) (a 1) (a 2) = _; exact applyH6_eq_pack3 h a
  rw [hact]
  have hp := nib_pack3 ⟨a (hCoord h 0), ha _⟩ ⟨a (hCoord h 1), ha _⟩ ⟨a (hCoord h 2), ha _⟩
  fin_cases q
  · change (pack3 _ _ _ &&& 15) = _; rw [hp.1, ← hbn]; rfl
  · change ((pack3 _ _ _ >>> 4) &&& 15) = _; rw [hp.2.1, ← hbn]; rfl
  · change ((pack3 _ _ _ >>> 8) &&& 15) = _; rw [hp.2.2.1, ← hbn]; rfl

theorem nib_pack3_fin16 : ∀ a b e : Fin 16,
    (pack3 a.val b.val e.val &&& 15) = a.val ∧
    ((pack3 a.val b.val e.val >>> 4) &&& 15) = b.val ∧
    ((pack3 a.val b.val e.val >>> 8) &&& 15) = e.val := by
  decide +kernel

theorem nib_glue (c d : Nat) (j : Hole) (i : Row)
    (hc : no15 c = true) (hd : no15 d = true) (he : no15 (glue c d j i) = true) :
    nib (glue c d j i) j = (nib c j &&& (15 ^^^ (1 <<< i.val))) ∧
    ∀ q : Hole, q ≠ j → nib (glue c d j i) q = (nib c q ||| nib d q) := by
  simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hc hd he
  have hmask : ∀ x : Fin 15, ∀ r : Row, (x.val &&& (15 ^^^ (1 <<< r.val))) < 15 := by decide +kernel
  have hor_lt : ∀ a b : Fin 15, (a.val ||| b.val) < 16 := by decide +kernel
  fin_cases j
  · have h0 : ((c &&& 15) &&& (15 ^^^ (1 <<< i.val))) < 15 := hmask ⟨c &&& 15, hc.1.1.2⟩ i
    have h1' : (((c >>> 4) &&& 15) ||| ((d >>> 4) &&& 15)) < 16 := hor_lt ⟨_, hc.1.2⟩ ⟨_, hd.1.2⟩
    have h2' : (((c >>> 8) &&& 15) ||| ((d >>> 8) &&& 15)) < 16 := hor_lt ⟨_, hc.2⟩ ⟨_, hd.2⟩
    have hp := nib_pack3_fin16 ⟨(c &&& 15) &&& (15 ^^^ (1 <<< i.val)), by omega⟩
      ⟨((c >>> 4) &&& 15) ||| ((d >>> 4) &&& 15), h1'⟩
      ⟨((c >>> 8) &&& 15) ||| ((d >>> 8) &&& 15), h2'⟩
    refine ⟨hp.1, ?_⟩
    intro q hq; fin_cases q
    · exact (hq rfl).elim
    · exact hp.2.1
    · exact hp.2.2
  · have h1 : (((c >>> 4) &&& 15) &&& (15 ^^^ (1 <<< i.val))) < 15 := hmask ⟨_, hc.1.2⟩ i
    have h0' : ((c &&& 15) ||| (d &&& 15)) < 16 := hor_lt ⟨_, hc.1.1.2⟩ ⟨_, hd.1.1.2⟩
    have h2' : (((c >>> 8) &&& 15) ||| ((d >>> 8) &&& 15)) < 16 := hor_lt ⟨_, hc.2⟩ ⟨_, hd.2⟩
    have hp := nib_pack3_fin16 ⟨(c &&& 15) ||| (d &&& 15), h0'⟩
      ⟨((c >>> 4) &&& 15) &&& (15 ^^^ (1 <<< i.val)), by omega⟩
      ⟨((c >>> 8) &&& 15) ||| ((d >>> 8) &&& 15), h2'⟩
    refine ⟨hp.2.1, ?_⟩
    intro q hq; fin_cases q
    · exact hp.1
    · exact (hq rfl).elim
    · exact hp.2.2
  · have h2 : (((c >>> 8) &&& 15) &&& (15 ^^^ (1 <<< i.val))) < 15 := hmask ⟨_, hc.2⟩ i
    have h0' : ((c &&& 15) ||| (d &&& 15)) < 16 := hor_lt ⟨_, hc.1.1.2⟩ ⟨_, hd.1.1.2⟩
    have h1' : (((c >>> 4) &&& 15) ||| ((d >>> 4) &&& 15)) < 16 := hor_lt ⟨_, hc.1.2⟩ ⟨_, hd.1.2⟩
    have hp := nib_pack3_fin16 ⟨(c &&& 15) ||| (d &&& 15), h0'⟩
      ⟨((c >>> 4) &&& 15) ||| ((d >>> 4) &&& 15), h1'⟩
      ⟨((c >>> 8) &&& 15) &&& (15 ^^^ (1 <<< i.val)), by omega⟩
    refine ⟨hp.2.2, ?_⟩
    intro q hq; fin_cases q
    · exact hp.1
    · exact hp.2.1
    · exact (hq rfl).elim

theorem hCoord_inj : ∀ h : Fin 6, ∀ q1 q2 : Fin 3, hCoord h q1 = hCoord h q2 → q1 = q2 := by
  decide +kernel

theorem no15_nib_lt15 {x : Nat} (hx : no15 x = true) (q : Hole) : nib x q < 15 := by
  simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hx
  fin_cases q
  · exact hx.1.1.2
  · exact hx.1.2
  · exact hx.2

set_option maxRecDepth 20000 in
theorem zero_of_nibs_zero_check :
    checkRange (fun x => !((x &&& 15) == 0 && ((x >>> 4) &&& 15) == 0 && ((x >>> 8) &&& 15) == 0) || (x == 0)) 4096 = true := by
  decide +kernel

theorem zero_of_nibs_zero (x : Nat) (hlt : x < 4096) (h0 : (x &&& 15) = 0)
    (h1 : ((x >>> 4) &&& 15) = 0) (h2 : ((x >>> 8) &&& 15) = 0) : x = 0 := by
  have h := checkRange_sound zero_of_nibs_zero_check x hlt
  simp only [h0, h1, h2, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

theorem and1_eq_and15_and1 (x : Nat) : (x &&& 1) = ((x &&& 15) &&& 1) := by
  rw [Nat.and_assoc]
  rfl

theorem delta144_le_416 {c d e : Nat} (hstep : ValidStep c d e) : delta144 c d e ≤ 416 := by
  obtain ⟨hrc, hrd, hnc, hnd, j, i, hci, hdi, rfl, hre, hnsub⟩ := hstep
  have hnoc := isReach_no15 hrc
  have hnod := isReach_no15 hrd
  have hnoe := isReach_no15 hre
  let p0 := pSwap0 i
  let h0 := hSwap0 j
  let c1 := actG p0 h0 c
  have hrc1 : isReach c1 = true := actG_isReach p0 h0 c hrc
  have hnoc1 : no15 c1 = true := isReach_no15 hrc1
  have hc1_lt : c1 < 4096 := by simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hnoc1; exact hnoc1.1.1.1
  have hc1_odd : (c1 &&& 1) = 1 := by
    have hnib : nib c1 0 = mapNib (pLut p0) (nib c j) := by
      have := nib_actG p0 h0 c hnoc 0
      rwa [hSwap0_maps_j j] at this
    have hbit := mapNib_bit0 p0 i ⟨nib c j, no15_nib_lt15 hnoc j⟩ (pSwap0_maps_i i)
    rw [hci] at hbit
    have h0' : (c1 &&& 1) = (nib c1 0 &&& 1) := and1_eq_and15_and1 c1
    rw [h0', hnib]
    exact beq_iff_eq.mp hbit
  obtain ⟨idx, hrep⟩ := exists_stab_rep c1 hc1_lt hrc1 hc1_odd
  let p := compP (stab12 idx).1 p0
  let h := compH (stab12 idx).2 h0
  let c' := actG p h c
  let d' := actG p h d
  let e' := actG p h (glue c d j i)
  have hc'_eq : c' = actG (stab12 idx).1 (stab12 idx).2 c1 :=
    (actG_comp (stab12 idx).1 p0 (stab12 idx).2 h0 c hnoc).symm
  have hc'_mem : c' ∈ allCReps := hc'_eq ▸ hrep
  have hch_c' : checkC c' = true := checkList_mem checkList_allCReps hc'_mem
  have hpmap : mapNib (pLut p) (1 <<< i.val) = 1 := by
    have hi_lt : (1 <<< i.val) < 15 := by fin_cases i <;> decide
    rw [← mapNib_comp (stab12 idx).1 p0 ⟨1 <<< i.val, hi_lt⟩, pSwap0_maps_i i]
    exact (stab12_fixes_0 idx).1
  have hhmap : hCoord h 0 = j := by
    rw [hCoord_comp, (stab12_fixes_0 idx).2, hSwap0_maps_j j]
  have hnoc' := actG_no15 p h c hnoc
  have hnod' := actG_no15 p h d hnod
  have hnoe' := actG_no15 p h (glue c d j i) hnoe
  have hrd' : isReach d' = true := actG_isReach p h d hrd
  have hnd' : d' ≠ 0 := actG_ne_zero p h d hnod hnd
  have hglue := nib_glue c d j i hnoc hnod hnoe
  have he'0 : (e' &&& 15) = ((c' &&& 15) &&& 14) := by
    change nib e' 0 = (nib c' 0 &&& 14)
    rw [nib_actG p h _ hnoe 0, nib_actG p h c hnoc 0, hhmap, hglue.1]
    exact mapNib_erase_bit p i ⟨nib c j, no15_nib_lt15 hnoc j⟩ hpmap
  have he'1 : ((e' >>> 4) &&& 15) = (((c' >>> 4) &&& 15) ||| ((d' >>> 4) &&& 15)) := by
    change nib e' 1 = (nib c' 1 ||| nib d' 1)
    have hqne : hCoord h 1 ≠ j := by
      intro eq; rw [← hhmap] at eq; exact absurd (hCoord_inj h 1 0 eq) (by decide)
    rw [nib_actG p h _ hnoe 1, nib_actG p h c hnoc 1, nib_actG p h d hnod 1, hglue.2 _ hqne]
    exact mapNib_or p ⟨nib c _, no15_nib_lt15 hnoc _⟩ ⟨nib d _, no15_nib_lt15 hnod _⟩
      (by rw [← hglue.2 _ hqne]; exact no15_nib_lt15 hnoe _)
  have he'2 : ((e' >>> 8) &&& 15) = (((c' >>> 8) &&& 15) ||| ((d' >>> 8) &&& 15)) := by
    change nib e' 2 = (nib c' 2 ||| nib d' 2)
    have hqne : hCoord h 2 ≠ j := by
      intro eq; rw [← hhmap] at eq; exact absurd (hCoord_inj h 2 0 eq) (by decide)
    rw [nib_actG p h _ hnoe 2, nib_actG p h c hnoc 2, nib_actG p h d hnod 2, hglue.2 _ hqne]
    exact mapNib_or p ⟨nib c _, no15_nib_lt15 hnoc _⟩ ⟨nib d _, no15_nib_lt15 hnod _⟩
      (by rw [← hglue.2 _ hqne]; exact no15_nib_lt15 hnoe _)
  have hd'0_even : ((d' &&& 15) &&& 1) = 0 := by
    change (nib d' 0 &&& 1) = 0
    rw [nib_actG p h d hnod 0, hhmap]
    have hbit := mapNib_bit0 p i ⟨nib d j, no15_nib_lt15 hnod j⟩ hpmap
    rw [hdi] at hbit
    have hlt2 : (mapNib (pLut p) (nib d j) &&& 1) < 2 := and1_lt _
    have hne1 : (mapNib (pLut p) (nib d j) &&& 1) ≠ 1 := by
      intro h1; rw [h1] at hbit; simp at hbit
    omega
  have hnotSub' : (((c' &&& 15) &&& 14) &&& (d' &&& 15)) ≠ (d' &&& 15) := by
    rw [← he'0]
    change (nib e' 0 &&& nib d' 0) ≠ nib d' 0
    rw [nib_actG p h _ hnoe 0, nib_actG p h d hnod 0, hhmap]
    intro heq
    rw [← mapNib_and p ⟨nib (glue c d j i) j, no15_nib_lt15 hnoe j⟩ ⟨nib d j, no15_nib_lt15 hnod j⟩] at heq
    have hand_lt : (nib (glue c d j i) j &&& nib d j) < 15 := by
      have hlt : nib d j < 15 := no15_nib_lt15 hnod j
      have hle : (nib (glue c d j i) j &&& nib d j) ≤ nib d j := Nat.and_le_right
      omega
    exact hnsub (mapNib_inj p ⟨_, hand_lt⟩ ⟨nib d j, no15_nib_lt15 hnod j⟩ heq)
  have hnz' : ¬ ((d' &&& 15) = 0 ∧ ((d' >>> 4) &&& 15) = 0 ∧ ((d' >>> 8) &&& 15) = 0) := by
    rintro ⟨h0', h1', h2'⟩
    have hd'_lt : d' < 4096 := by simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hnod'; exact hnod'.1.1.1
    exact hnd' (zero_of_nibs_zero d' hd'_lt h0' h1' h2')
  have hr3' : isReach3 (d' &&& 15) ((d' >>> 4) &&& 15) ((d' >>> 8) &&& 15) = true := by
    simp only [isReach, Bool.and_eq_true] at hrd'; exact hrd'.2
  have h36 : delta36 c' d' e' ≤ 104 := by
    rw [delta36_eq_deltaSpecs, he'0, he'1, he'2]
    exact checkC_sound hch_c' (no15_nib_lt15 hnoc' 1) (no15_nib_lt15 hnoc' 2)
      (no15_nib_lt15 hnod' 0) (no15_nib_lt15 hnod' 1) (no15_nib_lt15 hnod' 2)
      (by rw [← he'1]; exact no15_nib_lt15 hnoe' 1)
      (by rw [← he'2]; exact no15_nib_lt15 hnoe' 2)
      hd'0_even hnotSub' hnz' hr3'
  have h144 : delta144 c d (glue c d j i) = 4 * delta36 c' d' e' := by
    rw [← delta144_actG p h c d (glue c d j i) hnoc hnod hnoe]
    exact delta144_eq_4_delta36 c' d' e' hnoc' hnod' hnoe'
  omega

-- Section B: Single-occupancy box projection and main derivation induction
def asg (h : Hole → Row) (v : V) : Bool := decide (h v.2 = v.1)

def inBox (c : Nat) (h : Hole → Row) : Prop :=
  ∀ j : Hole, bitIn (nib c j) (h j) = false

def BoxCovers (L : List Nat) (Q : C) : Prop :=
  (∀ h : Hole → Row, ClauseSat (asg h) Q) ∨
  (∃ x ∈ L, ∀ h : Hole → Row, ¬ ClauseSat (asg h) Q → inBox x h)

theorem asg_sat_coll (h : Hole → Row) {N : C} (hN : Coll N) : ClauseSat (asg h) N := by
  obtain ⟨i, k, j, hik, rfl⟩ := hN
  by_cases hi : h j = i
  · refine ⟨((k, j), false), by simp [colAx], ?_⟩
    simp [asg, hi, hik]
  · refine ⟨((i, j), false), by simp [colAx], ?_⟩
    simp [asg, hi]

theorem box_mix {R : C} {h1 h2 h' : Hole → Row}
    (h1u : ¬ ClauseSat (asg h1) R) (h2u : ¬ ClauseSat (asg h2) R)
    (hmix : ∀ q : Hole, h' q = h1 q ∨ h' q = h2 q) : ¬ ClauseSat (asg h') R := by
  rintro ⟨⟨⟨p, q⟩, b⟩, hl, hsat⟩
  rcases hmix q with hq | hq
  · apply h1u
    refine ⟨((p, q), b), hl, ?_⟩
    simpa [asg, hq] using hsat
  · apply h2u
    refine ⟨((p, q), b), hl, ?_⟩
    simpa [asg, hq] using hsat

theorem rowAx_covered (i : Row) :
    ∃ x ∈ initBoxes, ∀ h : Hole → Row, ¬ ClauseSat (asg h) (rowAx i) → inBox x h := by
  have hbit : ∀ i p : Row, p ≠ i → ∀ j : Hole,
      bitIn (nib ((1 <<< i.val) * 273) j) p = false := by decide +kernel
  have hmem : ∀ i : Row, ((1 <<< i.val) * 273) ∈ initBoxes := by decide +kernel
  refine ⟨(1 <<< i.val) * 273, hmem i, fun h hu j => ?_⟩
  have hne : h j ≠ i := by
    intro eq
    apply hu
    exact ⟨((i, j), true), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, by simp [asg, eq]⟩
  exact hbit i (h j) hne j

theorem nib_zero_of_all_bitIn_false : ∀ m : Fin 16, (∀ p : Row, bitIn m.val p = false) → m.val = 0 := by
  decide +kernel

theorem empty_forces_zero {x : Nat} (hlt : x < 4096) (hall : ∀ h : Hole → Row, inBox x h) :
    x = 0 := by
  have h0 : (x &&& 15) = 0 :=
    nib_zero_of_all_bitIn_false ⟨x &&& 15, and15_lt x⟩ (fun p => hall (fun _ => p) 0)
  have h1 : ((x >>> 4) &&& 15) = 0 :=
    nib_zero_of_all_bitIn_false ⟨(x >>> 4) &&& 15, and15_lt _⟩ (fun p => hall (fun _ => p) 1)
  have h2 : ((x >>> 8) &&& 15) = 0 :=
    nib_zero_of_all_bitIn_false ⟨(x >>> 8) &&& 15, and15_lt _⟩ (fun p => hall (fun _ => p) 2)
  exact zero_of_nibs_zero x hlt h0 h1 h2

theorem bitIn_zero_false : ∀ j : Hole, ∀ p : Row, bitIn (nib 0 j) p = false := by decide +kernel

theorem inBox_zero (h : Hole → Row) : inBox 0 h := fun j => bitIn_zero_false j (h j)

theorem bitIn_erase : ∀ m : Fin 16, ∀ i p : Row,
    (p = i ∨ bitIn m.val p = false) → bitIn (m.val &&& (15 ^^^ (1 <<< i.val))) p = false := by
  decide +kernel

theorem bitIn_or : ∀ a b : Fin 16, ∀ p : Row,
    bitIn a.val p = false → bitIn b.val p = false → bitIn (a.val ||| b.val) p = false := by
  decide +kernel

theorem bitIn_le_of_and : ∀ a b : Fin 16, ∀ p : Row,
    (a.val &&& b.val) = b.val → bitIn a.val p = false → bitIn b.val p = false := by
  decide +kernel

theorem bitIn_of_or_left : ∀ a b : Fin 16, ∀ p : Row,
    bitIn (a.val ||| b.val) p = false → bitIn a.val p = false := by
  decide +kernel

theorem bitIn_of_or_right : ∀ a b : Fin 16, ∀ p : Row,
    bitIn (a.val ||| b.val) p = false → bitIn b.val p = false := by
  decide +kernel

theorem nib_ne15_of_bitIn_false : ∀ m : Fin 16, ∀ p : Row,
    bitIn m.val p = false → m.val < 15 := by
  decide +kernel

theorem isReach_glue_of_ne15 : ∀ c0 c1 c2 d0 d1 d2 : Fin 15, ∀ j : Hole, ∀ i : Row,
    bitIn (match j.val with | 0 => c0.val | 1 => c1.val | _ => c2.val) i = true →
    (match j.val with
      | 0 => (c1.val ||| d1.val) < 15 ∧ (c2.val ||| d2.val) < 15
      | 1 => (c0.val ||| d0.val) < 15 ∧ (c2.val ||| d2.val) < 15
      | _ => (c0.val ||| d0.val) < 15 ∧ (c1.val ||| d1.val) < 15) →
    isReach (glue (pack3 c0.val c1.val c2.val) (pack3 d0.val d1.val d2.val) j i) = true := by
  -- Instead of 15^6, prove algebraically via 1-nibble lemma!
  intro c0 c1 c2 d0 d1 d2 j i hbi hne
  have h1 : ∀ a : Fin 15, ∀ r : Row, bitIn a.val r = true →
      (a.val &&& (15 ^^^ (1 <<< r.val))) < 15 ∧
      is3 (a.val &&& (15 ^^^ (1 <<< r.val))) = false := by decide +kernel
  have hp1 := nib_pack3 c0 c1 c2
  have hp2 := nib_pack3 d0 d1 d2
  unfold glue
  rw [hp1.1, hp1.2.1, hp1.2.2.1, hp2.1, hp2.2.1, hp2.2.2.1]
  fin_cases j
  · dsimp only at hbi hne ⊢
    obtain ⟨h0lt, h0n3⟩ := h1 c0 i hbi
    have hp := nib_pack3 ⟨_, h0lt⟩ ⟨_, hne.1⟩ ⟨_, hne.2⟩
    simp only [isReach, isReach3, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h0n3, Bool.false_and,
      Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, true_and]
    exact ⟨⟨Nat.ne_of_lt h0lt, Nat.ne_of_lt hne.1⟩, Nat.ne_of_lt hne.2⟩
  · dsimp only at hbi hne ⊢
    obtain ⟨h1lt, h1n3⟩ := h1 c1 i hbi
    have hp := nib_pack3 ⟨_, hne.1⟩ ⟨_, h1lt⟩ ⟨_, hne.2⟩
    simp only [isReach, isReach3, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h1n3, Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, true_and]
    exact ⟨⟨Nat.ne_of_lt hne.1, Nat.ne_of_lt h1lt⟩, Nat.ne_of_lt hne.2⟩
  · dsimp only at hbi hne ⊢
    obtain ⟨h2lt, h2n3⟩ := h1 c2 i hbi
    have hp := nib_pack3 ⟨_, hne.1⟩ ⟨_, hne.2⟩ ⟨_, h2lt⟩
    simp only [isReach, isReach3, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h2n3, Bool.and_false,
      Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, true_and]
    exact ⟨⟨Nat.ne_of_lt hne.1, Nat.ne_of_lt hne.2⟩, Nat.ne_of_lt h2lt⟩

set_option maxRecDepth 20000 in
theorem pack3_of_lt4096_check :
    checkRange (fun x => pack3 (x &&& 15) ((x >>> 4) &&& 15) ((x >>> 8) &&& 15) == x) 4096 = true := by
  decide +kernel

theorem pack3_of_lt4096 (x : Nat) (hlt : x < 4096) :
    pack3 (x &&& 15) ((x >>> 4) &&& 15) ((x >>> 8) &&& 15) = x :=
  beq_iff_eq.mp (checkRange_sound pack3_of_lt4096_check x hlt)

theorem glue_res_step {L : List Nat} {P N R : C} {v : V}
    (hLreach : ∀ x ∈ L, isReach x = true)
    (hP : BoxCovers L P) (hN : BoxCovers L N)
    (hp : (v, true) ∈ P) (hn : (v, false) ∈ N)
    (hR : R = P.erase (v, true) ∪ N.erase (v, false)) :
    BoxCovers L R ∨
    ∃ c ∈ L, ∃ d ∈ L, ∃ e : Nat, ValidStep c d e ∧
      ∀ h : Hole → Row, ¬ ClauseSat (asg h) R → inBox e h := by
  classical
  by_cases hRsat : ∀ h : Hole → Row, ClauseSat (asg h) R
  · exact Or.inl (Or.inl hRsat)
  rcases hP with hPsat | ⟨c, hcL, hcCov⟩
  · left
    rcases hN with hNsat | ⟨d, hdL, hdCov⟩
    · exact Or.inl (fun h => satResolve hR (hPsat h) (hNsat h))
    · exact Or.inr ⟨d, hdL, fun h hRu => hdCov h (fun hNs => hRu (satResolve hR (hPsat h) hNs))⟩
  rcases hN with hNsat | ⟨d, hdL, hdCov⟩
  · exact Or.inl (Or.inr ⟨c, hcL, fun h hRu => hcCov h (fun hPs => hRu (satResolve hR hPs (hNsat h)))⟩)
  by_cases hc0 : c = 0
  · exact Or.inl (Or.inr ⟨c, hcL, fun h _ => hc0 ▸ inBox_zero h⟩)
  by_cases hd0 : d = 0
  · exact Or.inl (Or.inr ⟨d, hdL, fun h _ => hd0 ▸ inBox_zero h⟩)
  rcases v with ⟨i, j⟩
  -- For any h unsat R: if h j != i then unsat P (so inBox c h); if h j = i then unsat N (so inBox d h)
  have hne_c : ∀ h : Hole → Row, ¬ ClauseSat (asg h) R → h j ≠ i → inBox c h := by
    intro h hRu hne
    apply hcCov h
    intro hPs
    apply hRu
    exact satResolve hR hPs ⟨((i, j), false), hn, by simp [asg, hne]⟩
  have heq_d : ∀ h : Hole → Row, ¬ ClauseSat (asg h) R → h j = i → inBox d h := by
    intro h hRu heq
    apply hdCov h
    intro hNs
    apply hRu
    exact satResolve hR ⟨((i, j), true), hp, by simp [asg, heq]⟩ hNs
  by_cases hex0 : ∃ h0 : Hole → Row, ¬ ClauseSat (asg h0) R ∧ h0 j = i
  · by_cases hex1 : ∃ h1 : Hole → Row, ¬ ClauseSat (asg h1) R ∧ h1 j ≠ i
    · obtain ⟨h0, h0u, h0j⟩ := hex0
      obtain ⟨h1, h1u, h1j⟩ := hex1
      have hrc := hLreach c hcL
      have hrd := hLreach d hdL
      have hnoc := isReach_no15 hrc
      have hnod := isReach_no15 hrd
      have hci_lt : ∀ q : Hole, nib c q < 15 := no15_nib_lt15 hnoc
      have hdi_lt : ∀ q : Hole, nib d q < 15 := no15_nib_lt15 hnod
      have hdi_false : bitIn (nib d j) i = false := by
        have := heq_d h0 h0u h0j j
        rwa [h0j] at this
      -- Every h unsat R satisfies bit conditions for e = glue c d j i
      have hcov_coords : ∀ h : Hole → Row, ¬ ClauseSat (asg h) R →
          bitIn (nib c j &&& (15 ^^^ (1 <<< i.val))) (h j) = false ∧
          ∀ q : Hole, q ≠ j → bitIn (nib c q ||| nib d q) (h q) = false := by
        intro h hRu
        constructor
        · apply bitIn_erase ⟨nib c j, by have := hci_lt j; omega⟩ i (h j)
          by_cases hhj : h j = i
          · exact Or.inl hhj
          · exact Or.inr (hne_c h hRu hhj j)
        · intro q hq
          let hp' : Hole → Row := fun r => if r = j then h1 j else h r
          have hp'u : ¬ ClauseSat (asg hp') R :=
            box_mix h1u hRu (fun r => by dsimp only [hp']; split <;> [exact Or.inl (by simp [*]); exact Or.inr rfl])
          have hp'j : hp' j ≠ i := by simp [hp', h1j]
          have hcq : bitIn (nib c q) (h q) = false := by
            have := hne_c hp' hp'u hp'j q
            simpa [hp', hq] using this
          let hn' : Hole → Row := fun r => if r = j then i else h r
          have hn'u : ¬ ClauseSat (asg hn') R :=
            box_mix h0u hRu (fun r => by dsimp only [hn']; split <;> [exact Or.inl (by simp [*]); exact Or.inr rfl])
          have hn'j : hn' j = i := by simp [hn']
          have hdq : bitIn (nib d q) (h q) = false := by
            have := heq_d hn' hn'u hn'j q
            simpa [hn', hq] using this
          exact bitIn_or ⟨nib c q, by have := hci_lt q; omega⟩ ⟨nib d q, by have := hdi_lt q; omega⟩ (h q) hcq hdq
      -- Check if bitIn (nib c j) i = false -> then c already covers R!
      by_cases hci_true : bitIn (nib c j) i = true
      · -- Check e_q < 15 for all q != j using h0!
        have hor_ne15 : ∀ q : Hole, q ≠ j → (nib c q ||| nib d q) < 15 := by
          intro q hq
          have hbf := (hcov_coords h0 h0u).2 q hq
          have hor16 : ∀ a b : Fin 15, (a.val ||| b.val) < 16 := by decide +kernel
          exact nib_ne15_of_bitIn_false ⟨_, hor16 ⟨nib c q, hci_lt q⟩ ⟨nib d q, hdi_lt q⟩⟩ (h0 q) hbf
        let e := glue c d j i
        have hre : isReach e = true := by
          have hc_lt : c < 4096 := by simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hnoc; exact hnoc.1.1.1
          have hd_lt : d < 4096 := by simp only [no15, Bool.and_eq_true, decide_eq_true_eq] at hnod; exact hnod.1.1.1
          have hcp : c = pack3 (c &&& 15) ((c >>> 4) &&& 15) ((c >>> 8) &&& 15) := (pack3_of_lt4096 c hc_lt).symm
          have hdp : d = pack3 (d &&& 15) ((d >>> 4) &&& 15) ((d >>> 8) &&& 15) := (pack3_of_lt4096 d hd_lt).symm
          change isReach (glue c d j i) = true
          rw [hcp, hdp]
          apply isReach_glue_of_ne15 ⟨_, hci_lt 0⟩ ⟨_, hci_lt 1⟩ ⟨_, hci_lt 2⟩
            ⟨_, hdi_lt 0⟩ ⟨_, hdi_lt 1⟩ ⟨_, hdi_lt 2⟩ j i
          · fin_cases j <;> exact hci_true
          · fin_cases j
            · exact ⟨hor_ne15 1 (by decide), hor_ne15 2 (by decide)⟩
            · exact ⟨hor_ne15 0 (by decide), hor_ne15 2 (by decide)⟩
            · exact ⟨hor_ne15 0 (by decide), hor_ne15 1 (by decide)⟩
        have hnoe := isReach_no15 hre
        have hgn := nib_glue c d j i hnoc hnod hnoe
        have heCov : ∀ h : Hole → Row, ¬ ClauseSat (asg h) R → inBox e h := by
          intro h hRu q
          by_cases hqj : q = j
          · subst q; rw [hgn.1]; exact (hcov_coords h hRu).1
          · rw [hgn.2 q hqj]; exact (hcov_coords h hRu).2 q hqj
        -- Check if (nib e j &&& nib d j) = nib d j -> then d already covers R!
        by_cases hsub : (nib e j &&& nib d j) = nib d j
        · left; right
          refine ⟨d, hdL, fun h hRu q => ?_⟩
          have heq := heCov h hRu q
          by_cases hqj : q = j
          · subst q
            exact bitIn_le_of_and ⟨nib e j, by have := no15_nib_lt15 hnoe j; omega⟩
              ⟨nib d j, by have := hdi_lt j; omega⟩ (h j) hsub heq
          · rw [hgn.2 q hqj] at heq
            exact bitIn_of_or_right ⟨nib c q, by have := hci_lt q; omega⟩
              ⟨nib d q, by have := hdi_lt q; omega⟩ (h q) heq
        · right
          exact ⟨c, hcL, d, hdL, e, ⟨hrc, hrd, hc0, hd0, j, i, hci_true, hdi_false, rfl, hre, hsub⟩, heCov⟩
      · -- bitIn (nib c j) i = false -> c already covers R!
        left; right
        refine ⟨c, hcL, fun h hRu q => ?_⟩
        by_cases hqj : q = j
        · subst q
          by_cases hhj : h j = i
          · rw [hhj]; exact Bool.eq_false_iff.mpr hci_true
          · exact hne_c h hRu hhj j
        · have hor := (hcov_coords h hRu).2 q hqj
          exact bitIn_of_or_left ⟨nib c q, by have := hci_lt q; omega⟩
            ⟨nib d q, by have := hdi_lt q; omega⟩ (h q) hor
    · -- All h unsat R have h j = i -> d covers R!
      left; right
      refine ⟨d, hdL, fun h hRu => heq_d h hRu ?_⟩
      by_contra hne
      exact hex1 ⟨h, hRu, hne⟩
  · -- All h unsat R have h j != i -> c covers R!
    left; right
    refine ⟨c, hcL, fun h hRu => hne_c h hRu ?_⟩
    intro heq
    exact hex0 ⟨h, hRu, heq⟩

theorem collect {π : List C} (h : IsDerivation (PHP 4 3) π) :
    ∃ (A U : Finset C) (L : List Nat) (t : Nat),
      A.card + U.card + t ≤ π.length ∧
      Absorbs π A ∧
      Controls π U ∧
      (∀ x ∈ initBoxes, x ∈ L) ∧
      (∀ x ∈ L, isReach x = true) ∧
      Psi144 L ≤ 416 * t ∧
      (∀ Q ∈ π, BoxCovers L Q) := by
  classical
  induction h with
  | nil =>
    refine ⟨∅, ∅, initBoxes, 0, by simp, by simp [Absorbs], by simp [Controls],
      fun _ hx => hx, initBoxes_reach, by simp [Psi144_init], by simp⟩
  | @ax π R _ hR ih =>
    obtain ⟨A, U, L, t, hbud, ha, hc, hinit, hreach, hpsi, hcov⟩ := ih
    refine ⟨insert R A, U, L, t, ?_, ?_, ?_, hinit, hreach, hpsi, ?_⟩
    · have := Finset.card_insert_le R A
      simp only [List.length_cons]
      omega
    · intro a hA Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hA Q (Finset.mem_insert_self _ _) hR
      · exact ha a (fun B hB hBP => hA B (Finset.mem_insert_of_mem hB) hBP) Q hQ
    · intro a hrows hcols Q hQ hnc
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hrows Q hR hnc
      · exact hc a hrows hcols Q hQ hnc
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · rcases phpCases.mp hR with ⟨i, rfl⟩ | hcol
        · obtain ⟨x, hx, hxc⟩ := rowAx_covered i
          exact Or.inr ⟨x, hinit x hx, hxc⟩
        · exact Or.inl (fun h => asg_sat_coll h hcol)
      · exact hcov Q hQ
  | @res π P N R _ hP hN hR ih =>
    obtain ⟨v, hp, hn, heq⟩ := hR
    obtain ⟨A, U, L, t, hbud, ha, hc, hinit, hreach, hpsi, hcov⟩ := ih
    have ha' : Absorbs (R :: π) A := by
      intro a hA Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact satResolve heq (ha a hA P hP) (ha a hA N hN)
      · exact ha a hA Q hQ
    by_cases hcolN : Coll N
    · refine ⟨A, insert N U, L, t, ?_, ha', ?_, hinit, hreach, hpsi, ?_⟩
      · have := Finset.card_insert_le N U
        simp only [List.length_cons]
        omega
      · intro a hrows hcols Q hQ hnc
        have ihc := hc a hrows (fun B hBU hBC => hcols B (Finset.mem_insert_of_mem hBU) hBC)
        rcases List.mem_cons.mp hQ with rfl | hQ
        · have sP := ihc P hP (fun hcol => collisionNoPos hcol v hp)
          have sN := hcols N (Finset.mem_insert_self _ _) hcolN
          exact satResolve heq sP sN
        · exact ihc Q hQ hnc
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · rcases hcov P hP with hPsat | ⟨x, hxL, hxCov⟩
          · exact Or.inl (fun h => satResolve heq (hPsat h) (asg_sat_coll h hcolN))
          · exact Or.inr ⟨x, hxL, fun h hRu => hxCov h (fun hPs => hRu (satResolve heq hPs (asg_sat_coll h hcolN)))⟩
        · exact hcov Q hQ
    · have hc' : Controls (R :: π) U := by
        intro a hrows hcols Q hQ hnc
        have ihc := hc a hrows hcols
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact satResolve heq (ihc P hP (fun hcol => collisionNoPos hcol v hp)) (ihc N hN hcolN)
        · exact ihc Q hQ hnc
      rcases glue_res_step hreach (hcov P hP) (hcov N hN) hp hn heq with hRcov | ⟨c, hcL, d, hdL, e, hstep, heCov⟩
      · refine ⟨A, U, L, t + 1, ?_, ha', hc', hinit, hreach, by omega, ?_⟩
        · simp only [List.length_cons]; omega
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ
          · exact hRcov
          · exact hcov Q hQ
      · refine ⟨A, U, e :: L, t + 1, ?_, ha', hc', ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro x hx; exact List.mem_cons_of_mem e (hinit x hx)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · obtain ⟨_, _, _, _, _, _, _, _, _, hre, _⟩ := hstep; exact hre
          · exact hreach x hx
        · have hle1 := Psi144_cons_le (e := e) hcL hdL
          have hle2 := delta144_le_416 hstep
          omega
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ
          · exact Or.inr ⟨e, List.mem_cons_self .., heCov⟩
          · rcases hcov Q hQ with hQsat | ⟨x, hxL, hxCov⟩
            · exact Or.inl hQsat
            · exact Or.inr ⟨x, List.mem_cons_of_mem e hxL, hxCov⟩

theorem refutationLower {π : List C} (hπ : IsRefutation (PHP 4 3) π) :
    52 ≤ π.length := by
  obtain ⟨A, U, L, t, hbud, ha, hc, _, hreach, hpsi, hcov⟩ := collect hπ.1
  have hab := Finset.card_le_card (requiredAxioms ha hπ.2)
  rw [axiomBank_card] at hab
  have hub := Finset.card_le_card (requiredCollisions hc hπ.2)
  rw [collisionBank_card] at hub
  have h0L : 0 ∈ L := by
    rcases hcov ∅ hπ.2 with hsat | ⟨x, hxL, hxCov⟩
    · exact (emptyUnsat (asg (fun _ => 0)) (hsat (fun _ => 0))).elim
    · have hlt : x < 4096 := by
        have hr := hreach x hxL
        simp only [isReach, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact hr.1
      have hx0 : x = 0 := empty_forces_zero hlt (fun h => hxCov h (emptyUnsat (asg h)))
      exact hx0 ▸ hxL
  have hlow := Psi144_zero_le h0L
  omega

end PEqualNP.Outside.L_pcx_150_aux

theorem PEqualNP.Outside.L_pcx_150 : ¬ (∃ π : List (PEqualNP.ProofComplexity.Clause (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsRefutation (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ 51) := by
  rintro ⟨π, hπ, hlen⟩
  have := PEqualNP.Outside.L_pcx_150_aux.refutationLower hπ
  omega


namespace PEqualNP.Outside.L_pcx_712.Bridge

open Relation Classical

abbrev Walk (E : ℕ → ℕ → Prop) := Relation.ReflTransGen E

theorem walk_le {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
    {i j : ℕ} (w : Walk E i j) : j ≤ i := by
  induction w with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact (Nat.le_of_lt (dec e)).trans ih

theorem walk_sub {E E' : ℕ → ℕ → Prop} (sub : ∀ {i j}, E i j → E' i j)
    {i j : ℕ} (w : Walk E i j) : Walk E' i j := by
  induction w with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (sub e)
end PEqualNP.Outside.L_pcx_712.Bridge
open PEqualNP.Outside.L_pcx_712.Bridge PEqualNP.ProofComplexity

namespace PEqualNP.Outside.L_pcx_712.Graph

abbrev ClauseMap (V : Type) := Nat → LinClause V
abbrev Parents := Nat → List Nat

def Rule {V : Type} [DecidableEq V] (F : Set (LinClause V))
    (C : ClauseMap V) (P : Parents) (i : Nat) : Prop :=
    (P i = [] ∧ C i ∈ F) ∨
    (∃ j < i, P i = [j] ∧ (∀ a, LinClauseSat a (C j) → LinClauseSat a (C i))) ∨
    (∃ j < i, ∃ k < i, P i = [j, k] ∧ IsLinResolvent (C j) (C k) (C i))

def Encoded {V : Type} [DecidableEq V] (F : Set (LinClause V))
    (C : ClauseMap V) (P : Parents) (lines : List (LinClause V)) : Prop :=
  (∀ i < lines.length, Rule F C P i) ∧
  (∀ D, D ∈ lines ↔ ∃ i < lines.length, C i = D)

theorem rule_congr {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C D : ClauseMap V} {P Q : Parents} {i : Nat}
    (same : ∀ j ≤ i, D j = C j) (parents : Q i = P i)
    (h : Rule F C P i) : Rule F D Q i := by
  rw [Rule, parents, same i le_rfl]
  rcases h with h | ⟨j, ji, e, weak⟩ | ⟨j, ji, k, ki, e, res⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, ji, e, by simpa only [same _ ji.le] using weak⟩)
  · exact Or.inr (Or.inr ⟨j, ji, k, ki, e, by simpa only [same _ ji.le, same _ ki.le] using res⟩)

theorem extend {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} {C : ClauseMap V} {P : Parents} (enc : Encoded F C P π)
    (D : LinClause V) (q : List Nat)
    (hr : Rule F (Function.update C π.length D) (Function.update P π.length q) π.length) :
    Encoded F (Function.update C π.length D) (Function.update P π.length q) (D :: π) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have ib : i ≤ π.length := Nat.lt_succ_iff.1 (by simpa only [List.length_cons] using hi)
    rcases eq_or_lt_of_le ib with rfl | lt
    · exact hr
    · refine rule_congr (fun j ji => Function.update_of_ne (ne_of_lt (ji.trans_lt lt)) _ _) ?_ (enc.1 i lt)
      exact Function.update_of_ne (ne_of_lt lt) _ _
  · intro A
    simp only [List.mem_cons, List.length_cons]
    constructor
    · intro h
      rcases h with rfl | h
      · exact ⟨π.length, Nat.lt_succ_self _, by simp⟩
      · obtain ⟨i, hi, eq⟩ := (enc.2 _).1 h
        exact ⟨i, by omega, by simpa [Function.update_of_ne (ne_of_lt hi)] using eq⟩
    · rintro ⟨i, hi, eq⟩
      have ib : i ≤ π.length := by omega
      rcases eq_or_lt_of_le ib with rfl | lt
      · exact Or.inl (by simpa using eq.symm)
      · exact Or.inr ((enc.2 _).2 ⟨i, lt, by simpa [Function.update_of_ne (ne_of_lt lt)] using eq⟩)

theorem build_graph {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (der : IsLinDerivation F π) : ∃ C P, Encoded F C P π := by
  induction der with
  | nil => exact ⟨fun _ => ∅, fun _ => [], by simp [Encoded]⟩
  | @ax π D _ hD ih =>
    obtain ⟨C, P, enc⟩ := ih
    refine ⟨_, _, extend enc D [] ?_⟩
    exact Or.inl (by simpa using hD)
  | @res π D H R _ d h res ih =>
    obtain ⟨C, P, enc⟩ := ih
    obtain ⟨i, hi, di⟩ := (enc.2 _).1 d
    obtain ⟨j, hj, ej⟩ := (enc.2 _).1 h
    refine ⟨_, _, extend enc R [i, j] (Or.inr (Or.inr ⟨i, hi, j, hj, by simp, ?_⟩))⟩
    simpa [Function.update_of_ne (ne_of_lt hi), Function.update_of_ne (ne_of_lt hj), di, ej] using res
  | @weak π D R _ hD hw ih =>
    obtain ⟨C, P, enc⟩ := ih
    obtain ⟨i, hi, eq⟩ := (enc.2 _).1 hD
    refine ⟨_, _, extend enc R [i] (Or.inr (Or.inl ⟨i, hi, by simp, ?_⟩))⟩
    simpa [Function.update_of_ne (ne_of_lt hi), eq] using hw

def Edge (P : Parents) (i j : Nat) : Prop := j ∈ P i

theorem edge_desc {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {i j : Nat} (h : Rule F C P i)
    (e : Edge P i j) : j < i := by
  rcases h with ⟨r, _⟩ | ⟨k, ki, r, _⟩ | ⟨k, ki, m, mi, r, _⟩
  · simp [Edge, r] at e
  · have eq : j = k := by simpa [Edge, r] using e
    simpa [eq] using ki
  · simp only [Edge, r, List.mem_cons, List.mem_nil_iff, or_false] at e
    rcases e with rfl | rfl <;> assumption

def FalseAt {V : Type} (C : ClauseMap V) (a : V → Bool) (i : Nat) : Prop :=
  ¬ LinClauseSat a (C i)

theorem resolve_branch {V : Type} [DecidableEq V] {D H R : LinClause V}
    (a : V → Bool) {f : Finset V}
    (rr : R = D.erase (f, false) ∪ H.erase (f, true))
    (fr : ¬ LinClauseSat a R) :
    if Odd (f.filter (fun x => a x = true)).card
    then ¬ LinClauseSat a D else ¬ LinClauseSat a H := by
  subst R
  by_cases h : Odd (f.filter (fun x => a x = true)).card
  · rw [ite_eq_left h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat
  · rw [ite_eq_right h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat

theorem follow {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {n : Nat} (rule : ∀ i < n, Rule F C P i) (a : V → Bool)
    {i : Nat} (hi : i < n) (fi : FalseAt C a i) :
    ∃ j, P j = [] ∧ C j ∈ F ∧ FalseAt C a j ∧
      Walk (fun u v => Edge P u v ∧ FalseAt C a v) i j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have visit : ∀ j < i, Edge P i j → FalseAt C a j →
        ∃ k, P k = [] ∧ C k ∈ F ∧ FalseAt C a k ∧
          Walk (fun u v => Edge P u v ∧ FalseAt C a v) i k := by
      intro j lt ej fj
      obtain ⟨k, p0, fm, fk, w⟩ := ih j lt (lt.trans hi) fj
      exact ⟨k, p0, fm, fk, Relation.ReflTransGen.head ⟨ej, fj⟩ w⟩
    rcases rule i hi with ⟨p0, hF⟩ | ⟨j, ji, pp, hw⟩ | ⟨j, ji, k, ki, pp, f, h1, h2, rr⟩
    · exact ⟨i, p0, hF, fi, .refl⟩
    · exact visit j ji (by simp [Edge, pp]) (fun h => fi (hw a h))
    · have br := resolve_branch a rr fi
      split at br
      · exact visit j ji (by simp [Edge, pp]) br
      · exact visit k ki (by simp [Edge, pp]) br

theorem first_false {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {π : List (LinClause V)}
    (graph : Encoded F C P π) (empty : ∅ ∈ π)
    (axsat : ∀ D ∈ F, ∃ a, LinClauseSat a D) :
    ∃ r < π.length, (∀ a, FalseAt C a r) ∧
      (∀ j < r, ∃ a, LinClauseSat a (C j)) ∧
      ∃ j < r, ∃ k < r, j ≠ k ∧ P r = [j, k] ∧ ∃ f : Finset V,
          f ≠ ∅ ∧ ∀ a, if Odd (f.filter (fun x => a x = true)).card
            then FalseAt C a j else FalseAt C a k := by
  classical
  have existsFalse : ∃ j, j < π.length ∧ ∀ a, FalseAt C a j := by
    obtain ⟨j, hj, he⟩ := (graph.2 _).1 empty
    exact ⟨j, hj, by simp [FalseAt, he, LinClauseSat]⟩
  let r := Nat.find existsFalse
  obtain ⟨ri, fr⟩ := Nat.find_spec existsFalse
  have prev : ∀ j < r, ∃ a, LinClauseSat a (C j) := by
    intro j hj
    by_contra! h
    exact Nat.find_min existsFalse hj ⟨hj.trans ri, h⟩
  refine ⟨r, ri, fr, prev, ?_⟩
  rcases graph.1 r ri with ⟨_, hF⟩ | ⟨j, jr, _, hw⟩ | ⟨j, jr, k, kr, p, f, df, dk, rr⟩
  · obtain ⟨a, ha⟩ := axsat _ hF
    exact (fr a ha).elim
  · obtain ⟨a, ha⟩ := prev j jr
    exact (fr a (hw a ha)).elim
  · have br : ∀ a, if Odd (f.filter (fun x => a x = true)).card
      then FalseAt C a j else FalseAt C a k := fun a => resolve_branch a rr (fr a)
    have ne : j ≠ k := by
      intro eq
      obtain ⟨a, sat⟩ := prev j jr
      have no := br a
      rw [eq] at no sat
      split at no <;> exact no sat
    have nz : f ≠ ∅ := by
      intro eq
      obtain ⟨a, sat⟩ := prev k kr
      exact (by simpa [eq] using br a : FalseAt C a k) sat
    exact ⟨j, jr, k, kr, ne, p, f, nz, br⟩

open scoped BigOperators

def LocalEdge (P : Parents) (r i j : Nat) : Prop := i ≤ r ∧ Edge P i j

noncomputable def Live (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Finset.range (r+1)).filter (fun v => Walk (LocalEdge P r) r v)

theorem bounded_edge {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {i j : Nat} (e : LocalEdge P r i j) : j < i := edge_desc (rules i e.1) e.2

theorem live_iff {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i : Nat} (rules : ∀ i ≤ r, Rule F C P i) :
    i ∈ Live P r ↔ Walk (LocalEdge P r) r i := by
  classical
  simp only [Live, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun w => ⟨walk_le (bounded_edge rules) w, w⟩⟩

theorem live_closed {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i j : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (hi : i ∈ Live P r) (e : Edge P i j) :
    j ∈ Live P r := by
  have w := (live_iff rules).1 hi
  exact (live_iff rules).2 (.tail w ⟨walk_le (bounded_edge rules) w, e⟩)

def InDegree (P : Parents) (s : Finset Nat) (j : Nat) : Nat :=
  ∑ i ∈ s, (P i).count j

theorem inDegree_pos {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r j : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (hj : j ∈ Live P r) (ne : j ≠ r) : 1 ≤ InDegree P (Live P r) j := by
  obtain ⟨i, wi, ei⟩ := ((live_iff rules).1 hj).cases_tail.resolve_left ne
  have im : i ∈ Live P r := (live_iff rules).2 wi
  have h := Finset.single_le_sum (f := fun u => (P u).count j) (fun _ _ => Nat.zero_le _) im
  exact (Nat.succ_le_of_lt (List.count_pos_iff.2 ei.2)).trans h

noncomputable def WithArity (P : Parents) (r n : Nat) : Finset Nat :=
  (Live P r).filter (fun j => (P j).length = n)

theorem walk_localize {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {a : V → Bool} {i j : Nat} (hi : i ≤ r)
    (w : Walk (fun u v => Edge P u v ∧ FalseAt C a v) i j) :
    Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j ∧ j ≤ r := by
  induction w with
  | refl => exact ⟨.refl, hi⟩
  | tail _ e ih =>
    have next := (edge_desc (rules _ ih.2) e.1).le.trans ih.2
    exact ⟨.tail ih.1 ⟨⟨ih.2, e.1⟩, next, e.2⟩, next⟩

theorem localized_route {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (a : V → Bool) {i : Nat} (hi : i ≤ r) (fi : FalseAt C a i) :
    ∃ j, P j = [] ∧ C j ∈ F ∧ FalseAt C a j ∧
      Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j := by
  obtain ⟨j, h0, ha, ff, w⟩ := follow (n := r+1)
    (fun i hi => rules i (Nat.lt_succ_iff.1 hi)) a (Nat.lt_succ_iff.2 hi) fi
  exact ⟨j, h0, ha, ff, (walk_localize rules hi w).1⟩

theorem live_card_le (P : Parents) (r : Nat) : (Live P r).card ≤ r + 1 := by
  classical
  unfold Live
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem unique_leaves {V κ : Type} [DecidableEq V] [Fintype κ]
    {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (fr : ∀ a, FalseAt C a r)
    (ax : κ → LinClause V) (exh : F = Set.range ax)
    (critical : ∀ k, ∃ a : V → Bool, ∀ j, ¬ LinClauseSat a (ax j) ↔ j = k) :
    ∃ leaf : κ → Nat, Function.Injective leaf ∧
      (∀ k, leaf k ∈ WithArity P r 0 ∧ C (leaf k) = ax k) ∧
      Fintype.card κ ≤ (WithArity P r 0).card ∧
      ((WithArity P r 0).card = Fintype.card κ →
        ∀ j ∈ WithArity P r 0, ∃ k, leaf k = j) := by
  classical
  have located : ∀ k, ∃ j, j ∈ WithArity P r 0 ∧ C j = ax k := by
    intro k
    obtain ⟨a, cert⟩ := critical k
    obtain ⟨j, hj, hc, ff, w⟩ := localized_route rules a le_rfl (fr a)
    rw [exh] at hc
    obtain ⟨k', hk'⟩ := hc
    have h : ¬ LinClauseSat a (ax k') := by simpa [FalseAt, hk'] using ff
    have eq := (cert k').1 h
    subst k'
    refine ⟨j, ?_, hk'.symm⟩
    simp only [WithArity, Finset.mem_filter, hj, List.length_nil, and_true]
    exact (live_iff rules).2 (walk_sub (fun e => e.1) w)
  choose leaf spec using located
  have inj : Function.Injective leaf := by
    intro u v h
    obtain ⟨a, cert⟩ := critical u
    have hEq := (spec u).2.symm.trans ((congrArg C h).trans (spec v).2)
    have no := (cert u).2 rfl
    rw [hEq] at no
    exact ((cert v).1 no).symm
  have ss : Finset.univ.image leaf ⊆ WithArity P r 0 := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hj
    exact (spec k).1
  have card : (Finset.univ.image leaf).card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
  refine ⟨leaf, inj, spec, by simpa [card] using Finset.card_le_card ss, ?_⟩
  intro eq j hj
  have e : Finset.univ.image leaf = WithArity P r 0 :=
    Finset.eq_of_subset_of_card_le ss (by rw [eq, card])
  rw [← e] at hj
  obtain ⟨k, _, e⟩ := Finset.mem_image.1 hj
  exact ⟨k, e⟩

noncomputable def useful {V : Type} (R : LinClause V) : Bool := by
  classical
  exact decide (∃ a, ¬ LinClauseSat a R)

theorem useful_spec {V : Type} (R : LinClause V) :
    useful R = true ↔ ∃ a, ¬ LinClauseSat a R := by
  classical
  simp [useful]

theorem prune_taut {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (der : IsLinDerivation F π) :
    IsLinDerivation F (π.filter useful) := by
  induction der with
  | nil => exact .nil
  | @ax π D _ hD ih =>
    simp only [List.filter_cons]
    split
    · exact .ax ih hD
    · exact ih
  | @res π D H R _ d h resolvent ih =>
    simp only [List.filter_cons]
    by_cases ur : useful R = true
    · rw [ite_eq_left ur]
      obtain ⟨f, df, hf, rr⟩ := resolvent
      by_cases ud : useful D = true
      · have md := List.mem_filter.2 ⟨d, ud⟩
        by_cases uh : useful H = true
        · exact .res ih md (List.mem_filter.2 ⟨h, uh⟩) ⟨f, df, hf, rr⟩
        · exact .weak ih md (by
            intro a sat
            by_contra no
            have b := resolve_branch a rr no
            split at b
            · exact b sat
            · exact uh ((useful_spec _).2 ⟨a, b⟩))
      · have weak : ∀ a, LinClauseSat a H → LinClauseSat a R := by
          intro a sat
          by_contra no
          have b := resolve_branch a rr no
          split at b
          · exact ud ((useful_spec _).2 ⟨a, b⟩)
          · exact b sat
        obtain ⟨a, ff⟩ := (useful_spec _).1 ur
        have hu : useful H = true := (useful_spec _).2 ⟨a, fun s => ff (weak a s)⟩
        exact .weak ih (List.mem_filter.2 ⟨h, hu⟩) weak
    · rw [ite_eq_right ur]
      exact ih
  | @weak π D R _ hD hw ih =>
    simp only [List.filter_cons]
    by_cases ur : useful R = true
    · rw [ite_eq_left ur]
      obtain ⟨a, no⟩ := (useful_spec _).1 ur
      exact .weak ih (List.mem_filter.2 ⟨hD, (useful_spec _).2 ⟨a, fun h => no (hw a h)⟩⟩) hw
    · rw [ite_eq_right ur]
      exact ih

theorem encoded_useful {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} {C : ClauseMap V} {P : Parents}
    (h : Encoded F C P (π.filter useful)) {i : Nat} (hi : i < (π.filter useful).length) :
    ∃ a, FalseAt C a i := by
  have mm := (h.2 _).2 ⟨i, hi, rfl⟩
  exact (useful_spec _).1 (List.mem_filter.1 mm).2

end PEqualNP.Outside.L_pcx_712.Graph
namespace PEqualNP.Outside.L_pcx_712.Orientation

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem axis_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases h : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, h]

def lower (a : V → Bool) (S : Finset V) (v : V) : Bool :=
  if v ∈ S then false else a v

theorem filter_lower (a : V → Bool) (S f : Finset V) :
    f.filter (fun x => lower a S x = true) = (f.filter (fun x => a x = true)) \ S := by
  ext x
  by_cases hx : x ∈ S <;> simp [lower, hx]

theorem lower_sat (a : V → Bool) (S : Finset V) (q : LinEq V)
    (heven : ((q.1.filter (fun x => a x = true)) ∩ S).card % 2 = 0) :
    LinEqSat (lower a S) q ↔ LinEqSat a q := by
  unfold LinEqSat
  rw [filter_lower, Nat.odd_iff, Nat.odd_iff]
  have hc := Finset.card_sdiff_add_card_inter (q.1.filter (fun x => a x = true)) S
  have hh : ((q.1.filter (fun x => a x = true)) \ S).card % 2 = 1 ↔
      (q.1.filter (fun x => a x = true)).card % 2 = 1 := by omega
  exact iff_congr hh Iff.rfl

theorem weak_lost_neg_injective {C D : LinClause V} {f : Finset V}
    (shape : ∀ q ∈ D, q.1.card = 1 ∨ q.1 = f)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    {a : V → Bool} (hD : ¬ LinClauseSat a D)
    {v w : V} (hv : ({v}, false) ∈ C) (hw : ({w}, false) ∈ C)
    (hv' : ({v}, false) ∉ D) (hw' : ({w}, false) ∉ D) : v = w := by
  by_contra hne
  have hc : ¬ LinClauseSat a C := fun h => hD (weak _ h)
  have value {x : V} (hx : ({x}, false) ∈ C) : a x = true := by
    cases h : a x
    · exact False.elim (hc ⟨_, hx, (axis_sat _ _ _).2 h⟩)
    · rfl
  have hal : a v = true := value hv
  have har : a w = true := value hw
  have absent {x : V} (hx : a x = true) (hx' : ({x}, false) ∉ D)
      (s : Bool) : ({x}, s) ∉ D := by
    cases s
    · exact hx'
    · intro hm
      exact hD ⟨_, hm, (axis_sat _ _ _).2 hx⟩
  have protect {S : Finset V} (hs : S ⊆ {v, w})
      (hp : ((f.filter (fun x => a x = true)) ∩ S).card % 2 = 0) :
      ¬ LinClauseSat (lower a S) D := by
    rintro ⟨q, hq, h⟩
    apply hD
    refine ⟨q, hq, ?_⟩
    rcases shape q hq with h1 | hf
    · rcases q with ⟨Q, s⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      change Q = {x} at hx
      subst Q
      have hxS : x ∉ S := by
        intro hsx
        have hxv : x = v ∨ x = w := by simpa using hs hsx
        rcases hxv with rfl | rfl
        · exact absent hal hv' s hq
        · exact absent har hw' s hq
      exact (axis_sat _ _ _).2 (by
        simpa [lower, hxS] using (axis_sat _ _ _).1 h)
    · exact (lower_sat a S q (by simpa only [hf] using hp)).1 h
  have relapse {S : Finset V} (hs : S ⊆ {v, w})
      (hp : ((f.filter (fun x => a x = true)) ∩ S).card % 2 = 0)
      (hx : v ∈ S ∨ w ∈ S) : False := by
    apply protect hs hp
    apply weak
    rcases hx with h | h
    · exact ⟨_, hv, (axis_sat _ _ _).2 (by simp [lower, h])⟩
    · exact ⟨_, hw, (axis_sat _ _ _).2 (by simp [lower, h])⟩
  by_cases hvf : v ∈ f
  · by_cases hwf : w ∈ f
    · have hsub : ({v, w} : Finset V) ⊆ f.filter (fun x => a x = true) := by
        intro x hx
        rcases (show x = v ∨ x = w by simpa using hx) with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hvf, hal⟩
        · exact Finset.mem_filter.mpr ⟨hwf, har⟩
      apply relapse (S := {v, w}) (fun _ h => h) _ (Or.inl (by simp))
      rw [Finset.inter_eq_right.mpr hsub]
      simp [hne]
    · apply relapse (S := {w}) (by simp) _ (Or.inr (by simp))
      have he : (f.filter (fun x => a x = true)) ∩ {w} = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨h, rfl⟩
        exact hwf (Finset.mem_filter.mp h).1
      simp [he]
  · apply relapse (S := {v}) (by simp) _ (Or.inl (by simp))
    have he : (f.filter (fun x => a x = true)) ∩ {v} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨h, rfl⟩
      exact hvf (Finset.mem_filter.mp h).1
    simp [he]


def neg (v : V) : LinEq V := ({v}, false)

theorem loss_edge {E : ℕ → ℕ → Prop} {C : ℕ → LinClause V}
    {r t : ℕ} {v : V} (route : Relation.ReflTransGen E r t)
    (hroot : neg v ∉ C r) (htip : neg v ∈ C t) :
    ∃ i j, Relation.ReflTransGen E r i ∧ E i j ∧ Relation.ReflTransGen E j t ∧
      neg v ∉ C i ∧ neg v ∈ C j := by
  induction route with
  | refl => exact (hroot htip).elim
  | @tail u t walk step ih =>
    by_cases h : neg v ∈ C u
    · obtain ⟨i, j, pr, edge, su, hm, hp⟩ := ih h
      exact ⟨i, j, pr, edge, su.tail step, hm, hp⟩
    · exact ⟨u, t, walk, step, .refl, h, htip⟩

theorem loss_edge_internal {E : ℕ → ℕ → Prop} {j t : ℕ}
    (route : Relation.ReflTransGen E j t) (exit : ∃ k, E t k) : ∃ k, E j k := by
  rcases route.cases_head with rfl | ⟨k, hk, _⟩
  · exact exit
  · exact ⟨k,hk⟩

theorem loss_resolvent {C D R : LinClause V} {v : V} {f : Finset V}
    (hR : R = C.erase (f, false) ∪ D.erase (f, true))
    (hn : neg v ∉ R) (hm : neg v ∈ C ∨ neg v ∈ D) : neg v ∈ C ∧ neg v ∉ D ∧ f = {v} := by
  have hbad : neg v ∉ D := by
    intro h
    apply hn
    rw [hR]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp [neg], h⟩)
  have hC : neg v ∈ C := hm.resolve_right hbad
  refine ⟨hC, hbad, ?_⟩
  by_contra he
  apply hn
  rw [hR]
  apply Finset.mem_union_left
  exact Finset.mem_erase.mpr ⟨fun h => he ((congrArg Prod.fst h).symm), hC⟩

theorem collision_heads_card {S : Finset (Fin 4 × Fin 3)}
    (cover : ∀ (i j : Fin 4) (h : Fin 3), i ≠ j → (i, h) ∈ S ∨ (j, h) ∈ S) : 9 ≤ S.card := by
  let T := Finset.univ \ S
  have hinj : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin 3)) := by
    rintro ⟨i,h⟩ hi ⟨j,k⟩ hj eq
    change h = k at eq
    subst k
    have hi' : (i,h) ∉ S := (Finset.mem_sdiff.mp hi).2
    have hj' : (j,h) ∉ S := (Finset.mem_sdiff.mp hj).2
    by_cases he : i = j
    · simp [he]
    · exact False.elim ((cover i j h he).elim hi' hj')
  have hT : T.card ≤ 3 := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa using (Finset.card_le_univ (T.image Prod.snd))
  have hCard : T.card = 12 - S.card := by
    simp [T, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  omega

omit [DecidableEq V] in
theorem no_axis_in_form {a : V → Bool} {D : LinClause V} {v : V}
    (hD : ¬ LinClauseSat a D) (hav : a v = true) (hn : neg v ∉ D)
    {q : LinEq V} (hq : q ∈ D) (hcard : q.1.card = 1) : v ∉ q.1 := by
  intro h
  rcases q with ⟨Q, sign⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  change Q = {x} at hx
  subst Q
  have he : v = x := Finset.mem_singleton.mp h
  subst x
  cases sign
  · exact hn hq
  · exact hD ⟨_, hq, (axis_sat _ _ _).2 hav⟩

theorem keep_axis_free_parity (a : V → Bool) (q : LinEq V) {v : V}
    (hv : v ∉ q.1) : LinEqSat (lower a {v}) q ↔ LinEqSat a q := by
  apply lower_sat
  have h : (q.1.filter (fun x => a x = true)) ∩ {v} = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨hm, rfl⟩
    exact hv (Finset.mem_filter.mp hm).1
  simp [h]

theorem weak_lost_axis_supported {C D : LinClause V}
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    {a : V → Bool} (hD : ¬ LinClauseSat a D) {v : V}
    (hin : neg v ∈ C) (hout : neg v ∉ D) :
    ∃ q ∈ D, q.1.card ≠ 1 ∧ v ∈ q.1 := by
  have hav : a v = true := by
    cases h : a v
    · exact False.elim (hD (weak _ ⟨_, hin, (axis_sat _ _ _).2 h⟩))
    · rfl
  by_contra hn
  have hnew : LinClauseSat (lower a {v}) D := by
    exact weak _ ⟨_, hin, (axis_sat _ _ _).2 (by simp [lower])⟩
  obtain ⟨q, hq, hs⟩ := hnew
  have hv : v ∉ q.1 := by
    by_cases hcard : q.1.card = 1
    · exact no_axis_in_form hD hav hout hq hcard
    · exact fun h => hn ⟨q, hq, hcard, h⟩
  exact hD ⟨q, hq, (keep_axis_free_parity a q hv).1 hs⟩

theorem flip_axis_parity (a : V → Bool) (q : LinEq V) {v : V}
    (hv : v ∈ q.1) (hav : a v = true) :
    LinEqSat (lower a {v}) q ↔ ¬ LinEqSat a q := by
  unfold LinEqSat
  rw [filter_lower, Nat.odd_iff, Nat.odd_iff]
  have hs : ({v} : Finset V) ⊆ q.1.filter (fun x => a x = true) := by
    simp [hv, hav]
  have hn := Finset.card_sdiff_add_card_inter (q.1.filter (fun x => a x = true)) {v}
  rw [Finset.inter_eq_right.mpr hs, Finset.card_singleton] at hn
  have hops : ((q.1.filter (fun x => a x = true)) \ {v}).card % 2 = 1 ↔
      ¬ (q.1.filter (fun x => a x = true)).card % 2 = 1 := by omega
  cases q.2 <;> simp [hops]

theorem weak_pure_recovers_axis {C D : LinClause V}
    (pure : ∀ q ∈ D, q.1.card = 1)
    (weak : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D)
    {a : V → Bool} (hD : ¬ LinClauseSat a D) {q : LinEq V}
    (hq : q ∈ C) {v : V} (hv : v ∈ q.1) (hav : a v = true) : neg v ∈ D := by
  by_contra hn
  have hnq : ¬ LinEqSat a q := fun hs => hD (weak _ ⟨_, hq, hs⟩)
  have news : LinClauseSat (lower a {v}) D :=
    weak _ ⟨_, hq, (flip_axis_parity a q hv hav).2 hnq⟩
  obtain ⟨p, hp, hs⟩ := news
  have hvp : v ∉ p.1 := no_axis_in_form hD hav hn hp (pure p hp)
  exact hD ⟨p, hp, (keep_axis_free_parity a p hvp).1 hs⟩
end PEqualNP.Outside.L_pcx_712.Orientation
namespace PEqualNP.Outside.L_pcx_712.ParShape

variable {X : Type} [DecidableEq X]

abbrev Edge (P : ℕ → List ℕ) (i j : ℕ) : Prop := j ∈ P i
abbrev Reach (P : ℕ → List ℕ) := Relation.ReflTransGen (Edge P)

def Pivot (C : ℕ → Finset (X × Bool)) (P : ℕ → List ℕ) (i : ℕ) : Prop :=
  ∃ j k f, P i = [j,k] ∧ (f,false) ∈ C j ∧ (f,true) ∈ C k ∧
    C i = (C j).erase (f,false) ∪ (C k).erase (f,true)

structure Rules (C : ℕ → Finset (X × Bool)) (P : ℕ → List ℕ)
    (r u v : ℕ) : Prop where
  dec : ∀ {i j}, Edge P i j → j < i
  root : C r = ∅
  clean : ∀ {i}, Reach P r i → ∀ f, (f,false) ∈ C i → (f,true) ∉ C i
  cases : ∀ {i}, Reach P r i →
    (i = u ∨ i = v) ∨ (P i = [] ∧ C i = ∅) ∨
    (∃ j k, P i = [j,k] ∧ C i = C j ∪ C k) ∨ Pivot C P i

def opp (q : X × Bool) : X × Bool := (q.1, !q.2)

theorem all_origins {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v : ℕ}
    (R : Rules C P r u v) (i : ℕ) (hi : Reach P r i) : C i ⊆ C u ∪ C v := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases R.cases hi with (rfl | rfl) | ⟨_,heq⟩ | ⟨j,k,hp,hc⟩ | ⟨j,k,f,hp,_,_,hc⟩
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · simp [heq]
    all_goals
      have hj : Edge P i j := by simp [Edge,hp]
      have hk : Edge P i k := by simp [Edge,hp]
      have sj := ih j (R.dec hj) (hi.tail hj)
      have sk := ih k (R.dec hk) (hi.tail hk)
      intro x hx
      rw [hc] at hx
      rcases Finset.mem_union.mp hx with hm | hm
      · apply sj
        first | exact hm | exact Finset.mem_of_mem_erase hm
      · apply sk
        first | exact hm | exact Finset.mem_of_mem_erase hm

def Built (C : ℕ → Finset (X × Bool)) (u v i : ℕ) : Prop :=
  ∃ a b : Bool, (a = true → u ≤ i) ∧ (b = true → v ≤ i) ∧
    C i = (if a then C u else ∅) ∪ (if b then C v else ∅)

theorem before_first {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v t : ℕ}
    (R : Rules C P r u v) (no : ∀ i < t, Reach P r i → ¬ Pivot C P i)
    (i : ℕ) (hi : Reach P r i) (lt : i < t) : Built C u v i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases R.cases hi with (rfl | rfl) | ⟨hp,hc⟩ | ⟨j,k,hp,hc⟩ | piv
    · exact ⟨true, false, by simp, by simp, by simp⟩
    · exact ⟨false, true, by simp, by simp, by simp⟩
    · exact ⟨false, false, by simp, by simp, by simp [hc]⟩
    · have hj : Edge P i j := by simp [Edge,hp]
      have hk : Edge P i k := by simp [Edge,hp]
      have ji := R.dec hj
      have ki := R.dec hk
      obtain ⟨a,b,ha,hb,hj'⟩ := ih j ji (hi.tail hj) (ji.trans lt)
      obtain ⟨c,d,hc',hd,hk'⟩ := ih k ki (hi.tail hk) (ki.trans lt)
      refine ⟨a || c, b || d, ?_, ?_, ?_⟩
      · intro hab
        rcases (show a = true ∨ c = true by simpa using hab) with h | h
        · exact (ha h).trans ji.le
        · exact (hc' h).trans ki.le
      · intro hbd
        rcases (show b = true ∨ d = true by simpa using hbd) with h | h
        · exact (hb h).trans ji.le
        · exact (hd h).trans ki.le
      · rw [hc, hj', hk']
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [Finset.union_comm]
    · exact False.elim (no i lt hi piv)

theorem one_step_persist {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i j : ℕ}
    (R : Rules C P r u v) (hi : Reach P r i) (e : Edge P i j)
    (neU : i ≠ u) (neV : i ≠ v) {q : X × Bool} (hq : q ∈ C j)
    (missing : opp q ∉ C u ∪ C v) : q ∈ C i := by
  rcases R.cases hi with (he | he) | ⟨p0,_⟩ | ⟨a,b,eq,hu⟩ | ⟨a,b,f,eq,ha,hb,hu⟩
  · exact (neU he).elim
  · exact (neV he).elim
  · simp [Edge,p0] at e
  · rw [hu]
    rcases (show j = a ∨ j = b by simpa [Edge,eq] using e) with rfl | rfl
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ hq
  · rw [hu]
    have ea : Edge P i a := by simp [Edge,eq]
    have eb : Edge P i b := by simp [Edge,eq]
    rcases (show j = a ∨ j = b by simpa [Edge,eq] using e) with rfl | rfl
    · apply Finset.mem_union_left
      refine Finset.mem_erase.mpr ⟨?_,hq⟩
      intro h
      subst q
      exact missing (all_origins R b (hi.tail eb) (by simpa [opp] using hb))
    · apply Finset.mem_union_right
      refine Finset.mem_erase.mpr ⟨?_,hq⟩
      intro h
      subst q
      exact missing (all_origins R a (hi.tail ea) (by simpa [opp] using ha))

theorem unopposed_persists {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i : ℕ}
    (R : Rules C P r u v) (path : Reach P r i) (hu : u ≤ i) (hv : v ≤ i)
    {q : X × Bool} (hq : q ∈ C i) (miss : opp q ∉ C u ∪ C v) : q ∈ C r := by
  induction path with
  | refl => exact hq
  | @tail a b route e ih =>
    have ua := hu.trans_lt (R.dec e)
    have va := hv.trans_lt (R.dec e)
    exact ih ua.le va.le (one_step_persist R route e (ne_of_gt ua) (ne_of_gt va) hq miss)


theorem no_both_forms {A B : Finset (X × Bool)} {f : X} {q : X × Bool}
    (nA : (f,true) ∉ A) (nB : (f,false) ∉ B)
    (hq : q ∈ A.erase (f,false) ∪ B.erase (f,true)) :
    opp q ∈ A ∪ B → opp q ∈ A.erase (f,false) ∪ B.erase (f,true) := by
  have neg : q ≠ (f,false) := by
    intro h
    subst q
    rcases Finset.mem_union.mp hq with h | h
    · simp at h
    · exact nB (Finset.mem_of_mem_erase h)
  have pos : q ≠ (f,true) := by
    intro h
    subst q
    rcases Finset.mem_union.mp hq with h | h
    · exact nA (Finset.mem_of_mem_erase h)
    · simp at h
  intro ho
  rcases Finset.mem_union.mp ho with hm | hm
  · apply Finset.mem_union_left
    refine Finset.mem_erase.mpr ⟨?_,hm⟩
    intro e
    exact pos (by simpa [opp] using congrArg opp e)
  · apply Finset.mem_union_right
    refine Finset.mem_erase.mpr ⟨?_,hm⟩
    intro e
    exact neg (by simpa [opp] using congrArg opp e)

theorem built_single_source {C : ℕ → Finset (X × Bool)} {u v j : ℕ}
    (build : Built C u v j) {q : X × Bool} (hit : q ∈ C j)
    (avoid : opp q ∉ C j) (other : opp q ∈ C u ∪ C v) :
    (u ≤ j ∧ C j = C u) ∨ (v ≤ j ∧ C j = C v) := by
  obtain ⟨a,b,ha,hb,eq⟩ := build
  cases a <;> cases b
  · simp at eq
    rw [eq] at hit
    simp at hit
  · exact Or.inr ⟨hb rfl, by simpa using eq⟩
  · exact Or.inl ⟨ha rfl, by simpa using eq⟩
  · simp at eq
    exact False.elim (avoid (by rwa [eq]))

theorem single_form_sources {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v : ℕ}
    (R : Rules C P r u v) (existsPivot : ∃ i, Reach P r i ∧ Pivot C P i) :
    ∃ f : X, (C u = {(f,false)} ∧ C v = {(f,true)}) ∨
             (C u = {(f,true)} ∧ C v = {(f,false)}) := by
  classical
  let t := Nat.find existsPivot
  have found : Reach P r t ∧ Pivot C P t := Nat.find_spec existsPivot
  have earlier (i : ℕ) (lt : i < t) (hi : Reach P r i) : ¬ Pivot C P i := by
    intro piv
    exact (Nat.not_le_of_lt lt) (Nat.find_min' existsPivot ⟨hi,piv⟩)
  obtain ⟨j,k,f,hp,hj,hk,ht⟩ := found.2
  have ej : Edge P t j := by simp [Edge,hp]
  have ek : Edge P t k := by simp [Edge,hp]
  have rj := found.1.tail ej
  have rk := found.1.tail ek
  have jlt := R.dec ej
  have klt := R.dec ek
  have nhj := R.clean rj f hj
  have nhk : (f,false) ∉ C k := fun h => R.clean rk f h hk
  have js := built_single_source (before_first R earlier j rj jlt) hj
    (by simpa [opp] using nhj)
    (by simpa [opp] using all_origins R k rk hk)
  have ks := built_single_source (before_first R earlier k rk klt) hk
    (by simpa [opp] using nhk)
    (by simpa [opp] using all_origins R j rj hj)
  have hsource :
      ((u ≤ j ∧ C j = C u) ∧ (v ≤ k ∧ C k = C v)) ∨
      ((v ≤ j ∧ C j = C v) ∧ (u ≤ k ∧ C k = C u)) := by
    rcases js with a | a <;> rcases ks with b | b
    · exfalso
      apply nhj
      rwa [a.2, ← b.2]
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · exfalso
      apply nhj
      rwa [a.2, ← b.2]
  have hEnds : u ≤ t ∧ v ≤ t ∧ C u ∪ C v = C j ∪ C k := by
    rcases hsource with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.1.trans jlt.le, b.1.trans klt.le, by rw [a.2,b.2]⟩
    · exact ⟨b.1.trans klt.le, a.1.trans jlt.le, by rw [a.2,b.2,Finset.union_comm]⟩
  obtain ⟨hu,hv,he⟩ := hEnds
  have hEmpty : C t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    by_cases hq' : opp q ∈ C u ∪ C v
    · have hq'' : opp q ∈ C t := by
        rw [ht]
        apply no_both_forms nhj nhk (ht ▸ hq)
        simpa only [he] using hq'
      rcases q with ⟨g,b⟩
      cases b
      · exact R.clean found.1 g hq (by simpa [opp] using hq'')
      · exact R.clean found.1 g (by simpa [opp] using hq'') hq
    · have hbad := unopposed_persists R found.1 hu hv hq hq'
      simp [R.root] at hbad
  have ha : (C j).erase (f,false) = ∅ ∧ (C k).erase (f,true) = ∅ :=
    Finset.union_eq_empty.mp (ht.symm.trans hEmpty)
  have hj' : C j = {(f,false)} := by
    rw [← Finset.insert_erase hj, ha.1]
    rfl
  have hk' : C k = {(f,true)} := by
    rw [← Finset.insert_erase hk, ha.2]
    rfl
  refine ⟨f,?_⟩
  rcases hsource with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨a.2.symm.trans hj', b.2.symm.trans hk'⟩
  · exact Or.inr ⟨b.2.symm.trans hk', a.2.symm.trans hj'⟩

theorem pass_at {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i j : ℕ}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (hi : Reach P r i) (e : Edge P i j) (neU : i ≠ u) (neV : i ≠ v) :
    C j ⊆ C i := by
  rcases R.cases hi with (he | he) | ⟨p0,_⟩ | ⟨a,b,eq,hu⟩ | piv
  · exact (neU he).elim
  · exact (neV he).elim
  · simp [Edge,p0] at e
  · rw [hu]
    rcases (show j = a ∨ j = b by simpa [Edge,eq] using e) with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · exact (no i hi piv).elim

theorem pure_after_sources {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ} {r u v i : ℕ}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (hi : Reach P r i) (hu : u ≤ i) (hv : v ≤ i) : C i = ∅ := by
  induction hi with
  | refl => exact R.root
  | @tail a b path0 e ih =>
    have ult := hu.trans_lt (R.dec e)
    have vlt := hv.trans_lt (R.dec e)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := pass_at R no path0 e (ne_of_gt ult) (ne_of_gt vlt) hx
    rw [ih ult.le vlt.le] at h
    simp at h

theorem mark_to_reach {P : ℕ → List ℕ} {E : ℕ → ℕ → Prop} {i j : ℕ}
    (sub : ∀ {a b}, E a b → Edge P a b)
    (path : Relation.ReflTransGen E i j) : Reach P i j := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (sub e)

theorem passive_cross_core {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ}
    {E : ℕ → ℕ → Prop} {r u v i : ℕ} {q : X × Bool}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (sub : ∀ {a b}, E a b → Edge P a b)
    (path : Relation.ReflTransGen E r i) (bound : u ≤ i) (hit : q ∈ C i)
    (tail : Relation.ReflTransGen E i u) :
    ∃ j, Relation.ReflTransGen E r v ∧ E v j ∧ Relation.ReflTransGen E j u ∧ q ∈ C j := by
  induction path with
  | refl => simp [R.root] at hit
  | @tail a b path0 e ih =>
    by_cases h : a = v
    · subst a
      exact ⟨b,path0,e,tail,hit⟩
    · have dec := R.dec (sub e)
      have ul := bound.trans_lt dec
      have here := pass_at R no (mark_to_reach sub path0) (sub e) (ne_of_gt ul) h hit
      exact ih ul.le here (.head e tail)

theorem passive_cross {C : ℕ → Finset (X × Bool)} {P : ℕ → List ℕ}
    {E : ℕ → ℕ → Prop} {r u v : ℕ} {q : X × Bool}
    (R : Rules C P r u v) (no : ∀ n, Reach P r n → ¬ Pivot C P n)
    (sub : ∀ {a b}, E a b → Edge P a b)
    (path : Relation.ReflTransGen E r u) (hit : q ∈ C u) :
    ∃ j, Relation.ReflTransGen E r v ∧ E v j ∧ Relation.ReflTransGen E j u ∧ q ∈ C j :=
  passive_cross_core R no sub path (Nat.le_refl _) hit .refl

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

def parity (C : LinClause V) : LinClause V := C.filter (fun q => q.1.card ≠ 1)

omit [DecidableEq V] in
theorem parity_mem {C : LinClause V} {q : LinEq V} :
    q ∈ parity C ↔ q ∈ C ∧ q.1.card ≠ 1 := by
  simp [parity]

theorem filtered_res {L H R : LinClause V} {f : Finset V}
    (he : R = L.erase (f,false) ∪ H.erase (f,true)) :
    parity R = (parity L).erase (f,false) ∪ (parity H).erase (f,true) := by
  simp [parity, he, Finset.filter_erase, Finset.filter_union]

theorem filtered_axis_res {L H R : LinClause V} {f : Finset V}
    (he : R = L.erase (f,false) ∪ H.erase (f,true)) (hf : f.card = 1) :
    parity R = parity L ∪ parity H := by
  rw [filtered_res he]
  have hnL : (f,false) ∉ parity L := by simp [parity,hf]
  have hnH : (f,true) ∉ parity H := by simp [parity,hf]
  rw [Finset.erase_eq_of_notMem hnL, Finset.erase_eq_of_notMem hnH]

omit [DecidableEq V] in
theorem parity_clean_of_false {C : LinClause V} {a : V → Bool}
    (ha : ¬ LinClauseSat a C) (f : Finset V) :
    (f,false) ∈ parity C → (f,true) ∉ parity C := by
  intro h0 h1
  have h0 := (parity_mem.mp h0).1
  have h1 := (parity_mem.mp h1).1
  by_cases hd : Odd (f.filter (fun x => a x = true)).card
  · exact ha ⟨_,h1, by simp [LinEqSat,hd]⟩
  · exact ha ⟨_,h0, by simp [LinEqSat,hd]⟩

def clip (P : ℕ → List ℕ) (r i : ℕ) : List ℕ :=
  if i ≤ r then P i else []

theorem edge_clip {P : ℕ → List ℕ} {r i j : ℕ} :
    Edge (clip P r) i j ↔ i ≤ r ∧ j ∈ P i := by
  by_cases hi : i ≤ r <;> simp [Edge,clip,hi]

theorem clip_desc {P : ℕ → List ℕ} {r : ℕ}
    (steps : ∀ i ≤ r, ∀ j ∈ P i, j < i)
    {i j : ℕ} (e : Edge (clip P r) i j) : j < i :=
  steps i (edge_clip.mp e).1 j (edge_clip.mp e).2

theorem clip_le {P : ℕ → List ℕ} {r i : ℕ}
    (steps : ∀ i ≤ r, ∀ j ∈ P i, j < i) (h : Reach (clip P r) r i) : i ≤ r := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact (clip_desc steps e).le.trans ih

theorem mk_rules {C : ℕ → LinClause V} {P : ℕ → List ℕ} {F : Set (LinClause V)}
    {r u v : ℕ}
    (given : ∀ i ≤ r,
      (P i = [] ∧ C i ∈ F) ∨
      (∃ j < i, P i = [j] ∧ (∀ a, LinClauseSat a (C j) → LinClauseSat a (C i))) ∨
      (∃ j < i, ∃ k < i, P i = [j,k] ∧ IsLinResolvent (C j) (C k) (C i)))
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1)
    (empty : C r = ∅) (useful : ∀ i ≤ r, ∃ a, ¬ LinClauseSat a (C i))
    (weak_cover : ∀ i, Reach (clip P r) r i → (P i).length = 1 → i = u ∨ i = v) :
    Rules (fun i => parity (C i)) (clip P r) r u v := by
  have desc : ∀ i ≤ r, ∀ j ∈ P i, j < i := by
    intro i hi j hj
    rcases given i hi with ⟨p0,_⟩ | ⟨k,lt,hp,_⟩ | ⟨k,lt,l,llt,hp,_⟩
    · simp [p0] at hj
    · have eq : j = k := by simpa [hp] using hj
      rwa [eq]
    · rcases (show j = k ∨ j = l by simpa [hp] using hj) with rfl | rfl
      · exact lt
      · exact llt
  refine ⟨clip_desc desc, by simp [parity,empty], ?_, ?_⟩
  · intro i hi f
    obtain ⟨a,ha⟩ := useful i (clip_le desc hi)
    exact parity_clean_of_false ha f
  · intro i hi
    have ir := clip_le desc hi
    have eq : clip P r i = P i := by simp [clip,ir]
    rcases given i ir with ⟨p0,hF⟩ | ⟨j,lt,hp,_⟩ | ⟨j,jlt,k,klt,hp,res⟩
    · right; left
      refine ⟨eq.trans p0, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro q hq
      obtain ⟨hm,hn⟩ := parity_mem.mp hq
      exact hn (pure _ hF q hm)
    · exact Or.inl (weak_cover i hi (by simp [hp]))
    · obtain ⟨f,hL,hR,he⟩ := res
      by_cases h : f.card = 1
      · exact Or.inr (Or.inr (Or.inl ⟨j,k,eq.trans hp, filtered_axis_res he h⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨j,k,f,eq.trans hp,parity_mem.mpr ⟨hL,h⟩,parity_mem.mpr ⟨hR,h⟩,filtered_res he⟩))
end PEqualNP.Outside.L_pcx_712.ParShape
namespace PEqualNP.Outside.L_pcx_712.Orientation

open PEqualNP.ProofComplexity ParShape

variable {V : Type} [DecidableEq V]

def Wide (C : LinClause V) : Prop :=
  ¬ ∃ f : Finset V, ∀ q ∈ C, q.1.card = 1 ∨ q.1 = f

omit [DecidableEq V] in
theorem not_wide_of_empty_parity {C : LinClause V} (empty : parity C = ∅) : ¬ Wide C := by
  intro h
  apply h
  refine ⟨∅, ?_⟩
  intro q hq
  left
  by_contra hn
  have h := parity_mem.mpr ⟨hq,hn⟩
  rw [empty] at h
  simp at h

omit [DecidableEq V] in
theorem not_wide_of_singleton_parity {C : LinClause V} {f : Finset V} {b : Bool}
    (single : parity C = {(f,b)}) : ¬ Wide C := by
  intro h
  apply h
  refine ⟨f, ?_⟩
  intro q hq
  by_cases hn : q.1.card = 1
  · exact Or.inl hn
  · have h := parity_mem.mpr ⟨hq,hn⟩
    rw [single] at h
    exact Or.inr (congrArg Prod.fst (Finset.mem_singleton.mp h))

def ParityRules {V : Type} [DecidableEq V] (C : ℕ → LinClause V) (P : ℕ → List ℕ)
    (r u v : ℕ) : Prop := Rules (fun i => parity (C i)) P r u v

theorem wide_forbids_pivot {C : ℕ → LinClause V} {P : ℕ → List ℕ}
    {r u v i : ℕ} (R : ParityRules C P r u v)
    (location : i = u ∨ i = v) (wide : Wide (C i)) :
    ∀ j, Reach P r j → ¬ Pivot (fun k => parity (C k)) P j := by
  intro j hr hp
  obtain ⟨f, hh⟩ := single_form_sources R ⟨j,hr,hp⟩
  rcases location with rfl | rfl <;> rcases hh with ⟨a,b⟩ | ⟨a,b⟩
  · exact not_wide_of_singleton_parity a wide
  · exact not_wide_of_singleton_parity a wide
  · exact not_wide_of_singleton_parity b wide
  · exact not_wide_of_singleton_parity b wide

theorem wide_source_is_older {C : ℕ → LinClause V} {P : ℕ → List ℕ}
    {r u v i : ℕ} (R : ParityRules C P r u v) (order : u ≤ v)
    (seen : Reach P r i) (location : i = u ∨ i = v) (wide : Wide (C i)) : i = u := by
  rcases location with h | e
  · exact h
  · subst i
    have np := wide_forbids_pivot R (Or.inr rfl) wide
    exact (not_wide_of_empty_parity (pure_after_sources R np seen order (Nat.le_refl _)) wide).elim

omit [DecidableEq V] in
theorem path_false {C : ℕ → LinClause V} {E : ℕ → ℕ → Prop} {a : V → Bool}
    {r i : ℕ} (rootFalse : ¬ LinClauseSat a (C r))
    (edgeFalse : ∀ {j k}, E j k → ¬ LinClauseSat a (C k))
    (path : Relation.ReflTransGen E r i) : ¬ LinClauseSat a (C i) := by
  cases path with
  | refl => exact rootFalse
  | tail _ e => exact edgeFalse e

theorem recover_large_weak {C : ℕ → LinClause V} {P : ℕ → List ℕ} {E : ℕ → ℕ → Prop}
    {r u v j : ℕ} (R : ParityRules C P r u v) (order : u ≤ v)
    (wide : Wide (C u))
    (old_weak : ∀ a : V → Bool, LinClauseSat a (C j) → LinClauseSat a (C u))
    (new_weak : ∀ k, Edge P v k → ∀ a : V → Bool, LinClauseSat a (C k) → LinClauseSat a (C v))
    (sub : ∀ {i k}, E i k → Edge P i k) {a : V → Bool}
    (rootFalse : ¬ LinClauseSat a (C r))
    (edgeFalse : ∀ {i k}, E i k → ¬ LinClauseSat a (C k))
    (walk : Relation.ReflTransGen E r u)
    {x : V} (hneg : neg x ∈ C j) (hgone : neg x ∉ C u) :
    Relation.ReflTransGen E r v ∧ Relation.ReflTransGen E v u ∧ neg x ∈ C v := by
  have fu := path_false rootFalse edgeFalse walk
  have tj : ¬ LinClauseSat a (C j) := fun h => fu (old_weak a h)
  have hx : a x = true := by
    cases h : a x
    · exact False.elim (tj ⟨_,hneg,(axis_sat _ _ _).2 h⟩)
    · rfl
  obtain ⟨q,hq,hn,qx⟩ := weak_lost_axis_supported old_weak fu hneg hgone
  have no := wide_forbids_pivot R (Or.inl rfl) wide
  obtain ⟨k,pathv,ek,suf,hsrc⟩ := passive_cross R no sub walk (parity_mem.mpr ⟨hq,hn⟩)
  have pure : ∀ p ∈ C v, p.1.card = 1 := by
    intro p hp
    have h := pure_after_sources R no (mark_to_reach sub pathv) order (Nat.le_refl _)
    by_contra hn'
    have e := parity_mem.mpr ⟨hp,hn'⟩
    rw [h] at e
    simp at e
  exact ⟨pathv, .head ek suf, weak_pure_recovers_axis pure (new_weak k (sub ek))
    (path_false rootFalse edgeFalse pathv) (parity_mem.mp hsrc).1 qx hx⟩

end PEqualNP.Outside.L_pcx_712.Orientation
namespace PEqualNP.Outside.L_pcx_712.Orientation

theorem two_cover_sources {S T : Finset ℕ} {root : ℕ}
    (rootLive : root ∈ T) (inLive : S ⊆ T) (small : S.card ≤ 2) :
    ∃ u v, u ∈ T ∧ v ∈ T ∧ u ≤ v ∧ (S.Nonempty → u ∈ S ∧ v ∈ S) ∧ ∀ i ∈ S, i = u ∨ i = v := by
  by_cases h0 : S = ∅
  · exact ⟨root, root, rootLive, rootLive, Nat.le_refl _, by simp [h0], by simp [h0]⟩
  by_cases h1 : S.card = 1
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp h1
    have live : u ∈ T := inLive (by simp)
    exact ⟨u,u,live,live,Nat.le_refl _,by simp,by simp⟩
  have htwo : 1 < S.card := by
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp htwo
  have both : ({a,b} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ha
    · exact hb
  have equal : ({a,b} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le both (by simpa [ne] using small)
  rcases le_total a b with ord | ord
  · refine ⟨a,b,inLive ha,inLive hb,ord,(fun _ => ⟨ha,hb⟩),?_⟩
    intro x hx
    simpa [← equal] using hx
  · refine ⟨b,a,inLive hb,inLive ha,ord,(fun _ => ⟨hb,ha⟩),?_⟩
    intro x hx
    have e : x = a ∨ x = b := by simpa [← equal] using hx
    exact e.symm

end PEqualNP.Outside.L_pcx_712.Orientation
namespace PEqualNP.Outside.L_pcx_712.Charge

open PEqualNP.Outside.L_pcx_712.Bridge PEqualNP.Outside.L_pcx_712.Graph PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_712.Orientation (neg loss_resolvent collision_heads_card)

variable {V : Type} [DecidableEq V]
variable {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}

def NegOnly (D : LinClause V) : Prop := ∀ q ∈ D, q.2 = false

def FirstUse (i j : Nat) : Prop :=
  Edge P i j ∧ P j = [] ∧ NegOnly (C j)

theorem unique_firstUse {i j k : Nat} (rule : Rule F C P i)
    (h : FirstUse (P := P) (C := C) i j) (g : FirstUse (P := P) (C := C) i k) : j = k := by
  rcases h with ⟨hj, _, hn⟩
  rcases g with ⟨hk, _, gn⟩
  rcases rule with ⟨p0, _⟩ | ⟨l, _, pl, _⟩ | ⟨l, _, m, _, pm, f, _, mf, _⟩
  · simp [Edge, p0] at hj
  · simp only [Edge, pl, List.mem_singleton] at hj hk
    exact hj.trans hk.symm
  · simp only [Edge, pm, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    rcases hj with rfl | rfl
    · rcases hk with rfl | rfl
      · rfl
      · have no := gn (f, true) mf
        contradiction
    · have no := hn (f, true) mf
      contradiction

def Loss (i j : Nat) (v : V) : Prop :=
  Edge P i j ∧ P j ≠ [] ∧ neg v ∉ C i ∧ neg v ∈ C j

theorem loss_rule {i j : Nat} {v : V} (rule : Rule F C P i)
    (h : Loss (P := P) (C := C) i j v) :
    (P i = [j] ∧ ∀ a, LinClauseSat a (C j) → LinClauseSat a (C i)) ∨
    (∃ k, P i = [j, k] ∧ (({v}, true) : LinEq V) ∈ C k ∧
      C i = (C j).erase (neg v) ∪ (C k).erase ({v}, true)) := by
  obtain ⟨he, _, hi, hj⟩ := h
  rcases rule with ⟨p0, _⟩ | ⟨l, _, pl, hw⟩ | ⟨l, _, k, _, pr, f, _, hfk, rr⟩
  · simp [Edge, p0] at he
  · have eq : j = l := by simpa [Edge, pl] using he
    subst l
    exact Or.inl ⟨pl, hw⟩
  · have mem : neg v ∈ C l ∨ neg v ∈ C k := by
      simp only [Edge, pr, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> tauto
    obtain ⟨_, nk, mv⟩ := loss_resolvent rr hi mem
    have eq : j = l := by
      simp only [Edge, pr, List.mem_cons, List.not_mem_nil, or_false] at he
      exact he.resolve_right (fun e => nk (e ▸ hj))
    subst l
    subst f
    exact Or.inr ⟨k, pr, hfk, rr⟩

theorem loss_not_firstUse {i j k : Nat} {v : V} (rule : Rule F C P i)
    (h : Loss (P := P) (C := C) i j v) :
    ¬ FirstUse (P := P) (C := C) i k := by
  rintro ⟨ek, k0, kn⟩
  have j0 := h.2.1
  rcases loss_rule rule h with ⟨pl, _⟩ | ⟨m, pl, hm, _⟩
  · have eq : k = j := by simpa [Edge, pl] using ek
    exact j0 (eq ▸ k0)
  · simp only [Edge, pl, List.mem_cons, List.not_mem_nil, or_false] at ek
    rcases ek with rfl | rfl
    · exact j0 k0
    · have no := kn _ hm
      contradiction

theorem binary_loss_unique {i j k : Nat} {v w : V} (rule : Rule F C P i)
    (two : (P i).length = 2) (h : Loss (P := P) (C := C) i j v)
    (g : Loss (P := P) (C := C) i k w) : v = w := by
  rcases loss_rule rule h with ⟨e, _⟩ | ⟨a, e, _, rv⟩
  · simp [e] at two
  rcases loss_rule rule g with ⟨f, _⟩ | ⟨b, f, _, _⟩
  · simp [f] at two
  have same : j = k := (List.cons.inj (e.symm.trans f)).1
  subst k
  have has := g.2.2.2
  by_contra ne
  apply g.2.2.1
  rw [rv]
  refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, has⟩)
  intro he
  apply ne
  simpa [neg] using (congrArg Prod.fst he).symm

theorem first_loss {E : Nat → Nat → Prop} {i j : Nat} {v : V}
    (w : Walk E i j) (h0 : neg v ∉ C i) (h1 : neg v ∈ C j) :
    ∃ p q, Walk (fun u v' => E u v' ∧ neg v ∉ C v') i p ∧
       E p q ∧ Walk E q j ∧ neg v ∉ C p ∧ neg v ∈ C q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact (h0 h1).elim
  | @head i x e w ih =>
    by_cases hx : neg v ∈ C x
    · exact ⟨i, x, .refl, e, w, h0, hx⟩
    · obtain ⟨p, q, pr, ep, suf, np, yq⟩ := ih hx
      exact ⟨p, q, .head ⟨e, hx⟩ pr, ep, suf, np, yq⟩

abbrev Grid := Fin 4 × Fin 3
abbrev Collision := {t : Fin 4 × Fin 4 × Fin 3 // t.1 < t.2.1}

def first (k : Collision) : Grid := (k.val.1, k.val.2.2)
def second (k : Collision) : Grid := (k.val.2.1, k.val.2.2)
def collision (k : Collision) : LinClause Grid := {neg (first k), neg (second k)}

theorem nCollision : Fintype.card Collision = 18 := by decide +kernel

theorem collision_injective : Function.Injective collision := by decide +kernel

theorem collision_negative (k : Collision) : NegOnly (collision k) := by
  intro a ha
  simp only [collision, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> rfl

theorem heads_large (endpoint : Collision → Grid)
    (each : ∀ k, endpoint k = first k ∨ endpoint k = second k) :
    9 ≤ (Finset.univ.image endpoint).card := by
  apply collision_heads_card
  intro i j h ne
  rcases lt_or_gt_of_ne ne with ij | ji
  · let k : Collision := ⟨(i,j,h), ij⟩
    have hm : endpoint k ∈ (Finset.univ.image endpoint : Finset Grid) := Finset.mem_image.2 ⟨_, by simp, rfl⟩
    rcases each k with eq | eq
    · simpa [k, eq, first] using Or.inl (b := (j,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm
    · simpa [k, eq, second] using Or.inr (a := (i,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm
  · let k : Collision := ⟨(j,i,h), ji⟩
    have hm : endpoint k ∈ (Finset.univ.image endpoint : Finset Grid) := Finset.mem_image.2 ⟨_, by simp, rfl⟩
    rcases each k with eq | eq
    · simpa [k, eq, first] using Or.inr (a := (i,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm
    · simpa [k, eq, second] using Or.inl (b := (j,h) ∈ (Finset.univ.image endpoint : Finset Grid)) hm

theorem collision_charges {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (axes : 22 ≤ (WithArity P r 0).card)
    (good : Nat → Nat → Grid → Prop)
    (is_loss : ∀ i j v, good i j v → Loss (C := C) (P := P) i j v)
    (one_loss : ∀ i j k v w, i ∈ Live P r → good i j v → good i k w → v = w)
    (witnesses : ∀ k : Collision, ∃ i j, i ∈ Live P r ∧ Edge P i j ∧ P j = [] ∧ C j = collision k ∧
        ∃ v l t, (v = first k ∨ v = second k) ∧ l ∈ Live P r ∧ good l t v) :
    49 ≤ (Live P r).card := by
  classical
  choose i j hi eij j0 cj kk using witnesses
  choose endpoint loss target endp loss_live loss_good using kk
  have firstuse (k : Collision) : FirstUse (C := C) (P := P) (i k) (j k) :=
    ⟨eij k, j0 k, cj k ▸ collision_negative k⟩
  have rule_live : ∀ u ∈ Live P r, Rule F C P u := by
    intro u hu
    exact rules _ (walk_le (bounded_edge rules) ((live_iff rules).1 hu))
  have ii : Function.Injective i := by
    intro k l eq
    have same := unique_firstUse (rule_live (i k) (hi k)) (firstuse k) (eq ▸ firstuse l)
    have e := (cj k).symm.trans ((congrArg C same).trans (cj l))
    exact collision_injective e
  let I := Finset.univ.image i
  have ic : I.card = 18 := by simp [I, Finset.card_image_of_injective _ ii, nCollision]
  let S := Finset.univ.image endpoint
  have sc : 9 ≤ S.card := heads_large endpoint endp
  have all : ∀ v ∈ S, ∃ l t, l ∈ Live P r ∧ good l t v := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨loss k, target k, loss_live k, loss_good k⟩
  choose ll tt hl ht using all
  let L := S.attach.image (fun v => ll v.val v.property)
  have lc : L.card = S.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b ee
    apply Subtype.ext
    change ll a.val a.property = ll b.val b.property at ee
    have hb := ht b.val b.property
    rw [← ee] at hb
    exact one_loss _ _ _ _ _ (hl a.val a.property) (ht a.val a.property) hb
  let A := WithArity P r 0
  have Asub : A ⊆ Live P r := Finset.filter_subset _ _
  have Isub : I ⊆ Live P r := by
    intro u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hu
    exact hi k
  have Lsub : L ⊆ Live P r := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hu
    exact hl v.val v.property
  have AI : Disjoint A I := by
    apply Finset.disjoint_left.2
    intro u au iu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 iu
    have p0 := (Finset.mem_filter.1 au).2
    simp at p0
    have ee := eij k
    simp [Edge, p0] at ee
  have AL : Disjoint A L := by
    apply Finset.disjoint_left.2
    intro u au lu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 lu
    have p0 := (Finset.mem_filter.1 au).2
    simp at p0
    have ee := (is_loss _ _ _ (ht v.val v.property)).1
    simp [Edge, p0] at ee
  have IL : Disjoint I L := by
    apply Finset.disjoint_left.2
    intro u iu lu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 lu
    obtain ⟨k, _, e⟩ := Finset.mem_image.1 iu
    exact loss_not_firstUse (rule_live _ (hl v.val v.property))
      (is_loss _ _ _ (ht v.val v.property)) (e ▸ firstuse k)
  have hist : A ∪ I ∪ L ⊆ Live P r :=
    Finset.union_subset (Finset.union_subset Asub Isub) Lsub
  have bound := Finset.card_le_card hist
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨AL, IL⟩),
    Finset.card_union_of_disjoint AI, ic, lc] at bound
  change 22 ≤ A.card at axes
  omega

open PEqualNP.Outside.L_pcx_712.Orientation (weak_lost_neg_injective)

def SmallForms (D : LinClause V) : Prop :=
  ∃ q : Finset V, ∀ e ∈ D, e.1.card = 1 ∨ e.1 = q

def GoodLoss (i j : Nat) (v : V) : Prop :=
  Loss (C := C) (P := P) i j v ∧ (∃ a, FalseAt C a i) ∧
    ((P i).length = 2 ∨ SmallForms (C i))

theorem good_unique {i j k : Nat} {v w : V} (rule : Rule F C P i)
    (h : GoodLoss (C := C) (P := P) i j v)
    (g : GoodLoss (C := C) (P := P) i k w) : v = w := by
  obtain ⟨hl, ⟨a, ff⟩, two | ⟨q, shape⟩⟩ := h
  · exact binary_loss_unique rule two hl g.1
  · rcases loss_rule rule hl with ⟨vj, weak⟩ | ⟨l, vv, _, _⟩
    · have eq : k = j := by simpa [Edge, vj] using g.1.1
      subst k
      exact weak_lost_neg_injective shape weak ff hl.2.2.2 g.1.2.2.2 hl.2.2.1 g.1.2.2.1
    · exact binary_loss_unique rule (by simp [vv]) hl g.1

theorem collision_residue {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {i j : Nat} {k : Collision} (rule : Rule F C P i)
    (he : Edge P i j) (cj : C j = collision k) (two : (P i).length = 2) :
    neg (first k) ∈ C i ∨ neg (second k) ∈ C i := by
  rcases rule with ⟨p0, _⟩ | ⟨l, _, p1, _⟩ | ⟨l, _, m, _, pm, f, fl, fm, rr⟩
  · simp [p0] at two
  · simp [p1] at two
  · simp only [Edge, pm, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have first_ne_second : first k ≠ second k := fun eq => (ne_of_lt k.property) (congrArg Prod.fst eq)
      rw [cj] at fl rr
      have opts : (f, false) = neg (first k) ∨ (f, false) = neg (second k) := by
        simpa only [collision, Finset.mem_insert, Finset.mem_singleton] using fl
      rcases opts with ho | ho
      · right
        rw [rr]
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun eq => first_ne_second
          ((Finset.singleton_inj.1 (congrArg Prod.fst (eq.trans ho))).symm), by simp [collision]⟩)
      · left
        rw [rr]
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun eq => first_ne_second
          (Finset.singleton_inj.1 (congrArg Prod.fst (eq.trans ho))), by simp [collision]⟩)
    · have zz := collision_negative k (f, true) (cj ▸ fm)
      contradiction

def Mark (C : ClauseMap V) (P : Parents) (r : Nat) (a : V → Bool) (i j : Nat) : Prop :=
  LocalEdge P r i j ∧ FalseAt C a j

omit [DecidableEq V] in
theorem rootRawAbsent {v : V} (h : ∀ a, FalseAt C a r) : neg v ∉ C r := by
  intro hm
  apply h (fun _ => false)
  exact ⟨_, hm, by simp [neg, LinEqSat]⟩

omit [DecidableEq V] in
theorem false_on_mark {a : V → Bool} {i j : Nat}
    (w : Walk (Mark C P r a) i j) (h : FalseAt C a i) : FalseAt C a j := by
  rcases w.cases_tail with rfl | ⟨k, _, hk⟩
  · exact h
  · exact hk.2

omit [DecidableEq V] in
theorem has_child_from_path {a : V → Bool} {i j k : Nat}
    (w : Walk (Mark C P r a) i j) (out : Edge P j k) : P i ≠ [] := by
  rcases w.cases_head with rfl | ⟨l, hl, _⟩
  · intro he
    simp [Edge, he] at out
  · intro he
    have ho := hl.1.2
    simp [Edge, he] at ho

def Recover (C : ClauseMap V) (P : Parents) (r : Nat) : Prop :=
  ∀ (a : V → Bool) i j v, P i = [j] → ¬ SmallForms (C i) →
    neg v ∈ C j → neg v ∉ C i →
    ∀ Q : Nat → Nat → Prop, (∀ {u z}, Q u z → Mark C P r a u z) →
      Walk Q r i → ∃ t, Walk Q r t ∧ Walk Q t i ∧ neg v ∈ C t

theorem charge_path {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (fr : ∀ a, FalseAt C a r) (rootInternal : P r ≠ []) (recover : Recover C P r)
    (k : Collision) (crit : ∃ a, ∀ D ∈ F, ¬ LinClauseSat a D → D = collision k) :
    ∃ i j, i ∈ Live P r ∧ Edge P i j ∧ P j = [] ∧ C j = collision k ∧
      ∃ v l t, (v = first k ∨ v = second k) ∧ l ∈ Live P r ∧
        GoodLoss (C := C) (P := P) l t v := by
  classical
  obtain ⟨a, ua⟩ := crit
  obtain ⟨j, j0, jf, af, wj⟩ := localized_route rules a le_rfl (fr a)
  have cj : C j = collision k := ua _ jf af
  obtain ⟨i, wi0, ei0⟩ := wj.cases_tail.resolve_left (fun e => rootInternal (e ▸ j0))
  have wi : Walk (Mark C P r a) r i :=
    walk_sub (fun e => ⟨e.1, e.2.2⟩) wi0
  have ir : i ≤ r := ei0.1.1
  have eij : Edge P i j := ei0.1.2
  have fi := false_on_mark wi (fr a)
  have il := (live_iff rules).2 (walk_sub (fun e => e.1) wi)
  refine ⟨i, j, il, eij, j0, cj, ?_⟩
  have pay : ∃ v t, (v = first k ∨ v = second k) ∧ neg v ∈ C t ∧
      Walk (Mark C P r a) r t ∧ Walk (Mark C P r a) t i := by
    by_cases has : neg (first k) ∈ C i ∨ neg (second k) ∈ C i
    · rcases has with h | h
      · exact ⟨first k, i, Or.inl rfl, h, wi, .refl⟩
      · exact ⟨second k, i, Or.inr rfl, h, wi, .refl⟩
    push Not at has
    have possible : ∀ u, P i = [u] → u = j := by
      intro u pu
      exact (by simpa [Edge, pu] using eij : j = u).symm
    have ic := rules i ir
    rcases ic with ⟨p0, _⟩ | ⟨u, _, pu, wu⟩ | ⟨u, _, z, _, e, _⟩
    · simp [Edge, p0] at eij
    · have ji := possible u pu
      subst u
      have fv : neg (first k) ∈ C j := by simp [cj, collision]
      have sv : neg (second k) ∈ C j := by simp [cj, collision]
      have nonsmall : ¬ SmallForms (C i) := by
        rintro ⟨q, sq⟩
        have hh := weak_lost_neg_injective sq wu fi fv sv has.1 has.2
        exact (ne_of_lt k.property) (congrArg Prod.fst hh)
      obtain ⟨t, wt, ws, ht⟩ := recover a i j (first k) pu nonsmall fv has.1 _ (fun e => e) wi
      exact ⟨first k, t, Or.inl rfl, ht, wt, ws⟩
    · exact False.elim ((collision_residue (rules i ir) eij cj (by simp [e])).elim has.1 has.2)
  obtain ⟨v, t, hv, tv, wt, ti⟩ := pay
  have nr := rootRawAbsent (v := v) fr
  obtain ⟨l, u, pre, edge, suffix, nv, pv⟩ := first_loss (C := C) wt nr tv
  have marked : Walk (Mark C P r a) r l := walk_sub (fun e => e.1) pre
  have fl := false_on_mark marked (fr a)
  have ll := (live_iff rules).2 (walk_sub (fun e => e.1) marked)
  have hinternal := has_child_from_path (suffix.trans ti) eij
  have loss : Loss (C := C) (P := P) l u v := ⟨edge.1.2, hinternal, nv, pv⟩
  have shape : (P l).length = 2 ∨ SmallForms (C l) := by
    rcases loss_rule (rules l edge.1.1) loss with ⟨pu, _⟩ | ⟨x, pe, _, _⟩
    · right
      by_contra h
      obtain ⟨z, wz, _, nz⟩ := recover a l u v pu h pv nv _ (fun e => e.1) pre
      rcases wz.cases_tail with e | ⟨z0, _, e⟩
      · exact nr (e ▸ nz)
      · exact e.2 nz
    · left
      simp [pe]
  exact ⟨v, l, u, hv, ll, loss, ⟨a, fl⟩, shape⟩

theorem low_bound_of_recover {F : Set (LinClause Grid)} {C : ClauseMap Grid}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (fr : ∀ a, FalseAt C a r) (rootInternal : P r ≠ [])
    (axes : 22 ≤ (WithArity P r 0).card) (recover : Recover C P r)
    (crits : ∀ k : Collision, ∃ a, ∀ D ∈ F, ¬ LinClauseSat a D → D = collision k) :
    49 ≤ (Live P r).card := by
  apply collision_charges rules axes (GoodLoss (C := C) (P := P)) (fun _ _ _ h => h.1)
  · intro i j k v w il h g
    have ir := walk_le (bounded_edge rules) ((live_iff rules).1 il)
    exact good_unique (rules i ir) h g
  · exact fun k => charge_path rules fr rootInternal recover k (crits k)

end PEqualNP.Outside.L_pcx_712.Charge
namespace PEqualNP.Outside.L_pcx_712.Strip

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Graph

variable {V : Type} [DecidableEq V]

def strip (D : LinClause V) : LinClause V := D.filter (fun q => q.1 ≠ ∅)

omit [DecidableEq V] in
theorem no_false_empty {D : LinClause V} (live : ∃ a, ¬ LinClauseSat a D) :
    (∅, false) ∉ D := by
  intro hm
  obtain ⟨a,ha⟩ := live
  exact ha ⟨_,hm,by simp [LinEqSat]⟩

theorem strip_sat {D : LinClause V} (live : ∃ a, ¬ LinClauseSat a D) (a : V → Bool) :
    LinClauseSat a (strip D) ↔ LinClauseSat a D := by
  constructor
  · rintro ⟨q, hq, hs⟩
    exact ⟨q, (Finset.mem_filter.1 hq).1, hs⟩
  · rintro ⟨⟨f,b⟩, hq, hs⟩
    have hn : f ≠ ∅ := by
      rintro rfl
      cases b
      · exact no_false_empty live hq
      · simp [LinEqSat] at hs
    exact ⟨_, Finset.mem_filter.2 ⟨hq,hn⟩,hs⟩

theorem nonempty_equation_sat (q : LinEq V) (hn : q.1 ≠ ∅) :
    ∃ a : V → Bool, LinEqSat a q := by
  rcases q with ⟨f,b⟩
  cases b
  · exact ⟨fun _ => false, by simp [LinEqSat]⟩
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.2 hn
    let a := fun j : V => decide (j = v)
    have fe : f.filter (fun j => a j = true) = {v} := by
      ext j
      simp only [a, Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hv, h⟩⟩
    exact ⟨a, by simp [LinEqSat, fe]⟩

theorem strip_false {D : LinClause V} (h : ∀ a, ¬ LinClauseSat a D) : strip D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro q hq
  obtain ⟨hm,hn⟩ := Finset.mem_filter.1 hq
  obtain ⟨a,ha⟩ := nonempty_equation_sat q hn
  exact h a ⟨q,hm,ha⟩

theorem strip_ax {D : LinClause V} (axes : ∀ q ∈ D, q.1.card = 1) : strip D = D := by
  refine Finset.filter_true_of_mem ?_
  intro q hq he
  have eq := axes q hq
  simp [he] at eq

theorem strip_rules {F : Set (LinClause V)} {C : ClauseMap V}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (useful : ∀ i ≤ r, ∃ a, FalseAt C a i)
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1) :
    ∀ i ≤ r, Rule F (fun i => strip (C i)) P i := by
  intro i hi
  rcases rules i hi with ⟨p0, f⟩ | ⟨j,ji,p1,hw⟩ | ⟨j,ji,k,ki,p2,g,hj,hk,hr⟩
  · exact Or.inl ⟨p0, by simpa only [strip_ax (pure _ f)] using f⟩
  · refine Or.inr (Or.inl ⟨j,ji,p1,fun a ha => ?_⟩)
    have hs := strip_sat (useful j (ji.le.trans hi)) a
    exact (strip_sat (useful i hi) a).2 (hw a (hs.1 ha))
  · have nz : g ≠ ∅ := by
      rintro rfl
      exact no_false_empty (useful j (ji.le.trans hi)) hj
    refine Or.inr (Or.inr ⟨j,ji,k,ki,p2,g,Finset.mem_filter.2 ⟨hj,nz⟩,
      Finset.mem_filter.2 ⟨hk,nz⟩,?_⟩)
    simp [strip, hr, Finset.filter_erase, Finset.filter_union]

theorem php_pure {D : LinClause (Fin 4 × Fin 3)}
    (h : D ∈ (linOfClause '' PHP 4 3)) : ∀ q ∈ D, q.1.card = 1 := by
  obtain ⟨C, _, rfl⟩ := h
  intro q hq
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.1 hq
  simp

end PEqualNP.Outside.L_pcx_712.Strip
namespace PEqualNP.Outside.L_pcx_712.Recovery

open PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Bridge PEqualNP.Outside.L_pcx_712.Charge PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_712.Orientation

variable {V : Type} [DecidableEq V]

theorem weaken_edge {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents}
    {i j : Nat} (rule : Rule F C P i)
    (hw : (P i).length = 1) (he : Edge P i j) :
    ∀ a, LinClauseSat a (C j) → LinClauseSat a (C i) := by
  rcases rule with ⟨p0, _⟩ | ⟨k, _, p1, wk⟩ | ⟨k, _, l, _, p2, _⟩
  · simp [p0] at hw
  · have eq : j = k := by simpa [Edge, p1] using he
    exact eq.symm ▸ wk
  · simp [p2] at hw

theorem recover_of_few {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents}
    {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1)
    (root : C r = ∅) (live : ∀ i ≤ r, ∃ a, FalseAt C a i)
    (few : (WithArity P r 1).card ≤ 2) : Recover C P r := by
  have rt : r ∈ Live P r := (live_iff rules).2 .refl
  obtain ⟨u,v,_,hv,order,real,cover⟩ :=
    two_cover_sources rt (Finset.filter_subset _ _) few
  have weak_cover : ∀ i, PEqualNP.Outside.L_pcx_712.ParShape.Reach (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) r i →
      (P i).length = 1 → i = u ∨ i = v := by
    intro i w h
    have wr := walk_sub (fun e => PEqualNP.Outside.L_pcx_712.ParShape.edge_clip.mp e) w
    exact cover i (Finset.mem_filter.2 ⟨(live_iff rules).2 wr,h⟩)
  have R : ParityRules C (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) r u v :=
    PEqualNP.Outside.L_pcx_712.ParShape.mk_rules rules pure root live weak_cover
  intro a i j x pj wide hn hg Q sub path
  have sub_clip : ∀ {h k}, Q h k → PEqualNP.Outside.L_pcx_712.ParShape.Edge (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) h k :=
    fun e => PEqualNP.Outside.L_pcx_712.ParShape.edge_clip.mpr (sub e).1
  have rpath : PEqualNP.Outside.L_pcx_712.ParShape.Reach (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) r i := walk_sub sub_clip path
  have lm : i ∈ Live P r := (live_iff rules).2 (walk_sub (fun h => (sub h).1) path)
  have one : (P i).length = 1 := by simp [pj]
  have im : i ∈ WithArity P r 1 := Finset.mem_filter.2 ⟨lm,one⟩
  have loc := cover i im
  have iu := wide_source_is_older R order rpath loc wide
  have vweak := (Finset.mem_filter.1 (real ⟨i,im⟩).2).2
  have wi : i ≤ r := walk_le (bounded_edge rules) ((live_iff rules).1 lm)
  have wv : v ≤ r := walk_le (bounded_edge rules) ((live_iff rules).1 hv)
  have old := weaken_edge (rules i wi) one (j := j) (by simp [Edge,pj])
  have newer : ∀ k, PEqualNP.Outside.L_pcx_712.ParShape.Edge (PEqualNP.Outside.L_pcx_712.ParShape.clip P r) v k →
      ∀ a, LinClauseSat a (C k) → LinClauseSat a (C v) := by
    intro k ek
    exact weaken_edge (rules v wv) vweak (PEqualNP.Outside.L_pcx_712.ParShape.edge_clip.mp ek).2
  subst i
  have rf : FalseAt C a r := by simp [FalseAt,root,LinClauseSat]
  obtain ⟨pr,post,ax⟩ := recover_large_weak R order wide old newer sub_clip
    rf (fun e => (sub e).2) path hn hg
  exact ⟨v,pr,post,ax⟩

end PEqualNP.Outside.L_pcx_712.Recovery
namespace PEqualNP.Outside.L_pcx_712.Rows
open PEqualNP.ProofComplexity
abbrev Row := Fin 4
abbrev Hole := Fin 3
abbrev V := Row × Hole
abbrev C := Clause V

def rowAx (i : Row) : C := (Finset.univ : Finset Hole).image (fun j => ((i, j), true))

def colAx (i k : Row) (j : Hole) : C := {((i, j), false), ((k, j), false)}

def Coll (N : C) : Prop := ∃ (i k : Row) (j : Hole), i ≠ k ∧ N = colAx i k j

theorem collisionPHP {B : C} (hB : Coll B) : B ∈ PHP 4 3 := by
  obtain ⟨i, k, j, hik, rfl⟩ := hB
  exact Or.inr ⟨i, k, j, hik, rfl⟩
theorem phpCases {B : C} : B ∈ PHP 4 3 ↔ (∃ r : Row, B = rowAx r) ∨ Coll B := by
  change ((∃ r : Row, B = rowAx r) ∨ (∃ i k : Row, ∃ j : Hole, i ≠ k ∧ B = colAx i k j)) ↔ _
  rfl

def rowMatch (i : Row) (v : V) : Bool :=
  (v.1 != i) && ((if v.1.val < i.val then v.1.val else v.1.val - 1) == v.2.val)

theorem rowMatch_spec :
    ∀ i : Row,
      (∀ j : Hole, rowMatch i (i, j) = false) ∧
      (∀ r : Row, r ≠ i → ∃ j : Hole, rowMatch i (r, j) = true) ∧
      (∀ r s : Row, ∀ j : Hole, rowMatch i (r, j) = true → rowMatch i (s, j) = true → r = s) := by
  decide +kernel

def colMatch (i k : Row) (j : Hole) (v : V) : Bool :=
  if v.1 == i || v.1 == k then v.2 == j
  else if v.2 == j then false
  else
    let rk := v.1.val - (if i.val < v.1.val then 1 else 0) - (if k.val < v.1.val then 1 else 0)
    let hq := v.2.val - (if j.val < v.2.val then 1 else 0)
    rk == hq

theorem colMatch_spec :
    ∀ i k : Row, ∀ j : Hole, i ≠ k →
      colMatch i k j (i, j) = true ∧
      colMatch i k j (k, j) = true ∧
      (∀ r : Row, ∃ q : Hole, colMatch i k j (r, q) = true) ∧
      (∀ r s : Row, ∀ q : Hole, r ≠ s →
        colMatch i k j (r, q) = true → colMatch i k j (s, q) = true →
        q = j ∧ ((r = i ∧ s = k) ∨ (r = k ∧ s = i))) := by
  decide +kernel

theorem satRowOf {a : V → Bool} {r : Row} {j : Hole} (h : a (r, j) = true) :
    ClauseSat a (rowAx r) :=
  ⟨((r, j), true), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, h⟩

theorem satColOf {a : V → Bool} {r s : Row} {j : Hole}
    (h : ¬ (a (r, j) = true ∧ a (s, j) = true)) : ClauseSat a (colAx r s j) := by
  by_cases hr : a (r, j) = true
  · by_cases hs : a (s, j) = true
    · exact (h ⟨hr, hs⟩).elim
    · exact ⟨((s, j), false), by simp [colAx], Bool.eq_false_iff.mpr hs⟩
  · exact ⟨((r, j), false), by simp [colAx], Bool.eq_false_iff.mpr hr⟩

theorem critical {B : C} (hB : B ∈ PHP 4 3) :
    ∃ a : V → Bool, ¬ ClauseSat a B ∧ ∀ D ∈ PHP 4 3, D ≠ B → ClauseSat a D := by
  rcases phpCases.mp hB with ⟨i, rfl⟩ | ⟨i, k, j, hik, rfl⟩
  · obtain ⟨h0, hrow, hinj⟩ := rowMatch_spec i
    refine ⟨rowMatch i, ?_, ?_⟩
    · rintro ⟨l, hl, hal⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      have := h0 j
      simp [this] at hal
    · intro D hD hne
      rcases phpCases.mp hD with ⟨r, rfl⟩ | ⟨r, s, q, hrs, rfl⟩
      · have hri : r ≠ i := fun e => hne (congrArg rowAx e)
        obtain ⟨j, hj⟩ := hrow r hri
        exact satRowOf hj
      · exact satColOf (fun ⟨hr, hs⟩ => hrs (hinj r s q hr hs))
  · obtain ⟨hi, hk, hrow, hinj⟩ := colMatch_spec i k j hik
    refine ⟨colMatch i k j, ?_, ?_⟩
    · rintro ⟨l, hl, hal⟩
      simp only [colAx, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [hi] at hal
      · simp [hk] at hal
    · intro D hD hne
      rcases phpCases.mp hD with ⟨r, rfl⟩ | ⟨r, s, q, hrs, rfl⟩
      · obtain ⟨q, hq⟩ := hrow r
        exact satRowOf hq
      · apply satColOf
        intro ⟨hr, hs⟩
        obtain ⟨hqj, ⟨hri, hsk⟩ | ⟨hrk, hsi⟩⟩ := hinj r s q hrs hr hs
        · rw [hri, hsk, hqj] at hne; exact hne rfl
        · rw [hrk, hsi, hqj] at hne; exact hne (Finset.pair_comm ((k, j), false) ((i, j), false))

def collisionBank : Finset C :=
  ((Finset.univ : Finset (Row × Row × Hole)).filter (fun p => p.1 < p.2.1)).image
    (fun p => colAx p.1 p.2.1 p.2.2)

theorem mem_collisionBank (B : C) : B ∈ collisionBank ↔ Coll B := by
  unfold collisionBank
  constructor
  · intro hB
    obtain ⟨⟨i, k, j⟩, hp, he⟩ := Finset.mem_image.mp hB
    exact ⟨i, k, j, ne_of_lt (Finset.mem_filter.mp hp).2, he.symm⟩
  · rintro ⟨i, k, j, hik, rfl⟩
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact Finset.mem_image.mpr ⟨(i, k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨(k, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      exact Finset.pair_comm ((k, j), false) ((i, j), false)

theorem collisionBank_card : collisionBank.card = 18 := by decide +kernel

def axiomBank : Finset C :=
  (Finset.univ.image (fun r : Row => rowAx r)) ∪ collisionBank

theorem mem_axiomBank (B : C) : B ∈ axiomBank ↔ B ∈ PHP 4 3 := by
  rw [phpCases]
  simp only [axiomBank, Finset.mem_union, mem_collisionBank, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h

theorem axiomBank_card : axiomBank.card = 22 := by decide +kernel
def asg (h : Hole → Row) (v : V) : Bool := decide (h v.2 = v.1)
theorem asg_sat_coll (h : Hole → Row) {N : C} (hN : Coll N) : ClauseSat (asg h) N := by
  obtain ⟨i, k, j, hik, rfl⟩ := hN
  by_cases hi : h j = i
  · refine ⟨((k, j), false), by simp [colAx], ?_⟩
    simp [asg, hi, hik]
  · refine ⟨((i, j), false), by simp [colAx], ?_⟩
    simp [asg, hi]
theorem singleton_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]

theorem linear_iff (a : V → Bool) (C : Clause V) :
    LinClauseSat a (linOfClause C) ↔ ClauseSat a C := by
  simp only [LinClauseSat, linOfClause, Finset.mem_image, ClauseSat]
  constructor
  · rintro ⟨q, ⟨⟨v,s⟩, hs, rfl⟩, hq⟩
    exact ⟨(v,s), hs, (singleton_sat _ _ _).1 hq⟩
  · rintro ⟨⟨v,s⟩, hs, hv⟩
    exact ⟨({v},s), ⟨(v,s), hs, rfl⟩, (singleton_sat _ _ _).2 hv⟩
end PEqualNP.Outside.L_pcx_712.Rows
namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows

abbrev Point := Hole → Row
abbrev Form := Finset V
def misses (i : Row) (h : Point) : Prop := ∀ j, h j ≠ i
def test (f : Form) (h : Point) : Bool := decide (Odd (f.filter (fun v => asg h v = true)).card)
def bad (D : LinClause V) (h : Point) : Prop := ¬ LinClauseSat (asg h) D

theorem bad_row (i : Row) (h : Point) : bad (linOfClause (rowAx i)) h ↔ misses i h := by
  rw [bad, linear_iff]
  constructor
  · intro hn j e
    exact hn (satRowOf (by simp [asg,e] : asg h (i,j) = true))
  · rintro m ⟨q,hq,sat⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    simp [asg, m j] at sat

theorem bad_ax {D : LinClause V} (hd : D ∈ linOfClause '' PHP 4 3)
    {h : Point} (hh : bad D h) : ∃ i, ∀ g, bad D g → misses i g := by
  obtain ⟨B,hB,rfl⟩ := hd
  rcases phpCases.mp hB with ⟨i,rfl⟩ | col
  · exact ⟨i,fun g => (bad_row i g).1⟩
  · exact (hh ((linear_iff _ _).2 (asg_sat_coll h col))).elim

def oddBits (p : Hole → Bool) : Bool := decide (Odd (Finset.univ.filter (fun j => p j = true)).card)

theorem test_bits (f : Form) (h : Point) :
    test f h = oddBits (fun j => decide ((h j, j) ∈ f)) := by
  let emb : Hole ↪ V := ⟨fun j => (h j, j), fun _ _ e => congrArg Prod.snd e⟩
  have he : f.filter (fun v => asg h v = true) =
      (Finset.univ.filter (fun j => (h j,j) ∈ f)).map emb := by
    ext v
    rcases v with ⟨i,j⟩
    simp only [Finset.mem_filter, asg, decide_eq_true_eq, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨mem,e⟩
      subst i
      exact ⟨j,mem,rfl⟩
    · rintro ⟨k,mem,eq⟩
      change (h k,k) = (i,j) at eq
      cases eq
      exact ⟨mem,rfl⟩
  simp [test, oddBits, he]

def mix (p q s : Hole → Bool) (j : Hole) : Bool := if s j then q j else p j

theorem toggle_exists (p q t u : Hole → Bool) :
    ∃ s : Hole → Bool, (∃ j, s j = true) ∧ oddBits (mix p q s) = oddBits p ∧
      oddBits (mix t u s) = oddBits t := by
  revert p q t u
  decide +kernel

/-- Two parity observations cannot certify that a pigeon is missing. -/
theorem escape (f g : Form) (h : Point) (i : Row) :
    ∃ h' : Point, test f h' = test f h ∧ test g h' = test g h ∧ ¬ misses i h' := by
  obtain ⟨s,⟨j,hj⟩,hf,hg⟩ := toggle_exists
    (fun j => decide ((h j,j) ∈ f)) (fun j => decide ((i,j) ∈ f))
    (fun j => decide ((h j,j) ∈ g)) (fun j => decide ((i,j) ∈ g))
  let h' : Point := fun j => if s j then i else h j
  have bits (a : Form) : (fun j : Hole => decide ((h' j,j) ∈ a)) =
      mix (fun j => decide ((h j,j) ∈ a)) (fun j => decide ((i,j) ∈ a)) s := by
    funext j
    cases hs : s j <;> simp [h', mix, hs]
  refine ⟨h', ?_, ?_, fun m => m j (by simp [h', hj])⟩
  · simpa only [test_bits, bits] using hf
  · simpa only [test_bits, bits] using hg

theorem single_missing : ∀ i : Row, ∃ h : Point, ∀ j, misses j h → j = i := by
  unfold misses
  decide +kernel

theorem eq_sat (h : Point) (q : LinEq V) : LinEqSat (asg h) q ↔ test q.1 h = q.2 := by
  cases b : q.2 <;> simp [LinEqSat, test, b]

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows

abbrev Source := Row ⊕ Nat
def holds (C : Nat → LinClause V) (x : Source) (h : Point) : Prop :=
  match x with
  | .inl row => misses row h
  | .inr i => bad (C i) h

def allowed (S : Finset Nat) (i : Nat) (x : Source) : Prop :=
  match x with
  | .inl _ => True
  | .inr j => j ∈ S ∧ j < i

structure Program (C : Nat → LinClause V) (S : Finset Nat) where
  pivot : Nat → Form
  next : Nat → Bool → Source
  older : ∀ i ∈ S, ∀ b, allowed S i (next i b)
  route : ∀ i ∈ S, ∀ h, bad (C i) h → holds C (next i (test (pivot i) h)) h

variable {C : Nat → LinClause V} {S : Finset Nat}
def entry (p : Program C S) (i : Nat) : Prop := ∃ b row, p.next i b = .inl row

/-- At the earliest gate covering a nonempty halfspace, both parents are gates.
The whole space is also a halfspace, using the zero test. -/
theorem first_half (p : Program C S) (f : Form) (b : Bool) (x : Point)
    (hx : test f x = b) (i : Nat) (hi : i ∈ S)
    (covers : ∀ h, test f h = b → bad (C i) h)
    (minimal : ∀ j < i, j ∈ S → ¬ ∀ h, test f h = b → bad (C j) h) : ¬ entry p i := by
  rintro ⟨branch,row,leaf⟩
  have empty : ∀ h, test f h = b → test (p.pivot i) h ≠ branch := by
    intro h hh hb
    obtain ⟨g,gf,gt,hit⟩ := escape f (p.pivot i) h row
    have rr := p.route i hi g (covers g (gf.trans hh))
    rw [gt,hb,leaf] at rr
    exact hit rr
  have flip : ∀ h, test f h = b → test (p.pivot i) h = !branch := by
    intro h hh
    exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ (empty h hh)
  have other : ∀ h, test f h = b → holds C (p.next i (!branch)) h := by
    intro h hh
    simpa only [flip h hh] using p.route i hi h (covers h hh)
  cases eq : p.next i (!branch) with
  | inl k =>
    obtain ⟨g,gf,_,hit⟩ := escape f f x k
    exact hit (by simpa only [eq,holds] using other g (gf.trans hx))
  | inr j =>
    have ord := p.older i hi (!branch)
    rw [eq] at ord
    exact minimal j ord.2 ord.1 (by simpa only [eq,holds] using other)

/-- The first whole-space gate and the first gate on each of its two sides are distinct. -/
theorem internal_three (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) :
    ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ entry p a ∧ ¬ entry p b ∧ ¬ entry p c := by
  classical
  let r := Nat.find full
  obtain ⟨hr,allr⟩ := Nat.find_spec full
  have early : ∀ j < r, j ∈ S → ¬ ∀ h, bad (C j) h :=
    fun j hj hm hh => Nat.find_min full hj ⟨hm,hh⟩
  have trivialTest (h : Point) : test ∅ h = false := by simp [test]
  have noR : ¬ entry p r := first_half p ∅ false (fun _ => 0) (trivialTest _) r hr
    (fun h _ => allr h) (fun j hj hm hh => early j hj hm (fun h => hh h (trivialTest h)))
  let f := p.pivot r
  have side (b : Bool) : ∃ j, j ∈ S ∧ j < r ∧ ∀ h, test f h = b → bad (C j) h := by
    cases e : p.next r b with
    | inl k => exact (noR ⟨b,k,e⟩).elim
    | inr j =>
      have ord := p.older r hr b
      rw [e] at ord
      refine ⟨j,ord.1,ord.2,?_⟩
      intro h hb
      have hh := p.route r hr h (allr h)
      simpa only [← show f = p.pivot r from rfl, hb,e,holds] using hh
  have nonemptySide (b : Bool) : ∃ h, test f h = b := by
    by_contra! hn
    obtain ⟨j,jm,lt,hj⟩ := side (!b)
    apply early j lt jm
    intro h
    apply hj
    exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ (hn h)
  let m := fun b => Nat.find (side b)
  have spec (b : Bool) := Nat.find_spec (side b)
  have internal (b : Bool) : ¬ entry p (m b) := by
    obtain ⟨x,hx⟩ := nonemptySide b
    exact first_half p f b x hx (m b) (spec b).1 (spec b).2.2 (fun j hj jm cov =>
      Nat.find_min (side b) hj ⟨jm, hj.trans (spec b).2.1, cov⟩)
  have ne : m false ≠ m true := by
    intro he
    apply early (m false) (spec false).2.1 (spec false).1
    intro h
    cases hb : test f h with
    | false => exact (spec false).2.2 h hb
    | true => rw [he]; exact (spec true).2.2 h hb
  exact ⟨m false,m true,r,(spec false).1,(spec true).1,hr,ne,
    ne_of_lt (spec false).2.1,ne_of_lt (spec true).2.1,internal false,internal true,noR⟩

theorem first_point (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) (h : Point) :
    ∃ i ∈ S, bad (C i) h ∧ ∃ b row, p.next i b = .inl row ∧ misses row h := by
  classical
  obtain ⟨r,hr,allr⟩ := full
  have ex : ∃ i, i ∈ S ∧ bad (C i) h := ⟨r,hr,allr h⟩
  let i := Nat.find ex
  obtain ⟨hi,hb⟩ := Nat.find_spec ex
  let b := test (p.pivot i) h
  have hh : holds C (p.next i b) h := p.route i hi h hb
  cases eq : p.next i b with
  | inl row => exact ⟨i,hi,hb,b,row,eq,by simpa only [eq,holds] using hh⟩
  | inr j =>
    have ord := p.older i hi b
    rw [eq] at ord
    exact (Nat.find_min ex ord.2 ⟨ord.1,by simpa only [eq,holds] using hh⟩).elim

/-- An affine falsification set with two row parents cannot cover a nonempty halfspace. -/
theorem pair_not_half (p : Program C S) {i : Nat} (hi : i ∈ S)
    (both : ∀ b, ∃ row, p.next i b = .inl row)
    (f : Form) (x : Point) : ¬ ∀ h, test f h = test f x → bad (C i) h := by
  intro cov
  obtain ⟨row,er⟩ := both (test (p.pivot i) x)
  obtain ⟨g,gf,gt,hit⟩ := escape f (p.pivot i) x row
  have rr := p.route i hi g (cov g gf)
  rw [gt,er] at rr
  exact hit rr

theorem six (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) : 6 ≤ S.card := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,na,nb,nc⟩ := internal_three p full
  let E := S.filter (entry p)
  have three : 3 ≤ (S \ E).card := by
    have sub : ({a,b,c} : Finset Nat) ⊆ S \ E := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp_all [E]
    simpa [ab,ac,bc] using Finset.card_le_card sub
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (entry p) S)
  change (S \ E).card + E.card = S.card at partition
  by_contra! small
  have two : E.card ≤ 2 := by omega
  obtain ⟨r,hr,_⟩ := (show ∃ i ∈ S, ∀ h, bad (C i) h from full)
  obtain ⟨u,v,hu,hv,_,_,uv⟩ := PEqualNP.Outside.L_pcx_712.Orientation.two_cover_sources hr
    (show E ⊆ S from Finset.filter_subset _ _) two
  let gate (b : Bool) := if b then u else v
  have loc {i} (em : i ∈ E) : ∃ k, gate k = i := by
    rcases uv i em with e | e
    · exact ⟨true,e.symm⟩
    · exact ⟨false,e.symm⟩
  have allrows (row : Row) : ∃ t : Bool × Bool, p.next (gate t.1) t.2 = .inl row := by
    obtain ⟨h,only⟩ := single_missing row
    obtain ⟨i,im,_,s,k,hs,miss⟩ := first_point p full h
    obtain ⟨d,hd⟩ := loc (Finset.mem_filter.2 ⟨im,⟨s,k,hs⟩⟩)
    exact ⟨(d,s),by simpa only [hd, only k miss] using hs⟩
  choose slot spec using allrows
  have inj : Function.Injective slot := by
    intro k j eq
    exact Sum.inl.inj ((spec k).symm.trans (eq ▸ spec j))
  have onto := (Fintype.bijective_iff_injective_and_card slot).2
    ⟨inj,by decide +kernel⟩
  have terminals (d s : Bool) : ∃ row, p.next (gate d) s = .inl row := by
    obtain ⟨row,eq⟩ := onto.2 (d,s)
    exact ⟨row,by simpa only [eq] using spec row⟩
  have pairU := pair_not_half p hu (terminals true)
  have pairV := pair_not_half p hv (terminals false)
  have unionUV (h : Point) : bad (C u) h ∨ bad (C v) h := by
    obtain ⟨i,im,hi,s,k,hs,_⟩ := first_point p full h
    rcases uv i (Finset.mem_filter.2 ⟨im,⟨s,k,hs⟩⟩) with e | e
    · exact Or.inl (e ▸ hi)
    · exact Or.inr (e ▸ hi)
  have someSat : ∃ x, ¬ bad (C u) x := by
    by_contra! allU
    exact pairU ∅ (fun _ => 0) (fun h _ => allU h)
  obtain ⟨x,sat⟩ := someSat
  obtain ⟨q,hq,qx⟩ := Classical.byContradiction (p := LinClauseSat (asg x) (C u)) sat
  apply pairV q.1 x
  intro h eq
  apply (unionUV h).resolve_left
  intro no
  exact no ⟨q,hq,(eq_sat h q).2 (eq.trans ((eq_sat x q).1 qx))⟩

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Graph
abbrev Formula := (linOfClause : Clause V → LinClause V) '' PHP 4 3
def zero (C : ClauseMap V) (i : Nat) : Prop := ¬ ∃ h : Point, bad (C i) h
def advances (C : ClauseMap V) (P : Parents) (i : Nat) : Prop :=
  (P i).length = 2 ∧ ¬ zero C i ∧ ∀ j ∈ P i, ¬ zero C j

noncomputable def steps (C : ClauseMap V) (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Live P r).filter (advances C P)

theorem split_bad {C D R : LinClause V} (h : Point) {f : Form}
    (eq : R = C.erase (f,false) ∪ D.erase (f,true)) (no : bad R h) :
    if test f h then bad C h else bad D h := by
  simpa only [test, decide_eq_true_eq, bad] using resolve_branch (asg h) eq no

theorem allowed_mono {S : Finset Nat} {n m : Nat} {x : Source}
    (hn : allowed S n x) (le : n ≤ m) : allowed S m x := by
  cases x with
  | inl => trivial
  | inr j => exact ⟨hn.1,lt_of_lt_of_le hn.2 le⟩

/-- Weakening and a resolution with a zero parent need no gate on the occupancy cube. -/
theorem proxy {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (i : Nat) (il : i ∈ Live P r)
    (pos : ¬ zero C i) :
    ∃ x : Source, allowed (steps C P r) (i+1) x ∧ ∀ h, bad (C i) h → holds C x h := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have le := walk_le (bounded_edge rules) ((live_iff rules).1 il)
    have pass (j : Nat) (ji : j < i) (ej : j ∈ P i) (inc : ∀ h, bad (C i) h → bad (C j) h) :
        ∃ x, allowed (steps C P r) (i+1) x ∧ ∀ h, bad (C i) h → holds C x h := by
      obtain ⟨h,hh⟩ := Classical.byContradiction (p := ∃ h, bad (C i) h) pos
      have jp : ¬ zero C j := fun z => z ⟨h,inc h hh⟩
      obtain ⟨x,ok,cov⟩ := ih j ji (live_closed rules il ej) jp
      exact ⟨x,allowed_mono ok (by omega),fun h hi => cov h (inc h hi)⟩
    rcases rules i le with ⟨_,ax⟩ | ⟨j,ji,pp,imp⟩ | ⟨j,ji,k,ki,pp,f,_,_,eq⟩
    · obtain ⟨h,hh⟩ := Classical.byContradiction (p := ∃ h, bad (C i) h) pos
      obtain ⟨row,cov⟩ := bad_ax ax hh
      exact ⟨.inl row,trivial,cov⟩
    · exact pass j ji (by simp [pp]) (fun h hn sat => hn (imp _ sat))
    · by_cases zj : zero C j
      · apply pass k ki (by simp [pp])
        intro h hh
        have sp := split_bad h eq hh
        split at sp
        · exact (zj ⟨h,sp⟩).elim
        · exact sp
      by_cases zk : zero C k
      · apply pass j ji (by simp [pp])
        intro h hh
        have sp := split_bad h eq hh
        split at sp
        · exact sp
        · exact (zk ⟨h,sp⟩).elim
      have mem : i ∈ steps C P r :=
        Finset.mem_filter.2 ⟨il,by simp [advances,pp,pos,zj,zk]⟩
      exact ⟨.inr i,⟨mem,Nat.lt_succ_self _⟩,fun _ => id⟩

theorem compressed {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) : Nonempty (Program C (steps C P r)) := by
  classical
  let S := steps C P r
  have data (i : Nat) : ∃ f : Form, ∃ nxt : Bool → Source,
      i ∈ S → (∀ b, allowed S i (nxt b)) ∧ ∀ h, bad (C i) h → holds C (nxt (test f h)) h := by
    by_cases im : i ∈ S
    · obtain ⟨il,bin,_,pars⟩ := Finset.mem_filter.1 im
      have le := walk_le (bounded_edge rules) ((live_iff rules).1 il)
      rcases rules i le with ⟨pp,_⟩ | ⟨j,_,pp,_⟩ | ⟨j,ji,k,ki,pp,f,_,_,eq⟩
      · simp [pp] at bin
      · simp [pp] at bin
      · have ej : j ∈ P i := by simp [pp]
        have ek : k ∈ P i := by simp [pp]
        obtain ⟨x,ox,cx⟩ := proxy rules j (live_closed rules il ej) (pars j ej)
        obtain ⟨y,oy,cy⟩ := proxy rules k (live_closed rules il ek) (pars k ek)
        refine ⟨f,fun b => if b then x else y,fun _ => ⟨?_,?_⟩⟩
        · intro b
          cases b
          · exact allowed_mono oy ki
          · exact allowed_mono ox ji
        · intro h hh
          have sp := split_bad h eq hh
          cases e : test f h <;> simp only [e, Bool.false_eq_true, ite_false, ite_true] at sp ⊢
          · exact cy h sp
          · exact cx h sp
    · exact ⟨∅,fun _ => .inl 0,fun hm => (im hm).elim⟩
  choose f nxt spec using data
  exact ⟨⟨f,nxt,fun i im => (spec i im).1,fun i im => (spec i im).2⟩⟩

theorem many_steps {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (root : ∀ h, bad (C r) h) : 6 ≤ (steps C P r).card := by
  obtain ⟨p⟩ := compressed rules
  have rn : ¬ zero C r := fun z => z ⟨fun _ => 0,root _⟩
  obtain ⟨x,ok,cov⟩ := proxy rules r ((live_iff rules).2 .refl) rn
  cases x with
  | inl row => exact ((cov (fun _ => row) (root _) : misses row (fun _ => row)) 0 rfl).elim
  | inr j => exact six p ⟨j,ok.1,fun h => cov h (root h)⟩

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Occupancy

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Charge

def ZLeaf (C : ClauseMap V) (P : Parents) (i : Nat) : Prop := P i = [] ∧ zero C i

noncomputable def zeroLeaves (C : ClauseMap V) (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Live P r).filter (ZLeaf C P)

theorem conservation {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (root : ∀ h, bad (C r) h) :
    (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card +
      (zeroLeaves C P r).card
      ≤ (Live P r).card := by
  classical
  let L := Live P r
  let Z := L.filter (zero C)
  let A := L.filter (ZLeaf C P)
  have lower : Z.card ≤ ∑ i ∈ L, ∑ j ∈ Z, (P i).count j := by
    rw [Finset.sum_comm]
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨jm,zj⟩ := Finset.mem_filter.1 hj
        have ne : j ≠ r := fun eq => zj ⟨fun _ => 0,eq ▸ root _⟩
        exact inDegree_pos rules jm ne
  have countOne (j : Nat) : (∑ z ∈ Z, [j].count z) = (if j ∈ Z then 1 else 0) := by
    simp [List.count_cons]
  have countPair (j k : Nat) : (∑ z ∈ Z, [j,k].count z) =
      (if k ∈ Z then 1 else 0) + (if j ∈ Z then 1 else 0) := by
    simp [List.count_cons, Finset.sum_add_distrib]
  have localBound (i : Nat) (im : i ∈ L) :
      (if (P i).length = 0 then 1 else 0) + (if (P i).length = 1 then 1 else 0) +
      (if advances C P i then 1 else 0) + (if ZLeaf C P i then 1 else 0) +
      (∑ j ∈ Z, (P i).count j) ≤ 1 + (if zero C i then 1 else 0) := by
    have le := walk_le (bounded_edge rules) ((live_iff rules).1 im)
    have memZ (j : Nat) (ej : j ∈ P i) : j ∈ Z ↔ zero C j :=
      ⟨fun h => (Finset.mem_filter.1 h).2,fun h => Finset.mem_filter.2 ⟨live_closed rules im ej,h⟩⟩
    rcases rules i le with ⟨pp,_⟩ | ⟨j,_,pp,imp⟩ | ⟨j,_,k,_,pp,f,_,_,eq⟩
    · by_cases zi : zero C i <;> simp [pp,advances,ZLeaf,zi]
    · have hmem := memZ j (by simp [pp])
      have force : zero C j → zero C i := by
        rintro zj ⟨h,hh⟩
        exact zj ⟨h,fun sat => hh (imp _ sat)⟩
      rw [pp,countOne]
      by_cases zj : zero C j <;> by_cases zi : zero C i <;>
        simp_all [advances, ZLeaf]
    · have jm := memZ j (by simp [pp])
      have km := memZ k (by simp [pp])
      have force : zero C j → zero C k → zero C i := by
        rintro zj zk ⟨h,hh⟩
        have sp := split_bad h eq hh
        split at sp
        · exact zj ⟨h,sp⟩
        · exact zk ⟨h,sp⟩
      rw [pp,countPair]
      by_cases zj : zero C j <;> by_cases zk : zero C k <;> by_cases zi : zero C i <;>
        simp_all [advances, ZLeaf]
  have sumBound := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib] at sumBound
  have count (Q : Nat → Prop) [DecidablePred Q] :
      (∑ i ∈ L, if Q i then 1 else 0) = (L.filter Q).card := by
    rw [← Finset.sum_filter]; simp
  simp only [count, Finset.sum_const, nsmul_eq_mul, mul_one] at sumBound
  change (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card + A.card +
    (∑ i ∈ L, ∑ j ∈ Z, (P i).count j) ≤ L.card + Z.card at sumBound
  suffices (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card + A.card ≤ L.card by
    exact this
  omega

abbrev AxId := ↥axiomBank
def labeled (k : AxId) := linOfClause k.val
theorem ax_range : Formula = Set.range labeled := by
  ext D
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨⟨B,(mem_axiomBank B).2 hB⟩,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k.val,(mem_axiomBank _).1 k.property,rfl⟩

theorem ax_critical (k : AxId) : ∃ a : V → Bool, ∀ j, (¬ LinClauseSat a (labeled j)) ↔ j = k := by
  obtain ⟨a,no,yes⟩ := critical ((mem_axiomBank _).1 k.property)
  refine ⟨a, fun j => ?_⟩
  rw [labeled,linear_iff]
  constructor
  · intro hn
    by_contra ne
    exact hn (yes _ ((mem_axiomBank _).1 j.property) (fun e => ne (Subtype.ext e)))
  · rintro rfl
    exact no

theorem ax_count {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    22 ≤ (WithArity P r 0).card := by
  obtain ⟨_,_,_,lb,_⟩ := unique_leaves rules fr labeled ax_range ax_critical
  simpa [AxId, axiomBank_card] using lb

theorem col_lin (k : Collision) : linOfClause (colAx k.val.1 k.val.2.1 k.val.2.2) = collision k := by
  simp [linOfClause,colAx,collision,PEqualNP.Outside.L_pcx_712.Orientation.neg,first,second]

theorem col_critical (k : Collision) : ∃ a, ∀ D ∈ Formula, ¬ LinClauseSat a D → D = collision k := by
  let B := colAx k.val.1 k.val.2.1 k.val.2.2
  have mem : B ∈ PHP 4 3 := collisionPHP ⟨_,_,_,ne_of_lt k.property,rfl⟩
  obtain ⟨a,_,yes⟩ := critical mem
  refine ⟨a,?_⟩
  rintro _ ⟨D,hD,rfl⟩ hn
  have eq : D = B := by
    by_contra ne
    exact hn ((linear_iff _ _).2 (yes _ hD ne))
  rw [eq]
  exact col_lin k

theorem col_count {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    18 ≤ (zeroLeaves C P r).card := by
  classical
  let A := (Live P r).filter (ZLeaf C P)
  have locate (k : Collision) : ∃ j ∈ A, C j = collision k := by
    obtain ⟨a,one⟩ := col_critical k
    obtain ⟨j,jp,ax,no,walk⟩ := localized_route rules a le_rfl (fr a)
    have eq := one _ ax no
    have jm := (live_iff rules).2 (walk_sub (fun e => e.1) walk)
    refine ⟨j,Finset.mem_filter.2 ⟨jm,jp,?_⟩,eq⟩
    rintro ⟨h,hh⟩
    rw [eq,← col_lin] at hh
    exact hh ((linear_iff _ _).2 (asg_sat_coll h ⟨_,_,_,ne_of_lt k.property,rfl⟩))
  choose j jm je using locate
  have inj : Function.Injective j := fun k l he =>
    collision_injective ((je k).symm.trans ((congrArg C he).trans (je l)))
  have sub : Finset.univ.image j ⊆ A := by
    rintro _ hh
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hh
    exact jm k
  have lb := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,nCollision] at lb
  exact lb

/-- Each additional reachable weakening adds one line to the occupancy lower bound. -/
theorem length_by_weakenings {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    46 + (WithArity P r 1).card ≤ (Live P r).card := by
  have root : ∀ h, bad (C r) h := fun h => fr _
  have budget := conservation rules root
  have progress := many_steps rules root
  have axes := ax_count rules fr
  have collisions := col_count rules fr
  omega

end PEqualNP.Outside.L_pcx_712.Occupancy


namespace PEqualNP.Outside.L_pcx_712.Main

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Occupancy PEqualNP.Outside.L_pcx_712.Charge PEqualNP.Outside.L_pcx_712.Strip
open PEqualNP.Outside.L_pcx_712.Orientation (axis_sat)

theorem php_ax_sat (D : LinClause Grid) (h : D ∈ Formula) : ∃ a : Grid → Bool, LinClauseSat a D := by
  obtain ⟨C, hC, rfl⟩ := h
  rcases hC with ⟨i, rfl⟩ | ⟨i,j,h,hne,rfl⟩
  · refine ⟨fun _ => true, ({(i, (0 : Fin 3))}, true), ?_, (axis_sat _ _ _).2 rfl⟩
    exact Finset.mem_image.2 ⟨((i,(0 : Fin 3)),true), by simp, rfl⟩
  · refine ⟨fun _ => false, ({(i, h)}, false), ?_, (axis_sat _ _ _).2 rfl⟩
    exact Finset.mem_image.2 ⟨((i,h),false), by simp, rfl⟩

theorem verify (π : List (LinClause Grid)) (refute : IsLinRefutation (PHP 4 3) π)
    (small : π.length ≤ 48) : False := by
  classical
  let π' := π.filter useful
  have hempty : ∅ ∈ π' := List.mem_filter.2
    ⟨refute.2, (useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C, P, graph⟩ := build_graph (prune_taut refute.1)
  obtain ⟨r, lr, fr, _, c, _, d, _, _, introP, _, _, _⟩ := first_false graph hempty php_ax_sat
  have size : (Live P r).card ≤ 48 := by
    have hs : π'.length ≤ π.length := List.length_filter_le _ _
    exact (live_card_le P r).trans ((Nat.succ_le_of_lt lr).trans (hs.trans small))
  have rules : ∀ i ≤ r, Rule Formula C P i := fun i h => graph.1 i (h.trans_lt lr)
  by_cases high : 3 ≤ (WithArity P r 1).card
  · have bound := length_by_weakenings rules fr
    omega
  · let C' := fun i => strip (C i)
    have pu : ∀ D ∈ Formula, ∀ q ∈ D, q.1.card = 1 := fun _ h => php_pure h
    have live : ∀ i ≤ r, ∃ a, FalseAt C a i := fun i h => encoded_useful graph (h.trans_lt lr)
    have root : C' r = ∅ := strip_false fr
    have ss : ∀ i ≤ r, Rule Formula C' P i := strip_rules rules live pu
    have sf : ∀ a, FalseAt C' a r := by simp [FalseAt,root,LinClauseSat]
    have sl : ∀ i ≤ r, ∃ a, FalseAt C' a i := by
      intro i hi
      obtain ⟨a,ha⟩ := live i hi
      exact ⟨a, fun h => ha ((strip_sat (live i hi) a).1 h)⟩
    have recover := PEqualNP.Outside.L_pcx_712.Recovery.recover_of_few ss pu root sl (by omega)
    have bound := low_bound_of_recover ss sf (by simp [introP]) (ax_count ss sf) recover col_critical
    omega

end PEqualNP.Outside.L_pcx_712.Main

theorem PEqualNP.Outside.L_pcx_712 :
    (¬ (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ 48)) := by
  rintro ⟨π, refute, small⟩
  exact PEqualNP.Outside.L_pcx_712.Main.verify π refute small


namespace PEqualNP.Outside.L_pcx_712.Occupancy
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Charge
noncomputable def zeroSurplus (C : ClauseMap V) (P : Parents) (r : Nat) : Nat := by
  classical
  let L := Live P r
  let Z := L.filter (zero C)
  exact (∑ i ∈ L, ∑ j ∈ Z, (P i).count j) - Z.card

noncomputable def zeroInbound (C : ClauseMap V) (P : Parents) (r : Nat) : Nat := by
  classical
  let L := Live P r
  let Z := L.filter (zero C)
  exact ∑ i ∈ L, if zero C i then (P i).length - ∑ j ∈ Z, (P i).count j else 0

theorem conservation_boundary {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (root : ∀ h, bad (C r) h) :
    (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card +
      (zeroLeaves C P r).card + zeroSurplus C P r + zeroInbound C P r
      ≤ (Live P r).card := by
  classical
  let L := Live P r
  let Z := L.filter (zero C)
  let A := L.filter (ZLeaf C P)
  have lower : Z.card ≤ ∑ i ∈ L, ∑ j ∈ Z, (P i).count j := by
    rw [Finset.sum_comm]
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨jm,zj⟩ := Finset.mem_filter.1 hj
        have ne : j ≠ r := fun eq => zj ⟨fun _ => 0,eq ▸ root _⟩
        exact inDegree_pos rules jm ne
  have countOne (j : Nat) : (∑ z ∈ Z, [j].count z) = (if j ∈ Z then 1 else 0) := by
    simp [List.count_cons]
  have countPair (j k : Nat) : (∑ z ∈ Z, [j,k].count z) =
      (if k ∈ Z then 1 else 0) + (if j ∈ Z then 1 else 0) := by
    simp [List.count_cons, Finset.sum_add_distrib]
  have localBound (i : Nat) (im : i ∈ L) :
      (if (P i).length = 0 then 1 else 0) + (if (P i).length = 1 then 1 else 0) +
      (if advances C P i then 1 else 0) + (if ZLeaf C P i then 1 else 0) +
      (∑ j ∈ Z, (P i).count j) +
      (if zero C i then (P i).length - ∑ j ∈ Z, (P i).count j else 0) ≤ 1 + (if zero C i then 1 else 0) := by
    have le := walk_le (bounded_edge rules) ((live_iff rules).1 im)
    have memZ (j : Nat) (ej : j ∈ P i) : j ∈ Z ↔ zero C j :=
      ⟨fun h => (Finset.mem_filter.1 h).2,fun h => Finset.mem_filter.2 ⟨live_closed rules im ej,h⟩⟩
    rcases rules i le with ⟨pp,_⟩ | ⟨j,_,pp,imp⟩ | ⟨j,_,k,_,pp,f,_,_,eq⟩
    · by_cases zi : zero C i <;> simp [pp,advances,ZLeaf,zi]
    · have hmem := memZ j (by simp [pp])
      have force : zero C j → zero C i := by
        rintro zj ⟨h,hh⟩
        exact zj ⟨h,fun sat => hh (imp _ sat)⟩
      rw [pp,countOne]
      by_cases zj : zero C j <;> by_cases zi : zero C i <;>
        simp_all [advances, ZLeaf]
    · have jm := memZ j (by simp [pp])
      have km := memZ k (by simp [pp])
      have force : zero C j → zero C k → zero C i := by
        rintro zj zk ⟨h,hh⟩
        have sp := split_bad h eq hh
        split at sp
        · exact zj ⟨h,sp⟩
        · exact zk ⟨h,sp⟩
      rw [pp,countPair]
      by_cases zj : zero C j <;> by_cases zk : zero C k <;> by_cases zi : zero C i <;>
        simp_all [advances, ZLeaf]
  have sumBound := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib] at sumBound
  have count (Q : Nat → Prop) [DecidablePred Q] :
      (∑ i ∈ L, if Q i then 1 else 0) = (L.filter Q).card := by
    rw [← Finset.sum_filter]; simp
  simp only [count, Finset.sum_const, nsmul_eq_mul, mul_one] at sumBound
  change (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card + A.card +
    (∑ i ∈ L, ∑ j ∈ Z, (P i).count j) +
    (∑ i ∈ L, if zero C i then (P i).length - ∑ j ∈ Z, (P i).count j else 0) ≤ L.card + Z.card at sumBound
  change (WithArity P r 0).card + (WithArity P r 1).card + (steps C P r).card + A.card +
    ((∑ i ∈ L, ∑ j ∈ Z, (P i).count j) - Z.card) +
    (∑ i ∈ L, if zero C i then (P i).length - ∑ j ∈ Z, (P i).count j else 0) ≤ L.card
  omega

theorem physical_boundary {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    40 + (WithArity P r 1).card + (steps C P r).card + zeroSurplus C P r + zeroInbound C P r ≤ (Live P r).card ∧
    46 + (WithArity P r 1).card + zeroSurplus C P r + zeroInbound C P r ≤ (Live P r).card := by
  have root : ∀ h, bad (C r) h := fun h => fr _
  have bound := conservation_boundary rules root
  have progress := many_steps rules root
  have leaves := ax_count rules fr
  have collisions := col_count rules fr
  constructor <;> omega

end PEqualNP.Outside.L_pcx_712.Occupancy
namespace PEqualNP.Outside.L_pcx_119_compile
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

private theorem twoCompatible {R : Clause V} (no : ∃a,¬ClauseSat a R)
    {l m : Literal V} (hl : l∉R) (hm : m∉R) (ok : l.1=m.1 → l.2=m.2) :
    ∃a,¬ClauseSat a R ∧ a l.1=l.2 ∧ a m.1=m.2 := by
  obtain ⟨z,hz⟩:=no
  let a (i : V) := if i=l.1 then l.2 else if i=m.1 then m.2 else z i
  have la : a l.1=l.2 := by simp [a]
  have ma : a m.1=m.2 := by
    by_cases h : m.1=l.1
    · simp [a,h,ok h.symm]
    · simp [a,h]
  refine ⟨a,?_,la,ma⟩
  rintro ⟨i,hi,h⟩
  by_cases e : i.1=l.1
  · have f : i=l := Prod.ext e (by rw [←h,e,la])
    exact hl (f ▸ hi)
  by_cases e' : i.1=m.1
  · have f : i=m := Prod.ext e' (by rw [←h,e',ma])
    exact hm (f ▸ hi)
  exact hz ⟨i,hi,by simpa [a,e,e'] using h⟩

private theorem ordinaryWeak {C R : Clause V} (nt : ∃a,¬ClauseSat a R)
    (wk : ∀a,ClauseSat a C → ClauseSat a R) : C⊆R := by
  intro l hl
  by_contra miss
  obtain ⟨a,no,on,_⟩:=twoCompatible nt miss miss (fun _=>rfl)
  exact no (wk a ⟨l,hl,on⟩)

private theorem ordinaryPair {C D R : Clause V} (nt : ∃a,¬ClauseSat a R)
    (hr : ∀a,ClauseSat a C → ClauseSat a D → ClauseSat a R) :
    C⊆R ∨ D⊆R ∨ ∃T,T⊆R ∧ (IsResolvent C D T ∨ IsResolvent D C T) := by
  classical
  by_cases cs : C⊆R
  · exact Or.inl cs
  by_cases ds : D⊆R
  · exact Or.inr (Or.inl ds)
  right;right
  obtain ⟨l,lc,lr⟩:=Finset.not_subset.mp cs
  obtain ⟨m,md,mr⟩:=Finset.not_subset.mp ds
  have cross {i j : Literal V} (ic : i∈C) (jd : j∈D) (ir : i∉R) (jr : j∉R) :
      i.1=j.1 ∧ i.2≠j.2 := by
    by_contra! fail
    obtain ⟨a,no,ia,ja⟩:=twoCompatible nt ir jr fail
    exact no (hr a ⟨i,ic,ia⟩ ⟨j,jd,ja⟩)
  have ex:=cross lc md lr mr
  have cpart : C.erase l ⊆ R := by
    intro i hi
    obtain ⟨ne,ic⟩:=Finset.mem_erase.mp hi
    by_contra ir
    have f:=cross ic md ir mr
    apply ne
    apply Prod.ext (f.1.trans ex.1.symm)
    cases a:i.2 <;> cases b:l.2 <;> cases c:m.2 <;> simp_all
  have dpart : D.erase m ⊆ R := by
    intro i hi
    obtain ⟨ne,di⟩:=Finset.mem_erase.mp hi
    by_contra ir
    have f:=cross lc di lr ir
    apply ne
    apply Prod.ext (f.1.symm.trans ex.1)
    cases a:i.2 <;> cases b:l.2 <;> cases c:m.2 <;> simp_all
  refine ⟨C.erase l ∪ D.erase m,Finset.union_subset cpart dpart,?_⟩
  rcases l with ⟨v,b⟩;rcases m with ⟨w,d⟩
  change v=w ∧ b≠d at ex
  obtain ⟨rfl,hn⟩:=ex
  cases b <;> cases d <;> simp at hn
  · exact Or.inr ⟨v,md,lc,Finset.union_comm _ _⟩
  · exact Or.inl ⟨v,lc,md,rfl⟩

inductive Log (F : Set (LinClause V)) :
    List (LinClause V × LinClause V) → List (LinClause V) → Prop where
| nil : Log F [] []
| ax {W π C} : Log F W π → C∈F → Log F W (C::π)
| res {W π C D R} : Log F W π → C∈π → D∈π → IsLinResolvent C D R → Log F W (R::π)
| weak {W π C D} : Log F W π → C∈π → (∀a,LinClauseSat a C → LinClauseSat a D) →
    Log F ((C,D)::W) (D::π)

theorem hasLog {F : Set (LinClause V)} {π} (h : IsLinDerivation F π) : ∃W,Log F W π := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | ax _ ax ih => obtain ⟨W,ih⟩:=ih;exact ⟨W,.ax ih ax⟩
  | res _ c d r ih => obtain ⟨W,ih⟩:=ih;exact ⟨W,.res ih c d r⟩
  | weak _ c w ih => obtain ⟨W,ih⟩:=ih;exact ⟨_,.weak ih c w⟩

private def SatAll (R : Clause V) := ∀a,ClauseSat a R
private def Track (ρ : List (Clause V)) (R : Clause V) := SatAll R ∨ ∃T∈ρ,T⊆R
private theorem up {C D : Clause V} {a : V→Bool} (cd : C⊆D) :
    ClauseSat a C → ClauseSat a D := fun ⟨l,hl,hit⟩=>⟨l,cd hl,hit⟩

theorem compile {F : Set (Clause V)} {W π} (h : Log (linOfClause '' F) W π)
    (m : LinClause V→Clause V) (axes : ∀A∈F,m (linOfClause A)=A)
    (res : ∀C D R,IsLinResolvent C D R → ∀a,ClauseSat a (m C) → ClauseSat a (m D) → ClauseSat a (m R))
    (weakens : ∀p∈W,∀a,ClauseSat a (m p.1) → ClauseSat a (m p.2)) :
    ∃ρ, IsDerivation F ρ ∧ ρ.length+W.length≤π.length ∧ ∀A∈π,Track ρ (m A) := by
  classical
  induction h with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | @ax W π Q _ ax ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih weakens
    obtain ⟨P,fp,rfl⟩:=ax
    refine ⟨P::ρ,.ax der fp,by simp <;> omega,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl|old
    · exact Or.inr ⟨P,List.mem_cons_self,by rw [axes _ fp]⟩
    · rcases tr _ old with t|⟨T,mem,sub⟩
      · exact Or.inl t
      · exact Or.inr ⟨T,List.mem_cons_of_mem _ mem,sub⟩
  | @weak W π C D _ cm _ ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih (fun p hp=>weakens p (List.mem_cons_of_mem _ hp))
    refine ⟨ρ,der,by simp <;> omega,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with eq|old
    · subst A
      by_cases t : SatAll (m D)
      · exact Or.inl t
      have nt : ∃a,¬ClauseSat a (m D) := by simpa [SatAll] using t
      have w:=weakens (C,D) List.mem_cons_self
      rcases tr C cm with full|⟨T,tm,ts⟩
      · exact (t (fun a=>w a (full a))).elim
      · exact Or.inr ⟨T,tm,ordinaryWeak nt (fun a h=>w a (up ts h))⟩
    · exact tr _ old
  | @res W π C D R _ cm dm step ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih weakens
    have semantic:=res C D R step
    suffices work : ∃σ,IsDerivation F σ ∧ σ.length≤ρ.length+1 ∧
        (∀T∈ρ,T∈σ) ∧ Track σ (m R) by
      obtain ⟨σ,sd,sl,inc,src⟩:=work
      refine ⟨σ,sd,by simp <;> omega,?_⟩
      intro A hA
      rcases List.mem_cons.mp hA with rfl|old
      · exact src
      · rcases tr _ old with t|⟨T,mem,sub⟩
        · exact Or.inl t
        · exact Or.inr ⟨T,inc _ mem,sub⟩
    have keep (q : Track ρ (m R)) : ∃σ,IsDerivation F σ ∧ σ.length≤ρ.length+1 ∧
        (∀T∈ρ,T∈σ) ∧ Track σ (m R) := ⟨ρ,der,by omega,fun _ h=>h,q⟩
    by_cases t : SatAll (m R)
    · exact keep (Or.inl t)
    have nt : ∃a,¬ClauseSat a (m R) := by simpa [SatAll] using t
    rcases tr C cm with cfull|⟨A,am,asub⟩ <;> rcases tr D dm with dfull|⟨B,bm,bsub⟩
    · exact (t (fun a=>semantic a (cfull a) (dfull a))).elim
    · exact keep (Or.inr ⟨B,bm,ordinaryWeak nt (fun a h=>semantic a (cfull a) (up bsub h))⟩)
    · exact keep (Or.inr ⟨A,am,ordinaryWeak nt (fun a h=>semantic a (up asub h) (dfull a))⟩)
    · rcases ordinaryPair nt (fun a ha hb => semantic a (up asub ha) (up bsub hb)) with s|s|⟨T,sub,rr⟩
      · exact keep (Or.inr ⟨A,am,s⟩)
      · exact keep (Or.inr ⟨B,bm,s⟩)
      · have td : IsDerivation F (T::ρ) := by
          rcases rr with rr|rr
          · exact .res der am bm rr
          · exact .res der bm am rr
        exact ⟨T::ρ,td,by simp,fun a h=>List.mem_cons_of_mem _ h,Or.inr ⟨T,List.mem_cons_self,sub⟩⟩

end PEqualNP.Outside.L_pcx_119_compile
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

def exotic (q : LinEq V) : Prop := q.1.card≠1
abbrev extras (C : LinClause V) := C.filter (fun q=>q.1.card≠1)
def atoms (q : LinEq V) : Clause V := q.1.image (fun v=>(v,q.2))
def plainPart (C : LinClause V) : Clause V := (C.filter (fun q=>q.1.card=1)).biUnion atoms
def imageC (M : LinEq V→Clause V) (C : LinClause V) :=
  plainPart C ∪ (extras C).biUnion M
def Real (x : V→Bool) (C : LinClause V) : Prop := ∃q∈extras C,LinEqSat x q

theorem realParts (x : V→Bool) (C : LinClause V) :
    LinClauseSat x C ↔ ClauseSat x (plainPart C) ∨ Real x C := by
  have atom (q : LinEq V) (single : q.1.card=1) : LinEqSat x q ↔ ClauseSat x (atoms q) := by
    rcases q with ⟨s,b⟩
    obtain ⟨v,eq⟩:=Finset.card_eq_one.mp single
    change s={v} at eq
    subst s
    cases hx:x v <;> cases b <;> simp [atoms,LinEqSat,ClauseSat,Finset.filter_singleton,hx]
  constructor
  · rintro ⟨q,hq,on⟩
    by_cases one : q.1.card=1
    · obtain ⟨l,hl,hit⟩:=(atom q one).1 on
      exact Or.inl ⟨l,Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,one⟩,hl⟩,hit⟩
    · exact Or.inr ⟨q,Finset.mem_filter.mpr ⟨hq,one⟩,on⟩
  · rintro (⟨l,hl,lit⟩|⟨q,hq,on⟩)
    · obtain ⟨q,hq,ll⟩:=Finset.mem_biUnion.mp hl
      obtain ⟨mem,one⟩:=Finset.mem_filter.mp hq
      exact ⟨q,mem,(atom q one).2 ⟨l,ll,lit⟩⟩
    · exact ⟨q,(Finset.mem_filter.mp hq).1,on⟩

theorem imageParts (M : LinEq V→Clause V) (x : V→Bool) (C : LinClause V) :
    ClauseSat x (imageC M C) ↔ ClauseSat x (plainPart C) ∨ ∃q∈extras C,ClauseSat x (M q) := by
  unfold ClauseSat imageC
  simp only [Finset.mem_union,Finset.mem_biUnion]
  grind

theorem plainLift (C : Clause V) (M : LinEq V→Clause V) : imageC M (linOfClause C)=C := by
  ext l
  simp only [imageC,plainPart,extras,atoms,linOfClause,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_image,Finset.card_singleton]
  constructor
  · rintro (⟨q,⟨⟨l',hl,rfl⟩,_⟩,v,hh,rfl⟩|⟨q,⟨⟨l',hl,rfl⟩,hn⟩,_⟩)
    · have eq : v=l'.1 := Finset.mem_singleton.mp hh
      subst v
      exact hl
    · simp at hn
  · intro hl
    exact Or.inl ⟨({l.1},l.2),⟨⟨l,hl,rfl⟩,by simp⟩,l.1,by simp,rfl⟩

theorem imageEmpty (M : LinEq V→Clause V) : imageC M ∅=∅ := by
  simp [imageC,plainPart]

def DisjointSigns (M : LinEq V→Clause V) := ∀ (f : Finset V) x,
  ClauseSat x (M (f,false)) → ¬ClauseSat x (M (f,true))

def atomImage (M : LinEq V→Clause V) (q : LinEq V) :=
  if q.1.card=1 then atoms q else M q

theorem imageAtom (M : LinEq V→Clause V) (x : V→Bool) (C : LinClause V) :
    ClauseSat x (imageC M C) ↔ ∃q∈C,ClauseSat x (atomImage M q) := by
  rw [imageParts]
  unfold plainPart ClauseSat
  simp only [Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro (⟨l,⟨q,⟨m,one⟩,hl⟩,hit⟩|⟨q,⟨m,one⟩,l,hl,hit⟩)
    · exact ⟨q,m,l,by simpa [atomImage,one] using hl,hit⟩
    · exact ⟨q,m,l,by simpa [atomImage,one] using hl,hit⟩
  · rintro ⟨q,m,l,hl,hit⟩
    by_cases one:q.1.card=1
    · exact Or.inl ⟨l,⟨q,⟨m,one⟩,by simpa [atomImage,one] using hl⟩,hit⟩
    · exact Or.inr ⟨q,⟨m,one⟩,l,by simpa [atomImage,one] using hl,hit⟩

theorem validRes (M : LinEq V→Clause V) (ok : DisjointSigns M)
    (C D R : LinClause V) (hr : IsLinResolvent C D R) (x : V→Bool)
    (sc : ClauseSat x (imageC M C)) (sd : ClauseSat x (imageC M D)) :
    ClauseSat x (imageC M R) := by
  obtain ⟨f,lf,rf,rfl⟩:=hr
  obtain ⟨q,hq,on⟩:=(imageAtom M x C).1 sc
  obtain ⟨r,hr,on'⟩:=(imageAtom M x D).1 sd
  apply (imageAtom M x _).2
  by_cases eq:q=(f,false)
  · by_cases eq':r=(f,true)
    · subst q;subst r
      by_cases one : f.card=1
      · obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp one
        simp [atomImage,atoms,ClauseSat] at on on'
        grind
      · exact (ok f x (by simpa [atomImage,one] using on) (by simpa [atomImage,one] using on')).elim
    · exact ⟨r,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq',hr⟩),on'⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩),on⟩

def AllEarlier (W : List (LinClause V × LinClause V)) (C : LinClause V) :=
  ∀q∈extras C,∃a∈W,q∈extras a.2

inductive Ordered : List (LinClause V × LinClause V)→Prop where
| nil : Ordered []
| cons {P D W} : Ordered W → AllEarlier W P → Ordered ((P,D)::W)

theorem history {F : Set (Clause V)} {W π} (h : Log (linOfClause '' F) W π) :
    Ordered W ∧ ∀C∈π,AllEarlier W C := by
  induction h with
  | nil => exact ⟨.nil,by simp⟩
  | ax _ ax ih =>
    refine ⟨ih.1,?_⟩
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · obtain ⟨A,_,rfl⟩:=ax
      intro q hq
      obtain ⟨mem,non⟩:=Finset.mem_filter.mp hq
      obtain ⟨l,_,rfl⟩:=Finset.mem_image.mp mem
      simp at non
    · exact ih.2 _ old
  | res _ cm dm rr ih =>
    refine ⟨ih.1,?_⟩
    intro A ha
    rcases List.mem_cons.mp ha with rfl|old
    · obtain ⟨f,_,_,rfl⟩:=rr
      intro q hq
      obtain ⟨mem,non⟩:=Finset.mem_filter.mp hq
      rcases Finset.mem_union.mp mem with l|r
      · exact ih.2 _ cm q (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase l,non⟩)
      · exact ih.2 _ dm q (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase r,non⟩)
    · exact ih.2 _ old
  | weak _ cm _ ih =>
    refine ⟨.cons ih.1 (ih.2 _ cm),?_⟩
    intro A ha q hq
    rcases List.mem_cons.mp ha with rfl|old
    · exact ⟨_,List.mem_cons_self,hq⟩
    · obtain ⟨a,am,aq⟩:=ih.2 _ old q hq
      exact ⟨a,List.mem_cons_of_mem _ am,aq⟩

end PEqualNP.Outside.L_pcx_119_image

namespace PEqualNP.Outside.L_pcx_119_analysis
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def Exception (P A : Clause V) (x : V→Bool) := ClauseSat x P ∧ ¬ClauseSat x A

def flip (x : V→Bool) (v : V) (i : V) := if i=v then !(x i) else x i

theorem opposite {x : V→Bool} {f : Finset V} {v : V} (hv : v∈f) (b : Bool) :
    LinEqSat (flip x v) (f,b) ↔ ¬LinEqSat x (f,b) := by
  let S := (f.erase v).filter (fun i=>x i=true)
  have nv : v∉S := by simp [S]
  have h0 : f.filter (fun i=>x i=true) = (if x v then insert v S else S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S]
    · cases hx : x v <;> simp [hx,S,he]
  have h1 : f.filter (fun i=>flip x v i=true) = (if x v then S else insert v S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S,flip]
    · cases hx : x v <;> simp [hx,S,he,flip]
  unfold LinEqSat
  change (Odd (f.filter (fun i=>flip x v i=true)).card ↔ b=true) ↔
    ¬(Odd (f.filter (fun i=>x i=true)).card ↔ b=true)
  rw [h0,h1]
  cases xx : x v <;> cases b <;> simp [xx,Finset.card_insert_of_notMem nv,Nat.odd_iff] <;> omega

private theorem flippedValue {x y : V→Bool} {v : V} (ne : x v≠y v) : flip x v v=y v := by
  unfold flip
  cases hx:x v <;> cases hy:y v <;> simp_all

private theorem guard {A : Clause V} {x y : V→Bool} {v : V} (ne : x v≠y v)
    (hx : ¬ClauseSat x A) (hy : ¬ClauseSat y A) : ¬ClauseSat (flip x v) A := by
  rintro ⟨l,hl,lit⟩
  by_cases eq : l.1=v
  · have haveY : y l.1=l.2 := by rwa [eq,flippedValue ne,←eq] at lit
    exact hy ⟨l,hl,haveY⟩
  · exact hx ⟨l,hl,by simpa [flip,eq] using lit⟩

theorem exceptionCoordinate {P A : Clause V} {f : Finset V} {b : Bool}
    (side : ∀x,Exception P A x → LinEqSat x (f,b)) {v : V} (hv : v∈f)
    {x y : V→Bool} (hx : Exception P A x) (hy : Exception P A y) : x v=y v := by
  by_contra ne
  have failure {a d : V→Bool} (ha : Exception P A a) (hd : Exception P A d)
      (dif : a v≠d v) : ¬ClauseSat (flip a v) P := by
    intro wins
    exact ((opposite hv b).1 (side _ ⟨wins,guard dif ha.2 hd.2⟩)) (side _ ha)
  have fx := failure hx hy ne
  have fy := failure hy hx (Ne.symm ne)
  obtain ⟨l,hl,lit⟩ := hy.1
  have same : l.1=v := by
    by_contra nn
    exact fy ⟨l,hl,by simpa [flip,nn] using lit⟩
  exact fx ⟨l,hl,by rw [same,flippedValue ne,←same];exact lit⟩

def RawTest (t : (V→Bool)→Bool) :=
  (∃ b : Bool,t=fun _=>b) ∨ ∃(v : V)(b : Bool),t=fun x=>decide (x v=b)

theorem separator {P A Q B : Clause V} {f : Finset V}
    (left : ∀x,Exception P A x → LinEqSat x (f,false))
    (right : ∀x,Exception Q B x → LinEqSat x (f,true)) :
    ∃t : (V→Bool)→Bool, RawTest t ∧
      (∀x,Exception P A x → t x=false) ∧ ∀x,Exception Q B x → t x=true := by
  classical
  by_cases l : ∃x,Exception P A x
  · obtain ⟨a,ha⟩:=l
    by_cases r : ∃x,Exception Q B x
    · obtain ⟨d,hd⟩:=r
      have diff : ∃v∈f,a v≠d v := by
        by_contra! eq
        have fs : f.filter (fun i=>a i=true)=f.filter (fun i=>d i=true) := by
          ext i
          by_cases hi : i∈f
          · simp [hi,eq i hi]
          · simp [hi]
        have h0:=left a ha
        have h1:=right d hd
        unfold LinEqSat at h0 h1
        simp only [Bool.false_eq_true,iff_false,iff_true] at h0 h1
        exact h0 (fs ▸ h1)
      obtain ⟨v,hv,ne⟩:=diff
      refine ⟨fun x=>decide (x v=d v),Or.inr ⟨v,d v,rfl⟩,?_,?_⟩
      · intro x hx
        simp [exceptionCoordinate left hv hx ha,ne]
      · intro x hx
        simp [exceptionCoordinate right hv hx hd]
    · exact ⟨fun _=>false,Or.inl ⟨false,rfl⟩,fun _ _=>rfl,fun x hx=>False.elim (r ⟨x,hx⟩)⟩
  · exact ⟨fun _=>true,Or.inl ⟨true,rfl⟩,fun x hx=>False.elim (l ⟨x,hx⟩),fun _ _=>rfl⟩

end PEqualNP.Outside.L_pcx_119_analysis
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_analysis PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

def yesC (v : V) : Clause V := {(v,true),(v,false)}
private theorem topYes (v : V) (x : V→Bool) : ClauseSat x (yesC v) := by
  cases hx:x v
  · exact ⟨(v,false),by simp [yesC],hx⟩
  · exact ⟨(v,true),by simp [yesC],hx⟩

private theorem noEmpty (x : V→Bool) : ¬ClauseSat x (∅ : Clause V) := by simp [ClauseSat]
private theorem whenPlain {C : LinClause V} (k : extras C=∅) (x : V→Bool) :
    LinClauseSat x C ↔ ClauseSat x (plainPart C) := by simp [realParts,Real,k]
private theorem imagePlain {C : LinClause V} (k : extras C=∅) (M : LinEq V→Clause V) (x : V→Bool) :
    ClauseSat x (imageC M C) ↔ ClauseSat x (plainPart C) := by simp [imageParts,k]

private def compatible (s : Finset (LinEq V)) := ∀f,(f,false)∈s → (f,true)∉s
private def oppositeEq (d e : LinEq V) := d.1=e.1 ∧ d.2≠e.2
private def chosen (s : Finset (LinEq V)) (A : Clause V) (q : LinEq V) : Clause V :=
  if q∈s then A else ∅
private theorem chosenDisj {s : Finset (LinEq V)} (cs : compatible s) (A : Clause V) :
    DisjointSigns (chosen s A) := by
  intro f x hl hr
  by_cases l : (f,false)∈s
  · have r:=cs f l
    exact noEmpty x (by simpa [chosen,r] using hr)
  · exact noEmpty x (by simpa [chosen,l] using hl)
private theorem chosenGood (s : Finset (LinEq V)) (v : V) {q : LinEq V} {D : LinClause V}
    (hq : q∈s) (hd : q∈extras D) (x : V→Bool) : ClauseSat x (imageC (chosen s (yesC v)) D) := by
  apply (imageParts _ _ _).2
  exact Or.inr ⟨q,hd,by simpa [chosen,hq] using topYes v x⟩
private theorem oneCompatible (q : LinEq V) : compatible {q} := by
  intro f a b
  simp only [Finset.mem_singleton] at a b
  have := congrArg Prod.snd (a.trans b.symm)
  contradiction
private theorem pairCompatible {d e : LinEq V} (h : ¬oppositeEq d e) : compatible {d,e} := by
  intro f a b
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  rcases a with eq|eq <;> rcases b with eq'|eq'
  · have impossible := congrArg Prod.snd (eq.trans eq'.symm)
    contradiction
  · apply h
    rw [←eq,←eq']
    exact ⟨rfl,by intro k; cases k⟩
  · apply h
    rw [←eq,←eq']
    exact ⟨rfl,by intro k; cases k⟩
  · have impossible := congrArg Prod.snd (eq.trans eq'.symm)
    contradiction

abbrev RealWeak (P D : LinClause V) := ∀x,LinClauseSat x P → LinClauseSat x D
abbrev ImageWeak (M : LinEq V→Clause V) (P D : LinClause V) :=
  ∀x,ClauseSat x (imageC M P) → ClauseSat x (imageC M D)

private theorem binaryParity {f : Finset V} {b : Bool} (x : V→Bool) :
    ¬LinEqSat x (f,!b) ↔ LinEqSat x (f,b) := by cases b <;> simp [LinEqSat]

private theorem concrete (v0 : V) {t : (V→Bool)→Bool} (ht : RawTest t) :
    ∃G : Bool→Clause V,∀s x,ClauseSat x (G s) ↔ t x=s := by
  rcases ht with ⟨b,rfl⟩|⟨v,b,rfl⟩
  · refine ⟨fun s=>if b=s then yesC v0 else ∅,?_⟩
    intro s x
    by_cases h:b=s <;> simp [h,topYes,noEmpty]
  · refine ⟨fun s=>{(v,if s then b else !b)},?_⟩
    intro s x
    cases s <;> cases b <;> cases hv:x v <;> simp [ClauseSat,hv]

private theorem signedSep {P A Q B : Clause V} {f : Finset V} {b : Bool}
    (l : ∀x,Exception P A x → LinEqSat x (f,b))
    (r : ∀x,Exception Q B x → LinEqSat x (f,!b)) :
    ∃t,RawTest t ∧ (∀x,Exception P A x → t x=b) ∧ ∀x,Exception Q B x → t x= !b := by
  cases b
  · exact separator l r
  · obtain ⟨t,g,h0,h1⟩:=separator r l
    exact ⟨t,g,h1,h0⟩

private theorem singlePair (v0 : V) {P D Q E : LinClause V} {f : Finset V} {b : Bool}
    (p0 : extras P=∅) (ed : extras D={(f,b)}) (ee : extras E={(f,!b)})
    (qsub : extras Q ⊆ extras D) (pd : RealWeak P D) (qe : RealWeak Q E) :
    ∃M,DisjointSigns M ∧ ImageWeak M P D ∧ ImageWeak M Q E := by
  classical
  let B := if (f,b)∈extras Q then yesC v0 else plainPart Q
  have l (x : V→Bool) (hx : Exception (plainPart P) (plainPart D) x) : LinEqSat x (f,b) := by
    obtain h|h:=(realParts x D).1 (pd x ((whenPlain p0 x).2 hx.1))
    · exact (hx.2 h).elim
    · simpa [Real,ed] using h
  have r (x : V→Bool) (hx : Exception B (plainPart E) x) : LinEqSat x (f,!b) := by
    by_contra fail
    have old:LinClauseSat x Q := by
      apply (realParts _ _).2
      by_cases has : (f,b)∈extras Q
      · exact Or.inr ⟨_,has,(binaryParity x).1 fail⟩
      · exact Or.inl (by simpa [B,has] using hx.1)
    obtain yes|yes:=(realParts x E).1 (qe x old)
    · exact hx.2 yes
    · exact fail (by simpa [Real,ee] using yes)
  obtain ⟨t,ht,tl,tr⟩:=signedSep l r
  obtain ⟨G,gg⟩:=concrete v0 ht
  let M (q : LinEq V) : Clause V := if q.1=f then G q.2 else ∅
  have test (s : Bool) (x : V→Bool) : ClauseSat x (M (f,s)) ↔ t x=s := by simpa [M] using gg s x
  refine ⟨M,?_,?_,?_⟩
  · intro k x a c
    by_cases h:k=f
    · subst k
      have := ((test _ x).1 a).symm.trans ((test _ x).1 c)
      contradiction
    · exact noEmpty x (by simpa [M,h] using a)
  · intro x xp
    apply (imageParts _ _ _).2
    by_cases yes : ClauseSat x (plainPart D)
    · exact Or.inl yes
    · exact Or.inr ⟨(f,b),by simp [ed],(test b x).2 (tl x ⟨(imagePlain p0 M x).1 xp,yes⟩)⟩
  · intro x xq
    apply (imageParts _ _ _).2
    by_cases yes : ClauseSat x (plainPart E)
    · exact Or.inl yes
    · have active : ClauseSat x B := by
        by_cases has : (f,b)∈extras Q
        · simpa [B,has] using topYes v0 x
        · obtain old|⟨q,hq,_⟩:=(imageParts _ _ _).1 xq
          · simpa [B,has] using old
          · have eq : q=(f,b) := by simpa [ed] using qsub hq
            exact (has (eq ▸ hq)).elim
      exact Or.inr ⟨(f,!b),by simp [ee],(test _ _).2 (tr x ⟨active,yes⟩)⟩

theorem twoImages (v0 : V) {P D Q E : LinClause V} (p0 : extras P=∅)
    (qsub : extras Q⊆extras D) (pd : RealWeak P D) (qe : RealWeak Q E) :
    ∃M,DisjointSigns M ∧ ImageWeak M P D ∧ ImageWeak M Q E := by
  classical
  by_cases dnon : (extras D).Nonempty
  · obtain ⟨d,dd⟩:=dnon
    by_cases enon : (extras E).Nonempty
    · obtain ⟨e,ee⟩:=enon
      by_cases pair : ∃q∈extras D,∃r∈extras E,¬oppositeEq q r
      · obtain ⟨q,qd,r,re,ok⟩:=pair
        exact ⟨chosen {q,r} (yesC v0),chosenDisj (pairCompatible ok) _,
          fun x _=>chosenGood {q,r} v0 (by simp) qd x,
          fun x _=>chosenGood {q,r} v0 (by simp) re x⟩
      · push_neg at pair
        have op:=pair d dd e ee
        have oe : e=(d.1,!d.2) := by
          apply Prod.ext
          · exact op.1.symm
          change e.2= !d.2
          cases hd:d.2 <;> cases he:e.2 <;> simp_all [oppositeEq]
        have ds : extras D={d} := by
          ext q
          simp only [Finset.mem_singleton]
          constructor
          · intro hq
            have h:=pair q hq e ee
            apply Prod.ext (h.1.trans op.1.symm)
            cases h1:q.2 <;> cases h2:d.2 <;> cases h3:e.2 <;> simp_all [oppositeEq]
          · rintro rfl;exact dd
        have es : extras E={e} := by
          ext q
          simp only [Finset.mem_singleton]
          constructor
          · intro hq
            have h:=pair d dd q hq
            apply Prod.ext (h.1.symm.trans op.1)
            cases h1:q.2 <;> cases h2:d.2 <;> cases h3:e.2 <;> simp_all [oppositeEq]
          · rintro rfl;exact ee
        exact singlePair v0 p0 ds (es.trans (congrArg _ oe)) qsub pd qe
    · have ez:extras E=∅ := Finset.not_nonempty_iff_eq_empty.mp enon
      by_cases missing : ∃q∈extras D,q∉extras Q
      · obtain ⟨q,qd,qn⟩:=missing
        let M:=chosen {q} (yesC v0)
        refine ⟨M,chosenDisj (oneCompatible q) _,fun x _=>chosenGood {q} v0 (by simp) qd x,?_⟩
        intro x xq
        apply (imagePlain ez M x).2
        apply (whenPlain ez x).1
        apply qe x
        apply (realParts _ _).2
        rcases (imageParts _ _ _).1 xq with h|⟨i,iq,on⟩
        · exact Or.inl h
        · have ne:i≠q := fun eq=>qn (eq ▸ iq)
          exact (noEmpty x (by simpa [M,chosen,ne] using on)).elim
      · push_neg at missing
        have transfer (x : V→Bool) {q : LinEq V} (qd : q∈extras D) (on : LinEqSat x q) :
            ClauseSat x (plainPart E) :=
          (whenPlain ez x).1 (qe x ((realParts x Q).2 (Or.inr ⟨q,missing q qd,on⟩)))
        by_cases clean : compatible (extras D)
        · let M:=chosen (extras D) (plainPart E)
          refine ⟨M,chosenDisj clean _,?_,?_⟩
          · intro x xp
            apply (imageParts _ _ _).2
            rcases (realParts _ _).1 (pd x ((whenPlain p0 x).2 ((imagePlain p0 M x).1 xp))) with h|⟨q,dq,on⟩
            · exact Or.inl h
            · exact Or.inr ⟨q,dq,by simpa [M,chosen,dq] using transfer x dq on⟩
          · intro x xq
            apply (imagePlain ez M x).2
            obtain p|⟨q,iq,on⟩:=(imageParts _ _ _).1 xq
            · exact (whenPlain ez x).1 (qe x ((realParts x Q).2 (Or.inl p)))
            · simpa [M,chosen,qsub iq] using on
        · have clash : ∃f,(f,false)∈extras D ∧ (f,true)∈extras D := by
            unfold compatible at clean
            push_neg at clean
            exact clean
          obtain ⟨f,h0,h1⟩:=clash
          refine ⟨chosen {d} (yesC v0),chosenDisj (oneCompatible d) _,
            fun x _=>chosenGood {d} v0 (by simp) dd x,?_⟩
          intro x _
          apply (imagePlain ez _ x).2
          by_cases pos:LinEqSat x (f,true)
          · exact transfer x h1 pos
          · exact transfer x h0 ((binaryParity (b:=false) x).1 pos)
  · have dz : extras D=∅ := Finset.not_nonempty_iff_eq_empty.mp dnon
    have qz : extras Q=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h=>by simpa [dz] using qsub h)
    have first (M : LinEq V→Clause V) : ImageWeak M P D :=
      fun x h=>(imagePlain dz M x).2 ((whenPlain dz x).1 (pd x ((whenPlain p0 x).2 ((imagePlain p0 M x).1 h))))
    by_cases enon:(extras E).Nonempty
    · obtain ⟨e,ee⟩:=enon
      exact ⟨chosen {e} (yesC v0),chosenDisj (oneCompatible e) _,first _,
        fun x _=>chosenGood {e} v0 (by simp) ee x⟩
    · have ez : extras E=∅ := Finset.not_nonempty_iff_eq_empty.mp enon
      let M : LinEq V→Clause V := fun _=>∅
      exact ⟨M,fun _ x h=>False.elim (noEmpty x h),first M,
        fun x h=>(imagePlain ez M x).2 ((whenPlain ez x).1 (qe x ((whenPlain qz x).2 ((imagePlain qz M x).1 h))))⟩

end PEqualNP.Outside.L_pcx_119_image
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

private theorem realLog {F : Set (LinClause V)} {W π} (h : Log F W π) :
    ∀p∈W,RealWeak p.1 p.2 := by
  induction h with
  | nil => simp
  | ax _ _ ih => exact ih
  | res _ _ _ _ ih => exact ih
  | weak _ _ wk ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|old
    · exact wk
    · exact ih _ old

private theorem tailOrder {p : LinClause V × LinClause V} {W} (ok : Ordered (p::W)) :
    Ordered W ∧ AllEarlier W p.1 := by cases ok;constructor <;> assumption
private theorem noPrior {P : LinClause V} (h : AllEarlier [] P) : extras P=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  simpa using h q hq

theorem twoWeakRefutation (v0 : V) {F : Set (Clause V)} {W π}
    (h : Log (linOfClause '' F) W π) (few : W.length≤2) (empty : (∅ : LinClause V)∈π) :
    ∃ρ, IsRefutation F ρ ∧ ρ.length+W.length≤π.length := by
  classical
  have ordered := (history h).1
  have wk := realLog h
  have maps : ∃M : LinEq V→Clause V,DisjointSigns M ∧ ∀p∈W, ImageWeak M p.1 p.2 := by
    rcases W with _|⟨⟨Q,E⟩,W⟩
    · exact ⟨fun _=>∅,fun _ x h=>False.elim (by simpa [ClauseSat] using h),by simp⟩
    rcases W with _|⟨⟨P,D⟩,W⟩
    · have q0:=noPrior (tailOrder ordered).2
      have ee : extras (∅ : LinClause V)=∅ := by simp [extras]
      obtain ⟨M,ok,_,valid⟩:=twoImages v0 (P:=∅) (D:=∅) ee (by rw [q0,ee]) (fun _ a=>a) (wk (Q,E) (by simp))
      refine ⟨M,ok,?_⟩
      intro p hp
      have eq:p=(Q,E) := by simpa using hp
      exact eq ▸ valid
    have emptyW : W=[] := by
      have sz : W.length=0 := by
        change W.length+1+1≤2 at few
        omega
      exact List.length_eq_zero_iff.mp sz
    subst W
    have qprior := (tailOrder ordered).2
    have p0 := noPrior (tailOrder (tailOrder ordered).1).2
    have qd : extras Q⊆extras D := by
      intro q hq
      simpa using qprior q hq
    obtain ⟨M,ok,vp,vq⟩:=twoImages v0 p0 qd (wk (P,D) (by simp)) (wk (Q,E) (by simp))
    refine ⟨M,ok,?_⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact vq
    · exact vp
  obtain ⟨M,disj,weakens⟩:=maps
  obtain ⟨ρ,der,len,track⟩:=compile h (imageC M) (fun A _=>plainLift A M) (validRes M disj) weakens
  refine ⟨ρ,⟨der,?_⟩,len⟩
  have tr:=track ∅ empty
  rw [imageEmpty] at tr
  rcases tr with t|⟨C,mem,sub⟩
  · exact False.elim (by simpa [ClauseSat] using t (fun _=>false))
  · have eq : C=∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
    exact eq ▸ mem

end PEqualNP.Outside.L_pcx_119_image
namespace PEqualNP.Outside.PhpLiveLog
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

/-- Read precisely the live antecedents in their original chronological order.
Every emitted weakening records a different live unary entry. -/
theorem livePrefix {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (n : Nat) (nr : n ≤ r+1) :
    ∃ (W : List (LinClause V × LinClause V)) (L : List (LinClause V)) (charged : Finset Nat),
      Log F W L ∧ L.length ≤ n ∧ W.length = charged.card ∧
      (∀ j ∈ charged, j < n ∧ j ∈ WithArity P r 1) ∧
      ∀ j < n, j ∈ Live P r → C j ∈ L := by
  classical
  induction n with
  | zero => exact ⟨[],[],∅,.nil,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨W,L,S,log,len,paid,owned,haveLine⟩ := ih (by omega)
    have old (j : Nat) (hj : j ∈ S) : j<n+1 ∧ j ∈ WithArity P r 1 :=
      ⟨by have := (owned j hj).1; omega,(owned j hj).2⟩
    by_cases live : n ∈ Live P r
    · have out (j : Nat) (jn : j < n+1) (jl : j ∈ Live P r) : C j ∈ C n :: L := by
        by_cases eqn : j=n
        · simp [eqn]
        · exact List.mem_cons_of_mem _ (haveLine j (by omega) jl)
      have sz : (C n :: L).length ≤ n+1 := by simpa using Nat.succ_le_succ len
      rcases rules n (by omega) with ax | wk | res
      · exact ⟨W,C n::L,S,.ax log ax.2,sz,paid,old,out⟩
      · obtain ⟨j,jn,par,infer⟩ := wk
        have jlive := live_closed rules live (show Edge P n j by simp [Edge,par])
        have nj : n ∉ S := fun hm => (Nat.lt_irrefl n) (owned n hm).1
        have ownn : n ∈ WithArity P r 1 := Finset.mem_filter.mpr ⟨live,by simp [par]⟩
        refine ⟨(C j,C n)::W,C n::L,insert n S,.weak log (haveLine j jn jlive) infer,sz,?_,?_,out⟩
        · simp [nj,paid]
        · intro i hi
          rcases Finset.mem_insert.mp hi with eq | mem
          · subst i
            exact ⟨by omega,ownn⟩
          · exact old i mem
      · obtain ⟨j,jn,k,kn,par,infer⟩ := res
        have jl := live_closed rules live (show Edge P n j by simp [Edge,par])
        have kl := live_closed rules live (show Edge P n k by simp [Edge,par])
        exact ⟨W,C n::L,S,.res log (haveLine j jn jl) (haveLine k kn kl) infer,sz,paid,old,out⟩
    · refine ⟨W,L,S,log,by omega,paid,old,?_⟩
      intro j small jl
      have ne : j ≠ n := fun eq => live (eq ▸ jl)
      exact haveLine j (by omega) jl

theorem refutationLog {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (empty : C r = ∅) :
    ∃ W L, Log F W L ∧ (∅ : LinClause V) ∈ L ∧ L.length ≤ r+1 ∧ W.length ≤ (WithArity P r 1).card := by
  classical
  obtain ⟨W,L,S,log,len,paid,own,mem⟩ := livePrefix rules (r+1) le_rfl
  exact ⟨W,L,log,empty ▸ mem r (by omega) ((live_iff rules).2 .refl),len,
    paid.trans_le (Finset.card_le_card (fun i hi => (own i hi).2))⟩
end PEqualNP.Outside.PhpLiveLog
namespace PEqualNP.Outside.PhpLiveLog
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Strip
open PEqualNP.Outside.L_pcx_119_image
theorem threePaid {C : ClauseMap (Fin 4 × Fin 3)} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i)
    (useful : ∀ i ≤ r, ∃ a, FalseAt C a i) (root : ∀ a, FalseAt C a r)
    (short : r+1 ≤ 51) : 3 ≤ (WithArity P r 1).card := by
  by_contra! few
  have ss := strip_rules rules useful (fun _ h => php_pure h)
  obtain ⟨W,L,log,hasEmpty,price,bill⟩ := refutationLog ss (strip_false root)
  obtain ⟨ρ,refutes,bound⟩ := twoWeakRefutation ((0,0) : Fin 4 × Fin 3) log (by omega) hasEmpty
  exact PEqualNP.Outside.L_pcx_150 ⟨ρ,refutes,by omega⟩
end PEqualNP.Outside.PhpLiveLog
namespace PEqualNP.Outside.L_pcx_119_aux.Entry
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Occupancy

abbrev Board := Fin 64
def digit (x : Board) (j : Hole) : Row := ⟨(x.val / 4 ^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
def lift (p : Row → Row) (x : Board) : Point := fun j => p (digit x j)
def quad (a b c d : Board) : Prop := ∀ j : Hole,
  (digit a j = digit b j ∧ digit c j = digit d j) ∨
  (digit a j = digit c j ∧ digit b j = digit d j) ∨
  (digit a j = digit d j ∧ digit b j = digit c j)
instance (a b c d : Board) : Decidable (quad a b c d) := by unfold quad; infer_instance

theorem parity3 : ∀ (a b c d : Hole → Bool), (∀ j, (a j ^^ b j ^^ c j) = d j) →
    (oddBits a ^^ oddBits b ^^ oddBits c) = oddBits d := by decide +kernel

theorem testQuad (p : Row → Row) (f : Form) {a b c d : Board} (h : quad a b c d) :
    (test f (lift p a) ^^ test f (lift p b) ^^ test f (lift p c)) = test f (lift p d) := by
  simp only [test_bits]
  apply parity3
  intro j
  rcases h j with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · simp only [lift,x,y]
    exact (by decide : ∀ u v : Bool, (u ^^ u ^^ v) = v) _ _
  · simp only [lift,x,y]
    exact (by decide : ∀ u v : Bool, (u ^^ v ^^ u) = v) _ _
  · simp only [lift,x,y]
    exact (by decide : ∀ u v : Bool, (v ^^ u ^^ u) = v) _ _

def Closed (F : Point → Prop) : Prop := ∀ p a b c d, quad a b c d →
    F (lift p a) → F (lift p b) → F (lift p c) → F (lift p d)

theorem closedBad (D : LinClause V) : Closed (bad D) := by
  intro p a b c d h A B C
  rintro ⟨q,mem,sat⟩
  have ax : test q.1 (lift p a) ≠ q.2 := fun h => A ⟨q,mem,(eq_sat _ _).2 h⟩
  have bx : test q.1 (lift p b) ≠ q.2 := fun h => B ⟨q,mem,(eq_sat _ _).2 h⟩
  have cx : test q.1 (lift p c) ≠ q.2 := fun h => C ⟨q,mem,(eq_sat _ _).2 h⟩
  have dx := (eq_sat _ _).1 sat
  exact (by decide : ∀ a b c d s : Bool, a ≠ s → b ≠ s → c ≠ s → d = s → (a ^^ b ^^ c) ≠ d)
    _ _ _ _ _ ax bx cx dx (testQuad p q.1 h)

theorem closedMiss (r : Row) : Closed (misses r) := by
  intro p a b c d h A B C j
  change p (digit d j) ≠ r
  rcases h j with ⟨_,e⟩|⟨_,e⟩|⟨e,_⟩
  · simpa [lift,e] using C j
  · simpa [lift,e] using B j
  · simpa [lift,e] using A j

variable {C : Nat → LinClause V} {S : Finset Nat}

def observed (p : Program C S) (i : Nat) (h : Point) : Prop :=
  bad (C i) h ∧ ∃ r, p.next i (test (p.pivot i) h) = .inl r

theorem firstObserved (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) (h : Point) :
    ∃ i ∈ S, entry p i ∧ observed p i h := by
  classical
  obtain ⟨r,rm,hbad⟩ := full
  have ex : ∃ i, i ∈ S ∧ bad (C i) h := ⟨r,rm,hbad _⟩
  let i := Nat.find ex
  obtain ⟨hm,hi⟩ := Nat.find_spec ex
  have rt := p.route i hm h hi
  cases e : p.next i (test (p.pivot i) h) with
  | inl k => exact ⟨i,hm,⟨_,k,e⟩,hi,k,e⟩
  | inr k =>
    have lo := p.older i hm (test (p.pivot i) h)
    rw [e] at lo rt
    exact (Nat.find_min ex lo.2 ⟨lo.1,rt⟩).elim

theorem entryFlat (p : Program C S) {i : Nat} (hi : i ∈ S) (he : entry p i) :
    ∃ (F : Point → Prop) (a b : Row), Closed F ∧
      (∀ h, observed p i h → F h) ∧ (∀ h, F h → misses a h ∨ misses b h) := by
  by_cases both : ∀ s, ∃ k, p.next i s = .inl k
  · obtain ⟨a,ha⟩ := both false
    obtain ⟨b,hb⟩ := both true
    refine ⟨bad (C i),a,b,closedBad _,fun _ h => h.1,?_⟩
    intro h f
    have rt := p.route i hi h f
    cases z : test (p.pivot i) h
    · exact .inl (by simpa [z,ha,holds] using rt)
    · exact .inr (by simpa [z,hb,holds] using rt)
  · obtain ⟨s,a,ha⟩ := he
    refine ⟨misses a,a,a,closedMiss a,?_,fun _ h => .inl h⟩
    rintro h ⟨f,k,hk⟩
    have e : test (p.pivot i) h = s := by
      by_contra ne
      apply both
      intro b
      by_cases be : b = s
      · exact ⟨a,be ▸ ha⟩
      · have same : b = test (p.pivot i) h := (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ be ne
        exact ⟨k,same ▸ hk⟩
    simpa [e,ha,holds] using p.route i hi h f
end PEqualNP.Outside.L_pcx_119_aux.Entry
namespace PEqualNP.Outside.L_pcx_119_aux.Entry
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Occupancy
def rowDigit (m : Nat) (j : Nat) : Row := ⟨(m >>> (2*j)) % 4, Nat.mod_lt _ (by decide)⟩
def slotDigit (m : Nat) (j : Fin 3) : Fin 3 := ⟨((m >>> (2*j.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩
def seen (x : Board) (r : Row) : Prop := ∃ j, digit x j = r
instance (x : Board) (r : Row) : Decidable (seen x r) := by unfold seen; infer_instance
def named (a b : Row) : Fin 10 := ⟨(0x9863875265413210 >>> (4*(4*a.val+b.val))) % 16 % 10, Nat.mod_lt _ (by decide)⟩
def term (k : Fin 10) (b : Bool) : Row := rowDigit (0xfead95c840 >>> (4*k.val)) b.toNat
theorem names (a b : Row) : (term (named a b) false = a ∧ term (named a b) true = b) ∨
    (term (named a b) false = b ∧ term (named a b) true = a) := by revert a b; decide +kernel
def certData (a b c : Fin 10) : Nat := (0xc3604236142362424e142363424e242c6142963430e342c622436130364483664836548367483684896548967483694896824362303660c3c2304e8126c84836a30c6812e484836b4896a244e130365484e8304e4484e7484e6490e5484e9490e7490e824363303670c6c8304e73036c0c72830c694836d484ed30c6b244e2303683036a304e6127280c5a231268484eb13628490ea24c613096548c68310e548c694926830c6448c674926748c6624963309670ce48304e93036d304eb30c673096c48c6d0cf08250e3303693036b310e7304ed0d6283126730c6d310ec0d68824c62309683096a310e848c6b310ea30c6612f08136880cd820c3611236442366423654236742368429654296742369429680c3640c36e0c3c44236f423cf0c5ac4296f429cf423700cd8c24366123c40c3c1423c7423c5423c8429c7429c5423c9429c8243652436f243c70c4ef483720c5a74837148373424f324d8d24367243cf243c5303720c6cf0c72730973483d1426d324f0d24368125ac243c8125a7127270c5a3425ad4272d136291362b249652496f249c73037148973245ad0cc6f4897242c730cd8724967249cf249c530373303d12472d309720ce4f42e530cf072436924370243c9244f3246d30d62924c7324e530d6300d6892496812d8c249c842d8d42f0d0d62b12d8712f07136890cd830c36212366243c2124e8306c84236a12c6830e484236b4296a0c366303c4243c1483c7483c5483c8489c7489c5483c9489c8423c2423c10c3c0423c3426c1426c2429c342e41438c342e420c4e8303c7243c3303cc306c70c5a8483cd30e49486cd30e4b486c8303c5246c1486c7306c4486c6486c9498c5498c7498c82436a303c8246c2125a8306c60c722486cb31a4813c28498ca0cc68309c7249c3303cd306c9306cb309cc30e4748e4d0cd8848e48309c524e4148e49318c549a4848e4730e4449a4748e462436b303c9258c3306cd318c70dc2830e4d31a47318cc0dc882496a309c824e4248e4b318c8318ca12d8830e4613c880cf020c4e112365424e8124e4424e7424e6430e5424e9430e7430e80c3650c36f0c3c7244ef42372245a74237142373484f30cd8d244e8123c70c3c3123cc126c7245a8423cd12e49426cd12e4b0c4e4424ef0c3cc0c4ee425af0c5a4430ef424f0431af0d38c244e7243720c6c7245af0c72f245a5310f3138d3485b12568d244e6425a7425a8125a4425a50c5a1431a7425a9431a5431a8250e524371243cd250ef490f3251a70d26f43273490f20d387244e9243730ce49244f00d8d3245a9252730ce50256330cf09250e7304f3246cd251af305b1251a5310f2436330d62f0d687250e812d8d0ce4b1338c4368d251a81338712f09136870d3830c36312367246c8124e71236c2472812c694236d424ed12c6b0c3670c3cf0c3c512372246cf2472712973423d1486d30cf0d426c8123c50c6c1426c7126c4426c6426c9438c5438c7438c80c4e70c372246c70c5af2472f0c5a5130f3318d3425b10d68d0c36c426cf0c6c44272f0c6ce0c724426d0438cf4392f0db0c4272842727246c6125a5127240c721427294392743925439280cc690c973246c90d0f3246d0247290cc7025a5325c330cd892436d243d1258c5498d3258cf2592743a530da4f498d20db07244ed306d3258c7245b12592f2592543c33318d20dc2f0dc870cc6b12f0d258c81368d13b0c2592812d8913b0713c870db030c4e2123681236a124e630728245a213268424eb31628430ea0c368305ac0c3c8305a730727245a3485ad4872d316293162b0c36a123c80c6c2305a8126c624722426cb13a4831c28438ca0c4e6485a7485a8305a4485a5245a1491a7485a9491a5491a848728487270c6c6305a5307242472148729499274992549928425a2425a342722425a1427210c5a0431a34392343621436220d268305ad246cb311a730729251a3311ac4962d316270d388244eb3072d0da48305a931927259233162d3192c31c270db08496284962949c28311a531925256214962749c273162449626250ea4962b258ca311a831928256221338813b08316260d6820cc611296542c68130e542c694326812c6442c674326742c660c9650c96f0c9c712371429730c5ad24c6f4297248c7324d8724c68129c70c9c3123cd126c9126cb129cc12e4742e4d24d880d0e50c3710c3cd0d0ef430f30d1a72526f49273430f22538724c69249730c6c9250f30c6d00c72924c700da530dc3324d8925268125ad0c6cb131a7127290d1a3131ac4362d13627253880cc6442c6f0c9cc4326f42c700d1ac0cc6e42d8f4338f0cd8424c67249720ce473127313a532562d24d8f0cf0f48d9124d852526730c7324e4d250f213c330d6272538f30d910d68f2538524c6642d8742d884338742d894338812d8442d85433850cd810c9631296724e48124e91236d124eb12c671296c42c6d24f080c9670c9cf0c9c512373123d10c72d1297224e4f48e5324f0742e48129c50ce4142e49138c543a4842e4712e4443a4742e460c4e90c37324e490c4f0258d30c5a90d27324e500d63324f090c36d0c3d10d8c5438d30d8cf0d92749a5325a4f438d225b070c4eb1272d25a48125a9139270d9231362d1392c13c2725b080cc670c97224e471327331a530d62d0cd8f24f0f42d910cd850c96c42e4f0ce4442e5043a4f0d92c42f0f0ce4e43b0f0cf0424c6d30e5325a4713633258d20dc2724d9125b0f0dc8f25b0542f0842f0724e4642f0943b0743b0812d8512f0443b050cf010d0e3123691236b130e7124ed256281326712c6d130ec256880c3690c3700c3c90c4f30c6d3256290cc730ce5325630256890c36b123c90d8c3126cd138c725c2812e4d13a47138cc25c880d0e7124f30c6cd0d1af125b10d1a5130f2496332562f256870c4ed126d30d8c70c5b10d92f0d92549c33138d225c2f25c87436284362943c28131a5139250d6214362743c2713624436260d26712c730ce4d0d0f231c33256270d38f12d912568f0d3850cc6d12e530da47316330d8d225c270cd910db0f25c8f0db050d0ec436300d8cc4362f43c2f0d6244368f43c8f0d62e0d684436884368943c884368743c87256261338513b05136840d6810cc62129681296a130e842c6b130ea12c6630f083168824d820c96830d8c0c9c848d8d48f0d2562b30d8730f073168924d830c96a129c80ce4242e4b138c8138ca30d8812e4631c8824f020d0e830d8d24e4b3138c4968d0d1a83138730f09316872538324c6b30f0d0d8c83168d31b0c0d92830d8931b0731c8725b030d0ea4362b0d8ca131a8139280d6223138831b0813626256820cc6648d8748d884938748d894938830d8448d854938524d8148f0848f070ce4648f0949b0749b0830d8530f0449b0524f01496884968949c884968749c870d6263138531b05316842568142d8242d8342f024338343b034368242d8142f01436810cd80 >>> (20*(100*a.val+10*b.val+c.val))) % 1048576
def shCode (z : Nat) : Nat := (0xd84984c84e44844444d90990e50a50e40a40940540840440900500400000 >>> (12*z)) % 4096
def pairRow (s : Nat) (i : Fin 3) (b : Bool) : Row := rowDigit s (2*i.val+b.toNat)
def sel {α : Type} (a b c : α) (i : Fin 3) : α := if i.val=0 then a else if i.val=1 then b else c
def action (d : Nat) (r : Row) : Row := rowDigit (d >>> 5) r.val
def order (d : Nat) (k : Fin 3) : Fin 3 := slotDigit (d >>> 13) k
def normalized (a b c : Fin 10) : Prop :=
  let d := certData a b c
  let z := d % 32
  z < 20 ∧ (∀ i : Fin 3, ∃ k : Fin 3, order d k = i) ∧
  ∀ k : Fin 3,
    let m := sel a b c (order d k)
    let r := action d (pairRow (shCode z) k false)
    let s := action d (pairRow (shCode z) k true)
    (r = term m false ∧ s = term m true) ∨ (r = term m true ∧ s = term m false)
instance (a b c : Fin 10) : Decidable (normalized a b c) := by unfold normalized; infer_instance
theorem canonical : ∀ a b c : Fin 10, normalized a b c := by decide +kernel

def Fits (s : Nat) (P : Fin 3 → Board → Prop) : Prop :=
  (∀ x, P 0 x ∨ P 1 x ∨ P 2 x) ∧
  (∀ i a b c d, quad a b c d → P i a → P i b → P i c → P i d) ∧
  (∀ i x, seen x (pairRow s i false) → seen x (pairRow s i true) → ¬ P i x)
private theorem no0 (P : Fin 3 → Board → Prop) (fits : Fits 0 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n12 : ¬ P 0 11 := by
    intro hh
    exact off 0 11 (by decide +kernel) (by decide +kernel) hh
  have n76 : ¬ P 1 11 := by
    intro hh
    exact off 1 11 (by decide +kernel) (by decide +kernel) hh
  have n140 : ¬ P 2 11 := by
    intro hh
    exact off 2 11 (by decide +kernel) (by decide +kernel) hh
  exact (cov 11).elim n12 (fun h => h.elim n76 n140)
private theorem no1 (P : Fin 3 → Board → Prop) (fits : Fits 1024 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n8 : ¬ P 0 7 := by
    intro hh
    exact off 0 7 (by decide +kernel) (by decide +kernel) hh
  have n72 : ¬ P 1 7 := by
    intro hh
    exact off 1 7 (by decide +kernel) (by decide +kernel) hh
  have n136 : ¬ P 2 7 := by
    intro hh
    exact off 2 7 (by decide +kernel) (by decide +kernel) hh
  exact (cov 7).elim n8 (fun h => h.elim n72 n136)
private theorem no2 (P : Fin 3 → Board → Prop) (fits : Fits 1280 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n8 : ¬ P 0 7 := by
    intro hh
    exact off 0 7 (by decide +kernel) (by decide +kernel) hh
  have n72 : ¬ P 1 7 := by
    intro hh
    exact off 1 7 (by decide +kernel) (by decide +kernel) hh
  have n136 : ¬ P 2 7 := by
    intro hh
    exact off 2 7 (by decide +kernel) (by decide +kernel) hh
  exact (cov 7).elim n8 (fun h => h.elim n72 n136)
private theorem no3 (P : Fin 3 → Board → Prop) (fits : Fits 2304 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no4 (P : Fin 3 → Board → Prop) (fits : Fits 1088 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n8 : ¬ P 0 7 := by
    intro hh
    exact off 0 7 (by decide +kernel) (by decide +kernel) hh
  have n72 : ¬ P 1 7 := by
    intro hh
    exact off 1 7 (by decide +kernel) (by decide +kernel) hh
  have n136 : ¬ P 2 7 := by
    intro hh
    exact off 2 7 (by decide +kernel) (by decide +kernel) hh
  exact (cov 7).elim n8 (fun h => h.elim n72 n136)
private theorem no5 (P : Fin 3 → Board → Prop) (fits : Fits 2112 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no6 (P : Fin 3 → Board → Prop) (fits : Fits 1344 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n8 : ¬ P 0 7 := by
    intro hh
    exact off 0 7 (by decide +kernel) (by decide +kernel) hh
  have n72 : ¬ P 1 7 := by
    intro hh
    exact off 1 7 (by decide +kernel) (by decide +kernel) hh
  have n136 : ¬ P 2 7 := by
    intro hh
    exact off 2 7 (by decide +kernel) (by decide +kernel) hh
  exact (cov 7).elim n8 (fun h => h.elim n72 n136)
private theorem no7 (P : Fin 3 → Board → Prop) (fits : Fits 2368 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no8 (P : Fin 3 → Board → Prop) (fits : Fits 2624 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no9 (P : Fin 3 → Board → Prop) (fits : Fits 3648 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n2 : ¬ P 0 1 := by
    intro hh
    exact off 0 1 (by decide +kernel) (by decide +kernel) hh
  have n66 : ¬ P 1 1 := by
    intro hh
    exact off 1 1 (by decide +kernel) (by decide +kernel) hh
  have a130 : P 2 1 := by
    by_contra hh
    exact (cov 1).elim n2 (fun h => h.elim n66 hh)
  have n5 : ¬ P 0 4 := by
    intro hh
    exact off 0 4 (by decide +kernel) (by decide +kernel) hh
  have n69 : ¬ P 1 4 := by
    intro hh
    exact off 1 4 (by decide +kernel) (by decide +kernel) hh
  have a133 : P 2 4 := by
    by_contra hh
    exact (cov 4).elim n5 (fun h => h.elim n69 hh)
  have n6 : ¬ P 0 5 := by
    intro hh
    exact off 0 5 (by decide +kernel) (by decide +kernel) hh
  have n70 : ¬ P 1 5 := by
    intro hh
    exact off 1 5 (by decide +kernel) (by decide +kernel) hh
  have a134 : P 2 5 := by
    by_contra hh
    exact (cov 5).elim n6 (fun h => h.elim n70 hh)
  have a129 : P 2 0 := by
    by_contra hh
    exact hh (tri 2 1 4 5 0 (by decide +kernel) a130 a133 a134)
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have a135 : P 2 6 := by
    by_contra hh
    exact (cov 6).elim n7 (fun h => h.elim n71 hh)
  have a131 : P 2 2 := by
    by_contra hh
    exact hh (tri 2 0 4 6 2 (by decide +kernel) a129 a133 a135)
  have n14 : ¬ P 0 13 := by
    intro hh
    exact off 0 13 (by decide +kernel) (by decide +kernel) hh
  have n78 : ¬ P 1 13 := by
    intro hh
    exact off 1 13 (by decide +kernel) (by decide +kernel) hh
  have a142 : P 2 13 := by
    by_contra hh
    exact (cov 13).elim n14 (fun h => h.elim n78 hh)
  have a141 : P 2 12 := by
    by_contra hh
    exact hh (tri 2 0 1 13 12 (by decide +kernel) a129 a130 a142)
  have n143 : ¬ P 2 14 := by
    intro hh
    exact off 2 14 (by decide +kernel) (by decide +kernel) hh
  exact n143 (tri 2 0 2 12 14 (by decide +kernel) a129 a131 a141)
private theorem no10 (P : Fin 3 → Board → Prop) (fits : Fits 2640 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no11 (P : Fin 3 → Board → Prop) (fits : Fits 3664 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n2 : ¬ P 0 1 := by
    intro hh
    exact off 0 1 (by decide +kernel) (by decide +kernel) hh
  have n66 : ¬ P 1 1 := by
    intro hh
    exact off 1 1 (by decide +kernel) (by decide +kernel) hh
  have a130 : P 2 1 := by
    by_contra hh
    exact (cov 1).elim n2 (fun h => h.elim n66 hh)
  have n5 : ¬ P 0 4 := by
    intro hh
    exact off 0 4 (by decide +kernel) (by decide +kernel) hh
  have n69 : ¬ P 1 4 := by
    intro hh
    exact off 1 4 (by decide +kernel) (by decide +kernel) hh
  have a133 : P 2 4 := by
    by_contra hh
    exact (cov 4).elim n5 (fun h => h.elim n69 hh)
  have n6 : ¬ P 0 5 := by
    intro hh
    exact off 0 5 (by decide +kernel) (by decide +kernel) hh
  have n70 : ¬ P 1 5 := by
    intro hh
    exact off 1 5 (by decide +kernel) (by decide +kernel) hh
  have a134 : P 2 5 := by
    by_contra hh
    exact (cov 5).elim n6 (fun h => h.elim n70 hh)
  have a129 : P 2 0 := by
    by_contra hh
    exact hh (tri 2 1 4 5 0 (by decide +kernel) a130 a133 a134)
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have a135 : P 2 6 := by
    by_contra hh
    exact (cov 6).elim n7 (fun h => h.elim n71 hh)
  have a131 : P 2 2 := by
    by_contra hh
    exact hh (tri 2 0 4 6 2 (by decide +kernel) a129 a133 a135)
  have n14 : ¬ P 0 13 := by
    intro hh
    exact off 0 13 (by decide +kernel) (by decide +kernel) hh
  have n78 : ¬ P 1 13 := by
    intro hh
    exact off 1 13 (by decide +kernel) (by decide +kernel) hh
  have a142 : P 2 13 := by
    by_contra hh
    exact (cov 13).elim n14 (fun h => h.elim n78 hh)
  have a141 : P 2 12 := by
    by_contra hh
    exact hh (tri 2 0 1 13 12 (by decide +kernel) a129 a130 a142)
  have n143 : ¬ P 2 14 := by
    intro hh
    exact off 2 14 (by decide +kernel) (by decide +kernel) hh
  exact n143 (tri 2 0 2 12 14 (by decide +kernel) a129 a131 a141)
private theorem no12 (P : Fin 3 → Board → Prop) (fits : Fits 2448 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no13 (P : Fin 3 → Board → Prop) (fits : Fits 3472 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n12 : ¬ P 0 11 := by
    intro hh
    exact off 0 11 (by decide +kernel) (by decide +kernel) hh
  have n4 : ¬ P 0 3 := by
    intro hh
    exact off 0 3 (by decide +kernel) (by decide +kernel) hh
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have a135 : P 2 6 := by
    by_contra hh
    exact (cov 6).elim n7 (fun h => h.elim n71 hh)
  have n19 : ¬ P 0 18 := by
    intro hh
    exact off 0 18 (by decide +kernel) (by decide +kernel) hh
  have n83 : ¬ P 1 18 := by
    intro hh
    exact off 1 18 (by decide +kernel) (by decide +kernel) hh
  have a147 : P 2 18 := by
    by_contra hh
    exact (cov 18).elim n19 (fun h => h.elim n83 hh)
  have n152 : ¬ P 2 23 := by
    intro hh
    exact off 2 23 (by decide +kernel) (by decide +kernel) hh
  have n132 : ¬ P 2 3 := by
    intro hh
    exact n152 (tri 2 3 6 18 23 (by decide +kernel) hh a135 a147)
  have a68 : P 1 3 := by
    by_contra hh
    exact (cov 3).elim n4 (fun h => h.elim hh n132)
  have n20 : ¬ P 0 19 := by
    intro hh
    exact off 0 19 (by decide +kernel) (by decide +kernel) hh
  have n148 : ¬ P 2 19 := by
    intro hh
    exact off 2 19 (by decide +kernel) (by decide +kernel) hh
  have a84 : P 1 19 := by
    by_contra hh
    exact (cov 19).elim n20 (fun h => h.elim hh n148)
  have n92 : ¬ P 1 27 := by
    intro hh
    exact off 1 27 (by decide +kernel) (by decide +kernel) hh
  have n76 : ¬ P 1 11 := by
    intro hh
    exact n92 (tri 1 3 11 19 27 (by decide +kernel) a68 hh a84)
  have n3 : ¬ P 0 2 := by
    intro hh
    exact off 0 2 (by decide +kernel) (by decide +kernel) hh
  have n8 : ¬ P 0 7 := by
    intro hh
    exact off 0 7 (by decide +kernel) (by decide +kernel) hh
  have n136 : ¬ P 2 7 := by
    intro hh
    exact off 2 7 (by decide +kernel) (by decide +kernel) hh
  have a72 : P 1 7 := by
    by_contra hh
    exact (cov 7).elim n8 (fun h => h.elim hh n136)
  have n87 : ¬ P 1 22 := by
    intro hh
    exact off 1 22 (by decide +kernel) (by decide +kernel) hh
  have n67 : ¬ P 1 2 := by
    intro hh
    exact n87 (tri 1 2 7 19 22 (by decide +kernel) hh a72 a84)
  have a131 : P 2 2 := by
    by_contra hh
    exact (cov 2).elim n3 (fun h => h.elim n67 hh)
  have n156 : ¬ P 2 27 := by
    intro hh
    exact off 2 27 (by decide +kernel) (by decide +kernel) hh
  have n140 : ¬ P 2 11 := by
    intro hh
    exact n156 (tri 2 2 11 18 27 (by decide +kernel) a131 hh a147)
  exact (cov 11).elim n12 (fun h => h.elim n76 n140)
private theorem no14 (P : Fin 3 → Board → Prop) (fits : Fits 1092 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n8 : ¬ P 0 7 := by
    intro hh
    exact off 0 7 (by decide +kernel) (by decide +kernel) hh
  have n72 : ¬ P 1 7 := by
    intro hh
    exact off 1 7 (by decide +kernel) (by decide +kernel) hh
  have n136 : ¬ P 2 7 := by
    intro hh
    exact off 2 7 (by decide +kernel) (by decide +kernel) hh
  exact (cov 7).elim n8 (fun h => h.elim n72 n136)
private theorem no15 (P : Fin 3 → Board → Prop) (fits : Fits 2116 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no16 (P : Fin 3 → Board → Prop) (fits : Fits 3652 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n2 : ¬ P 0 1 := by
    intro hh
    exact off 0 1 (by decide +kernel) (by decide +kernel) hh
  have n66 : ¬ P 1 1 := by
    intro hh
    exact off 1 1 (by decide +kernel) (by decide +kernel) hh
  have a130 : P 2 1 := by
    by_contra hh
    exact (cov 1).elim n2 (fun h => h.elim n66 hh)
  have n5 : ¬ P 0 4 := by
    intro hh
    exact off 0 4 (by decide +kernel) (by decide +kernel) hh
  have n69 : ¬ P 1 4 := by
    intro hh
    exact off 1 4 (by decide +kernel) (by decide +kernel) hh
  have a133 : P 2 4 := by
    by_contra hh
    exact (cov 4).elim n5 (fun h => h.elim n69 hh)
  have n6 : ¬ P 0 5 := by
    intro hh
    exact off 0 5 (by decide +kernel) (by decide +kernel) hh
  have n70 : ¬ P 1 5 := by
    intro hh
    exact off 1 5 (by decide +kernel) (by decide +kernel) hh
  have a134 : P 2 5 := by
    by_contra hh
    exact (cov 5).elim n6 (fun h => h.elim n70 hh)
  have a129 : P 2 0 := by
    by_contra hh
    exact hh (tri 2 1 4 5 0 (by decide +kernel) a130 a133 a134)
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have a135 : P 2 6 := by
    by_contra hh
    exact (cov 6).elim n7 (fun h => h.elim n71 hh)
  have a131 : P 2 2 := by
    by_contra hh
    exact hh (tri 2 0 4 6 2 (by decide +kernel) a129 a133 a135)
  have n14 : ¬ P 0 13 := by
    intro hh
    exact off 0 13 (by decide +kernel) (by decide +kernel) hh
  have n78 : ¬ P 1 13 := by
    intro hh
    exact off 1 13 (by decide +kernel) (by decide +kernel) hh
  have a142 : P 2 13 := by
    by_contra hh
    exact (cov 13).elim n14 (fun h => h.elim n78 hh)
  have a141 : P 2 12 := by
    by_contra hh
    exact hh (tri 2 0 1 13 12 (by decide +kernel) a129 a130 a142)
  have n143 : ¬ P 2 14 := by
    intro hh
    exact off 2 14 (by decide +kernel) (by decide +kernel) hh
  exact n143 (tri 2 0 2 12 14 (by decide +kernel) a129 a131 a141)
private theorem no17 (P : Fin 3 → Board → Prop) (fits : Fits 3204 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  by_cases a81 : P 1 16
  ·
    have n8 : ¬ P 0 7 := by
      intro hh
      exact off 0 7 (by decide +kernel) (by decide +kernel) hh
    have n136 : ¬ P 2 7 := by
      intro hh
      exact off 2 7 (by decide +kernel) (by decide +kernel) hh
    have a72 : P 1 7 := by
      by_contra hh
      exact (cov 7).elim n8 (fun h => h.elim hh n136)
    have n20 : ¬ P 0 19 := by
      intro hh
      exact off 0 19 (by decide +kernel) (by decide +kernel) hh
    have n148 : ¬ P 2 19 := by
      intro hh
      exact off 2 19 (by decide +kernel) (by decide +kernel) hh
    have a84 : P 1 19 := by
      by_contra hh
      exact (cov 19).elim n20 (fun h => h.elim hh n148)
    have a69 : P 1 4 := by
      by_contra hh
      exact hh (tri 1 7 16 19 4 (by decide +kernel) a72 a81 a84)
    have n79 : ¬ P 1 14 := by
      intro hh
      exact off 1 14 (by decide +kernel) (by decide +kernel) hh
    have n143 : ¬ P 2 14 := by
      intro hh
      exact off 2 14 (by decide +kernel) (by decide +kernel) hh
    have a15 : P 0 14 := by
      by_contra hh
      exact (cov 14).elim hh (fun h => h.elim n79 n143)
    have n67 : ¬ P 1 2 := by
      intro hh
      exact off 1 2 (by decide +kernel) (by decide +kernel) hh
    have n87 : ¬ P 1 22 := by
      intro hh
      exact n67 (tri 1 7 19 22 2 (by decide +kernel) a72 a84 hh)
    have n7 : ¬ P 0 6 := by
      intro hh
      exact off 0 6 (by decide +kernel) (by decide +kernel) hh
    have n71 : ¬ P 1 6 := by
      intro hh
      exact off 1 6 (by decide +kernel) (by decide +kernel) hh
    have a135 : P 2 6 := by
      by_contra hh
      exact (cov 6).elim n7 (fun h => h.elim n71 hh)
    have n19 : ¬ P 0 18 := by
      intro hh
      exact off 0 18 (by decide +kernel) (by decide +kernel) hh
    have n83 : ¬ P 1 18 := by
      intro hh
      exact off 1 18 (by decide +kernel) (by decide +kernel) hh
    have a147 : P 2 18 := by
      by_contra hh
      exact (cov 18).elim n19 (fun h => h.elim n83 hh)
    have n76 : ¬ P 1 11 := by
      intro hh
      exact off 1 11 (by decide +kernel) (by decide +kernel) hh
    have n140 : ¬ P 2 11 := by
      intro hh
      exact off 2 11 (by decide +kernel) (by decide +kernel) hh
    have a12 : P 0 11 := by
      by_contra hh
      exact (cov 11).elim hh (fun h => h.elim n76 n140)
    have n100 : ¬ P 1 35 := by
      intro hh
      exact off 1 35 (by decide +kernel) (by decide +kernel) hh
    have n164 : ¬ P 2 35 := by
      intro hh
      exact off 2 35 (by decide +kernel) (by decide +kernel) hh
    have a36 : P 0 35 := by
      by_contra hh
      exact (cov 35).elim hh (fun h => h.elim n100 n164)
    have n105 : ¬ P 1 40 := by
      intro hh
      exact off 1 40 (by decide +kernel) (by decide +kernel) hh
    have n108 : ¬ P 1 43 := by
      intro hh
      exact n105 (tri 1 4 7 43 40 (by decide +kernel) a69 a72 hh)
    have n10 : ¬ P 0 9 := by
      intro hh
      exact off 0 9 (by decide +kernel) (by decide +kernel) hh
    have n74 : ¬ P 1 9 := by
      intro hh
      exact off 1 9 (by decide +kernel) (by decide +kernel) hh
    have a138 : P 2 9 := by
      by_contra hh
      exact (cov 9).elim n10 (fun h => h.elim n74 hh)
    have n34 : ¬ P 0 33 := by
      intro hh
      exact off 0 33 (by decide +kernel) (by decide +kernel) hh
    have n98 : ¬ P 1 33 := by
      intro hh
      exact off 1 33 (by decide +kernel) (by decide +kernel) hh
    have a162 : P 2 33 := by
      by_contra hh
      exact (cov 33).elim n34 (fun h => h.elim n98 hh)
    have n132 : ¬ P 2 3 := by
      intro hh
      exact off 2 3 (by decide +kernel) (by decide +kernel) hh
    have n172 : ¬ P 2 43 := by
      intro hh
      exact n132 (tri 2 9 33 43 3 (by decide +kernel) a138 a162 hh)
    have a44 : P 0 43 := by
      by_contra hh
      exact (cov 43).elim hh (fun h => h.elim n108 n172)
    have a4 : P 0 3 := by
      by_contra hh
      exact hh (tri 0 11 35 43 3 (by decide +kernel) a12 a36 a44)
    have n40 : ¬ P 0 39 := by
      intro hh
      exact n8 (tri 0 3 35 39 7 (by decide +kernel) a4 a36 hh)
    have n101 : ¬ P 1 36 := by
      intro hh
      exact off 1 36 (by decide +kernel) (by decide +kernel) hh
    have n104 : ¬ P 1 39 := by
      intro hh
      exact n101 (tri 1 4 7 39 36 (by decide +kernel) a69 a72 hh)
    have a168 : P 2 39 := by
      by_contra hh
      exact (cov 39).elim n40 (fun h => h.elim n104 hh)
    have n131 : ¬ P 2 2 := by
      intro hh
      exact n164 (tri 2 2 6 39 35 (by decide +kernel) hh a135 a168)
    have n151 : ¬ P 2 22 := by
      intro hh
      exact n131 (tri 2 6 18 22 2 (by decide +kernel) a135 a147 hh)
    have a23 : P 0 22 := by
      by_contra hh
      exact (cov 22).elim hh (fun h => h.elim n87 n151)
    have n21 : ¬ P 0 20 := by
      intro hh
      exact off 0 20 (by decide +kernel) (by decide +kernel) hh
    have n13 : ¬ P 0 12 := by
      intro hh
      exact n21 (tri 0 12 14 22 20 (by decide +kernel) hh a15 a23)
    have n141 : ¬ P 2 12 := by
      intro hh
      exact off 2 12 (by decide +kernel) (by decide +kernel) hh
    have a77 : P 1 12 := by
      by_contra hh
      exact (cov 12).elim n13 (fun h => h.elim hh n141)
    have n29 : ¬ P 0 28 := by
      intro hh
      exact off 0 28 (by decide +kernel) (by decide +kernel) hh
    have n157 : ¬ P 2 28 := by
      intro hh
      exact off 2 28 (by decide +kernel) (by decide +kernel) hh
    have a93 : P 1 28 := by
      by_contra hh
      exact (cov 28).elim n29 (fun h => h.elim hh n157)
    have n115 : ¬ P 1 50 := by
      intro hh
      exact off 1 50 (by decide +kernel) (by decide +kernel) hh
    have n179 : ¬ P 2 50 := by
      intro hh
      exact off 2 50 (by decide +kernel) (by decide +kernel) hh
    have a51 : P 0 50 := by
      by_contra hh
      exact (cov 50).elim hh (fun h => h.elim n115 n179)
    have n49 : ¬ P 0 48 := by
      intro hh
      exact n13 (tri 0 14 48 50 12 (by decide +kernel) a15 hh a51)
    have n177 : ¬ P 2 48 := by
      intro hh
      exact off 2 48 (by decide +kernel) (by decide +kernel) hh
    have a113 : P 1 48 := by
      by_contra hh
      exact (cov 48).elim n49 (fun h => h.elim hh n177)
    have n121 : ¬ P 1 56 := by
      intro hh
      exact off 1 56 (by decide +kernel) (by decide +kernel) hh
    have n185 : ¬ P 2 56 := by
      intro hh
      exact off 2 56 (by decide +kernel) (by decide +kernel) hh
    have a57 : P 0 56 := by
      by_contra hh
      exact (cov 56).elim hh (fun h => h.elim n121 n185)
    have n59 : ¬ P 0 58 := by
      intro hh
      exact n13 (tri 0 14 56 58 12 (by decide +kernel) a15 a57 hh)
    have n25 : ¬ P 0 24 := by
      intro hh
      exact off 0 24 (by decide +kernel) (by decide +kernel) hh
    have n89 : ¬ P 1 24 := by
      intro hh
      exact off 1 24 (by decide +kernel) (by decide +kernel) hh
    have a153 : P 2 24 := by
      by_contra hh
      exact (cov 24).elim n25 (fun h => h.elim n89 hh)
    have n187 : ¬ P 2 58 := by
      intro hh
      exact n177 (tri 2 18 24 58 48 (by decide +kernel) a147 a153 hh)
    have a123 : P 1 58 := by
      by_contra hh
      exact (cov 58).elim n59 (fun h => h.elim hh n187)
    have n75 : ¬ P 1 10 := by
      intro hh
      exact off 1 10 (by decide +kernel) (by decide +kernel) hh
    have n65 : ¬ P 1 0 := by
      intro hh
      exact n75 (tri 1 0 48 58 10 (by decide +kernel) hh a113 a123)
    have n80 : ¬ P 1 15 := by
      intro hh
      exact n65 (tri 1 15 19 28 0 (by decide +kernel) hh a84 a93)
    exact n80 (tri 1 4 7 12 15 (by decide +kernel) a69 a72 a77)
  ·
    have n81 := a81
    have n2 : ¬ P 0 1 := by
      intro hh
      exact off 0 1 (by decide +kernel) (by decide +kernel) hh
    have n14 : ¬ P 0 13 := by
      intro hh
      exact off 0 13 (by decide +kernel) (by decide +kernel) hh
    have n142 : ¬ P 2 13 := by
      intro hh
      exact off 2 13 (by decide +kernel) (by decide +kernel) hh
    have a78 : P 1 13 := by
      by_contra hh
      exact (cov 13).elim n14 (fun h => h.elim hh n142)
    have n29 : ¬ P 0 28 := by
      intro hh
      exact off 0 28 (by decide +kernel) (by decide +kernel) hh
    have n157 : ¬ P 2 28 := by
      intro hh
      exact off 2 28 (by decide +kernel) (by decide +kernel) hh
    have a93 : P 1 28 := by
      by_contra hh
      exact (cov 28).elim n29 (fun h => h.elim hh n157)
    have n66 : ¬ P 1 1 := by
      intro hh
      exact n81 (tri 1 1 13 28 16 (by decide +kernel) hh a78 a93)
    have a130 : P 2 1 := by
      by_contra hh
      exact (cov 1).elim n2 (fun h => h.elim n66 hh)
    have n5 : ¬ P 0 4 := by
      intro hh
      exact off 0 4 (by decide +kernel) (by decide +kernel) hh
    have n8 : ¬ P 0 7 := by
      intro hh
      exact off 0 7 (by decide +kernel) (by decide +kernel) hh
    have n136 : ¬ P 2 7 := by
      intro hh
      exact off 2 7 (by decide +kernel) (by decide +kernel) hh
    have a72 : P 1 7 := by
      by_contra hh
      exact (cov 7).elim n8 (fun h => h.elim hh n136)
    have n79 : ¬ P 1 14 := by
      intro hh
      exact off 1 14 (by decide +kernel) (by decide +kernel) hh
    have n143 : ¬ P 2 14 := by
      intro hh
      exact off 2 14 (by decide +kernel) (by decide +kernel) hh
    have a15 : P 0 14 := by
      by_contra hh
      exact (cov 14).elim hh (fun h => h.elim n79 n143)
    have n20 : ¬ P 0 19 := by
      intro hh
      exact off 0 19 (by decide +kernel) (by decide +kernel) hh
    have n148 : ¬ P 2 19 := by
      intro hh
      exact off 2 19 (by decide +kernel) (by decide +kernel) hh
    have a84 : P 1 19 := by
      by_contra hh
      exact (cov 19).elim n20 (fun h => h.elim hh n148)
    have n67 : ¬ P 1 2 := by
      intro hh
      exact off 1 2 (by decide +kernel) (by decide +kernel) hh
    have n87 : ¬ P 1 22 := by
      intro hh
      exact n67 (tri 1 7 19 22 2 (by decide +kernel) a72 a84 hh)
    have n7 : ¬ P 0 6 := by
      intro hh
      exact off 0 6 (by decide +kernel) (by decide +kernel) hh
    have n71 : ¬ P 1 6 := by
      intro hh
      exact off 1 6 (by decide +kernel) (by decide +kernel) hh
    have a135 : P 2 6 := by
      by_contra hh
      exact (cov 6).elim n7 (fun h => h.elim n71 hh)
    have n19 : ¬ P 0 18 := by
      intro hh
      exact off 0 18 (by decide +kernel) (by decide +kernel) hh
    have n83 : ¬ P 1 18 := by
      intro hh
      exact off 1 18 (by decide +kernel) (by decide +kernel) hh
    have a147 : P 2 18 := by
      by_contra hh
      exact (cov 18).elim n19 (fun h => h.elim n83 hh)
    have n76 : ¬ P 1 11 := by
      intro hh
      exact off 1 11 (by decide +kernel) (by decide +kernel) hh
    have n140 : ¬ P 2 11 := by
      intro hh
      exact off 2 11 (by decide +kernel) (by decide +kernel) hh
    have a12 : P 0 11 := by
      by_contra hh
      exact (cov 11).elim hh (fun h => h.elim n76 n140)
    have n121 : ¬ P 1 56 := by
      intro hh
      exact off 1 56 (by decide +kernel) (by decide +kernel) hh
    have n185 : ¬ P 2 56 := by
      intro hh
      exact off 2 56 (by decide +kernel) (by decide +kernel) hh
    have a57 : P 0 56 := by
      by_contra hh
      exact (cov 56).elim hh (fun h => h.elim n121 n185)
    have n56 : ¬ P 0 55 := by
      intro hh
      exact n5 (tri 0 11 55 56 4 (by decide +kernel) a12 hh a57)
    have n50 : ¬ P 0 49 := by
      intro hh
      exact off 0 49 (by decide +kernel) (by decide +kernel) hh
    have n178 : ¬ P 2 49 := by
      intro hh
      exact off 2 49 (by decide +kernel) (by decide +kernel) hh
    have a114 : P 1 49 := by
      by_contra hh
      exact (cov 49).elim n50 (fun h => h.elim hh n178)
    have n120 : ¬ P 1 55 := by
      intro hh
      exact n66 (tri 1 7 49 55 1 (by decide +kernel) a72 a114 hh)
    have a184 : P 2 55 := by
      by_contra hh
      exact (cov 55).elim n56 (fun h => h.elim n120 hh)
    have n180 : ¬ P 2 51 := by
      intro hh
      exact off 2 51 (by decide +kernel) (by decide +kernel) hh
    have n131 : ¬ P 2 2 := by
      intro hh
      exact n180 (tri 2 2 6 55 51 (by decide +kernel) hh a135 a184)
    have n151 : ¬ P 2 22 := by
      intro hh
      exact n131 (tri 2 6 18 22 2 (by decide +kernel) a135 a147 hh)
    have a23 : P 0 22 := by
      by_contra hh
      exact (cov 22).elim hh (fun h => h.elim n87 n151)
    have n21 : ¬ P 0 20 := by
      intro hh
      exact off 0 20 (by decide +kernel) (by decide +kernel) hh
    have n13 : ¬ P 0 12 := by
      intro hh
      exact n21 (tri 0 12 14 22 20 (by decide +kernel) hh a15 a23)
    have n141 : ¬ P 2 12 := by
      intro hh
      exact off 2 12 (by decide +kernel) (by decide +kernel) hh
    have a77 : P 1 12 := by
      by_contra hh
      exact (cov 12).elim n13 (fun h => h.elim hh n141)
    have n115 : ¬ P 1 50 := by
      intro hh
      exact off 1 50 (by decide +kernel) (by decide +kernel) hh
    have n179 : ¬ P 2 50 := by
      intro hh
      exact off 2 50 (by decide +kernel) (by decide +kernel) hh
    have a51 : P 0 50 := by
      by_contra hh
      exact (cov 50).elim hh (fun h => h.elim n115 n179)
    have n49 : ¬ P 0 48 := by
      intro hh
      exact n13 (tri 0 14 48 50 12 (by decide +kernel) a15 hh a51)
    have n177 : ¬ P 2 48 := by
      intro hh
      exact off 2 48 (by decide +kernel) (by decide +kernel) hh
    have a113 : P 1 48 := by
      by_contra hh
      exact (cov 48).elim n49 (fun h => h.elim hh n177)
    have n59 : ¬ P 0 58 := by
      intro hh
      exact n13 (tri 0 14 56 58 12 (by decide +kernel) a15 a57 hh)
    have n25 : ¬ P 0 24 := by
      intro hh
      exact off 0 24 (by decide +kernel) (by decide +kernel) hh
    have n89 : ¬ P 1 24 := by
      intro hh
      exact off 1 24 (by decide +kernel) (by decide +kernel) hh
    have a153 : P 2 24 := by
      by_contra hh
      exact (cov 24).elim n25 (fun h => h.elim n89 hh)
    have n187 : ¬ P 2 58 := by
      intro hh
      exact n177 (tri 2 18 24 58 48 (by decide +kernel) a147 a153 hh)
    have a123 : P 1 58 := by
      by_contra hh
      exact (cov 58).elim n59 (fun h => h.elim hh n187)
    have n75 : ¬ P 1 10 := by
      intro hh
      exact off 1 10 (by decide +kernel) (by decide +kernel) hh
    have n65 : ¬ P 1 0 := by
      intro hh
      exact n75 (tri 1 0 48 58 10 (by decide +kernel) hh a113 a123)
    have n80 : ¬ P 1 15 := by
      intro hh
      exact n65 (tri 1 15 19 28 0 (by decide +kernel) hh a84 a93)
    have n69 : ¬ P 1 4 := by
      intro hh
      exact n80 (tri 1 4 7 12 15 (by decide +kernel) hh a72 a77)
    have a133 : P 2 4 := by
      by_contra hh
      exact (cov 4).elim n5 (fun h => h.elim n69 hh)
    have n6 : ¬ P 0 5 := by
      intro hh
      exact off 0 5 (by decide +kernel) (by decide +kernel) hh
    have n70 : ¬ P 1 5 := by
      intro hh
      exact n80 (tri 1 5 7 13 15 (by decide +kernel) hh a72 a78)
    have a134 : P 2 5 := by
      by_contra hh
      exact (cov 5).elim n6 (fun h => h.elim n70 hh)
    have a129 : P 2 0 := by
      by_contra hh
      exact hh (tri 2 1 4 5 0 (by decide +kernel) a130 a133 a134)
    have n62 : ¬ P 0 61 := by
      intro hh
      exact n2 (tri 0 14 50 61 1 (by decide +kernel) a15 a51 hh)
    have n126 : ¬ P 1 61 := by
      intro hh
      exact n65 (tri 1 12 49 61 0 (by decide +kernel) a77 a114 hh)
    have a190 : P 2 61 := by
      by_contra hh
      exact (cov 61).elim n62 (fun h => h.elim n126 hh)
    have n189 : ¬ P 2 60 := by
      intro hh
      exact off 2 60 (by decide +kernel) (by decide +kernel) hh
    exact n189 (tri 2 0 1 61 60 (by decide +kernel) a129 a130 a190)
private theorem no18 (P : Fin 3 → Board → Prop) (fits : Fits 2436 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  have n7 : ¬ P 0 6 := by
    intro hh
    exact off 0 6 (by decide +kernel) (by decide +kernel) hh
  have n71 : ¬ P 1 6 := by
    intro hh
    exact off 1 6 (by decide +kernel) (by decide +kernel) hh
  have n135 : ¬ P 2 6 := by
    intro hh
    exact off 2 6 (by decide +kernel) (by decide +kernel) hh
  exact (cov 6).elim n7 (fun h => h.elim n71 n135)
private theorem no19 (P : Fin 3 → Board → Prop) (fits : Fits 3460 P) : False := by
  classical
  obtain ⟨cov,tri,off⟩ := fits
  by_cases a131 : P 2 2
  ·
    by_cases a94 : P 1 29
    ·
      have n75 : ¬ P 1 10 := by
        intro hh
        exact off 1 10 (by decide +kernel) (by decide +kernel) hh
      have n19 : ¬ P 0 18 := by
        intro hh
        exact off 0 18 (by decide +kernel) (by decide +kernel) hh
      have n83 : ¬ P 1 18 := by
        intro hh
        exact off 1 18 (by decide +kernel) (by decide +kernel) hh
      have a147 : P 2 18 := by
        by_contra hh
        exact (cov 18).elim n19 (fun h => h.elim n83 hh)
      have n25 : ¬ P 0 24 := by
        intro hh
        exact off 0 24 (by decide +kernel) (by decide +kernel) hh
      have n89 : ¬ P 1 24 := by
        intro hh
        exact off 1 24 (by decide +kernel) (by decide +kernel) hh
      have a153 : P 2 24 := by
        by_contra hh
        exact (cov 24).elim n25 (fun h => h.elim n89 hh)
      have n79 : ¬ P 1 14 := by
        intro hh
        exact off 1 14 (by decide +kernel) (by decide +kernel) hh
      have n159 : ¬ P 2 30 := by
        intro hh
        exact off 2 30 (by decide +kernel) (by decide +kernel) hh
      have n143 : ¬ P 2 14 := by
        intro hh
        exact n159 (tri 2 2 14 18 30 (by decide +kernel) a131 hh a147)
      have a15 : P 0 14 := by
        by_contra hh
        exact (cov 14).elim hh (fun h => h.elim n79 n143)
      have n115 : ¬ P 1 50 := by
        intro hh
        exact off 1 50 (by decide +kernel) (by decide +kernel) hh
      have n7 : ¬ P 0 6 := by
        intro hh
        exact off 0 6 (by decide +kernel) (by decide +kernel) hh
      have n71 : ¬ P 1 6 := by
        intro hh
        exact off 1 6 (by decide +kernel) (by decide +kernel) hh
      have a135 : P 2 6 := by
        by_contra hh
        exact (cov 6).elim n7 (fun h => h.elim n71 hh)
      have n183 : ¬ P 2 54 := by
        intro hh
        exact off 2 54 (by decide +kernel) (by decide +kernel) hh
      have n179 : ¬ P 2 50 := by
        intro hh
        exact n183 (tri 2 2 6 50 54 (by decide +kernel) a131 a135 hh)
      have a51 : P 0 50 := by
        by_contra hh
        exact (cov 50).elim hh (fun h => h.elim n115 n179)
      have n8 : ¬ P 0 7 := by
        intro hh
        exact off 0 7 (by decide +kernel) (by decide +kernel) hh
      have n136 : ¬ P 2 7 := by
        intro hh
        exact off 2 7 (by decide +kernel) (by decide +kernel) hh
      have a72 : P 1 7 := by
        by_contra hh
        exact (cov 7).elim n8 (fun h => h.elim hh n136)
      have n50 : ¬ P 0 49 := by
        intro hh
        exact off 0 49 (by decide +kernel) (by decide +kernel) hh
      have n178 : ¬ P 2 49 := by
        intro hh
        exact off 2 49 (by decide +kernel) (by decide +kernel) hh
      have a114 : P 1 49 := by
        by_contra hh
        exact (cov 49).elim n50 (fun h => h.elim hh n178)
      have n76 : ¬ P 1 11 := by
        intro hh
        exact off 1 11 (by decide +kernel) (by decide +kernel) hh
      have n156 : ¬ P 2 27 := by
        intro hh
        exact off 2 27 (by decide +kernel) (by decide +kernel) hh
      have n140 : ¬ P 2 11 := by
        intro hh
        exact n156 (tri 2 2 11 18 27 (by decide +kernel) a131 hh a147)
      have a12 : P 0 11 := by
        by_contra hh
        exact (cov 11).elim hh (fun h => h.elim n76 n140)
      have n121 : ¬ P 1 56 := by
        intro hh
        exact off 1 56 (by decide +kernel) (by decide +kernel) hh
      have a137 : P 2 8 := by
        by_contra hh
        exact hh (tri 2 2 18 24 8 (by decide +kernel) a131 a147 a153)
      have n185 : ¬ P 2 56 := by
        intro hh
        exact n179 (tri 2 2 8 56 50 (by decide +kernel) a131 a137 hh)
      have a57 : P 0 56 := by
        by_contra hh
        exact (cov 56).elim hh (fun h => h.elim n121 n185)
      have n5 : ¬ P 0 4 := by
        intro hh
        exact off 0 4 (by decide +kernel) (by decide +kernel) hh
      have n56 : ¬ P 0 55 := by
        intro hh
        exact n5 (tri 0 11 55 56 4 (by decide +kernel) a12 hh a57)
      have n184 : ¬ P 2 55 := by
        intro hh
        exact off 2 55 (by decide +kernel) (by decide +kernel) hh
      have a120 : P 1 55 := by
        by_contra hh
        exact (cov 55).elim n56 (fun h => h.elim hh n184)
      have a66 : P 1 1 := by
        by_contra hh
        exact hh (tri 1 7 49 55 1 (by decide +kernel) a72 a114 a120)
      have n67 : ¬ P 1 2 := by
        intro hh
        exact off 1 2 (by decide +kernel) (by decide +kernel) hh
      have n95 : ¬ P 1 30 := by
        intro hh
        exact n67 (tri 1 1 29 30 2 (by decide +kernel) a66 a94 hh)
      have a31 : P 0 30 := by
        by_contra hh
        exact (cov 30).elim hh (fun h => h.elim n95 n159)
      have n3 : ¬ P 0 2 := by
        intro hh
        exact n19 (tri 0 2 14 30 18 (by decide +kernel) hh a15 a31)
      have n63 : ¬ P 0 62 := by
        intro hh
        exact n3 (tri 0 14 50 62 2 (by decide +kernel) a15 a51 hh)
      have n14 : ¬ P 0 13 := by
        intro hh
        exact off 0 13 (by decide +kernel) (by decide +kernel) hh
      have n142 : ¬ P 2 13 := by
        intro hh
        exact off 2 13 (by decide +kernel) (by decide +kernel) hh
      have a78 : P 1 13 := by
        by_contra hh
        exact (cov 13).elim n14 (fun h => h.elim hh n142)
      have n127 : ¬ P 1 62 := by
        intro hh
        exact n67 (tri 1 13 49 62 2 (by decide +kernel) a78 a114 hh)
      have a191 : P 2 62 := by
        by_contra hh
        exact (cov 62).elim n63 (fun h => h.elim n127 hh)
      have n10 : ¬ P 0 9 := by
        intro hh
        exact off 0 9 (by decide +kernel) (by decide +kernel) hh
      have n74 : ¬ P 1 9 := by
        intro hh
        exact off 1 9 (by decide +kernel) (by decide +kernel) hh
      have a138 : P 2 9 := by
        by_contra hh
        exact (cov 9).elim n10 (fun h => h.elim n74 hh)
      have n190 : ¬ P 2 61 := by
        intro hh
        exact off 2 61 (by decide +kernel) (by decide +kernel) hh
      have n189 : ¬ P 2 60 := by
        intro hh
        exact n190 (tri 2 8 9 60 61 (by decide +kernel) a137 a138 hh)
      have n129 : ¬ P 2 0 := by
        intro hh
        exact n189 (tri 2 0 2 62 60 (by decide +kernel) hh a131 a191)
      have n139 : ¬ P 2 10 := by
        intro hh
        exact n129 (tri 2 10 18 24 0 (by decide +kernel) hh a147 a153)
      have a11 : P 0 10 := by
        by_contra hh
        exact (cov 10).elim hh (fun h => h.elim n75 n139)
      have n99 : ¬ P 1 34 := by
        intro hh
        exact off 1 34 (by decide +kernel) (by decide +kernel) hh
      have n37 : ¬ P 0 36 := by
        intro hh
        exact off 0 36 (by decide +kernel) (by decide +kernel) hh
      have n101 : ¬ P 1 36 := by
        intro hh
        exact off 1 36 (by decide +kernel) (by decide +kernel) hh
      have a165 : P 2 36 := by
        by_contra hh
        exact (cov 36).elim n37 (fun h => h.elim n101 hh)
      have n163 : ¬ P 2 34 := by
        intro hh
        exact n129 (tri 2 6 34 36 0 (by decide +kernel) a135 hh a165)
      have a35 : P 0 34 := by
        by_contra hh
        exact (cov 34).elim hh (fun h => h.elim n99 n163)
      have n105 : ¬ P 1 40 := by
        intro hh
        exact off 1 40 (by decide +kernel) (by decide +kernel) hh
      have a161 : P 2 32 := by
        by_contra hh
        exact hh (tri 2 2 6 36 32 (by decide +kernel) a131 a135 a165)
      have n169 : ¬ P 2 40 := by
        intro hh
        exact n129 (tri 2 8 32 40 0 (by decide +kernel) a137 a161 hh)
      have a41 : P 0 40 := by
        by_contra hh
        exact (cov 40).elim hh (fun h => h.elim n105 n169)
      have n109 : ¬ P 1 44 := by
        intro hh
        exact off 1 44 (by decide +kernel) (by decide +kernel) hh
      have n173 : ¬ P 2 44 := by
        intro hh
        exact n143 (tri 2 2 32 44 14 (by decide +kernel) a131 a161 hh)
      have a45 : P 0 44 := by
        by_contra hh
        exact (cov 44).elim hh (fun h => h.elim n109 n173)
      have n98 : ¬ P 1 33 := by
        intro hh
        exact off 1 33 (by decide +kernel) (by decide +kernel) hh
      have n110 : ¬ P 1 45 := by
        intro hh
        exact n98 (tri 1 1 13 45 33 (by decide +kernel) a66 a78 hh)
      have n174 : ¬ P 2 45 := by
        intro hh
        exact off 2 45 (by decide +kernel) (by decide +kernel) hh
      have a46 : P 0 45 := by
        by_contra hh
        exact (cov 45).elim hh (fun h => h.elim n110 n174)
      have n2 : ¬ P 0 1 := by
        intro hh
        exact off 0 1 (by decide +kernel) (by decide +kernel) hh
      have n1 : ¬ P 0 0 := by
        intro hh
        exact n2 (tri 0 0 44 45 1 (by decide +kernel) hh a45 a46)
      exact n1 (tri 0 10 34 40 0 (by decide +kernel) a11 a35 a41)
    ·
      have n94 := a94
      have n75 : ¬ P 1 10 := by
        intro hh
        exact off 1 10 (by decide +kernel) (by decide +kernel) hh
      have n19 : ¬ P 0 18 := by
        intro hh
        exact off 0 18 (by decide +kernel) (by decide +kernel) hh
      have n83 : ¬ P 1 18 := by
        intro hh
        exact off 1 18 (by decide +kernel) (by decide +kernel) hh
      have a147 : P 2 18 := by
        by_contra hh
        exact (cov 18).elim n19 (fun h => h.elim n83 hh)
      have n25 : ¬ P 0 24 := by
        intro hh
        exact off 0 24 (by decide +kernel) (by decide +kernel) hh
      have n89 : ¬ P 1 24 := by
        intro hh
        exact off 1 24 (by decide +kernel) (by decide +kernel) hh
      have a153 : P 2 24 := by
        by_contra hh
        exact (cov 24).elim n25 (fun h => h.elim n89 hh)
      have n79 : ¬ P 1 14 := by
        intro hh
        exact off 1 14 (by decide +kernel) (by decide +kernel) hh
      have n159 : ¬ P 2 30 := by
        intro hh
        exact off 2 30 (by decide +kernel) (by decide +kernel) hh
      have n143 : ¬ P 2 14 := by
        intro hh
        exact n159 (tri 2 2 14 18 30 (by decide +kernel) a131 hh a147)
      have a15 : P 0 14 := by
        by_contra hh
        exact (cov 14).elim hh (fun h => h.elim n79 n143)
      have n115 : ¬ P 1 50 := by
        intro hh
        exact off 1 50 (by decide +kernel) (by decide +kernel) hh
      have n7 : ¬ P 0 6 := by
        intro hh
        exact off 0 6 (by decide +kernel) (by decide +kernel) hh
      have n71 : ¬ P 1 6 := by
        intro hh
        exact off 1 6 (by decide +kernel) (by decide +kernel) hh
      have a135 : P 2 6 := by
        by_contra hh
        exact (cov 6).elim n7 (fun h => h.elim n71 hh)
      have n183 : ¬ P 2 54 := by
        intro hh
        exact off 2 54 (by decide +kernel) (by decide +kernel) hh
      have n179 : ¬ P 2 50 := by
        intro hh
        exact n183 (tri 2 2 6 50 54 (by decide +kernel) a131 a135 hh)
      have a51 : P 0 50 := by
        by_contra hh
        exact (cov 50).elim hh (fun h => h.elim n115 n179)
      have n158 : ¬ P 2 29 := by
        intro hh
        exact off 2 29 (by decide +kernel) (by decide +kernel) hh
      have a30 : P 0 29 := by
        by_contra hh
        exact (cov 29).elim hh (fun h => h.elim n94 n158)
      have n18 : ¬ P 0 17 := by
        intro hh
        exact off 0 17 (by decide +kernel) (by decide +kernel) hh
      have n3 : ¬ P 0 2 := by
        intro hh
        exact n18 (tri 0 2 14 29 17 (by decide +kernel) hh a15 a30)
      have n63 : ¬ P 0 62 := by
        intro hh
        exact n3 (tri 0 14 50 62 2 (by decide +kernel) a15 a51 hh)
      have n14 : ¬ P 0 13 := by
        intro hh
        exact off 0 13 (by decide +kernel) (by decide +kernel) hh
      have n142 : ¬ P 2 13 := by
        intro hh
        exact off 2 13 (by decide +kernel) (by decide +kernel) hh
      have a78 : P 1 13 := by
        by_contra hh
        exact (cov 13).elim n14 (fun h => h.elim hh n142)
      have n50 : ¬ P 0 49 := by
        intro hh
        exact off 0 49 (by decide +kernel) (by decide +kernel) hh
      have n178 : ¬ P 2 49 := by
        intro hh
        exact off 2 49 (by decide +kernel) (by decide +kernel) hh
      have a114 : P 1 49 := by
        by_contra hh
        exact (cov 49).elim n50 (fun h => h.elim hh n178)
      have n67 : ¬ P 1 2 := by
        intro hh
        exact off 1 2 (by decide +kernel) (by decide +kernel) hh
      have n127 : ¬ P 1 62 := by
        intro hh
        exact n67 (tri 1 13 49 62 2 (by decide +kernel) a78 a114 hh)
      have a191 : P 2 62 := by
        by_contra hh
        exact (cov 62).elim n63 (fun h => h.elim n127 hh)
      have a137 : P 2 8 := by
        by_contra hh
        exact hh (tri 2 2 18 24 8 (by decide +kernel) a131 a147 a153)
      have n10 : ¬ P 0 9 := by
        intro hh
        exact off 0 9 (by decide +kernel) (by decide +kernel) hh
      have n74 : ¬ P 1 9 := by
        intro hh
        exact off 1 9 (by decide +kernel) (by decide +kernel) hh
      have a138 : P 2 9 := by
        by_contra hh
        exact (cov 9).elim n10 (fun h => h.elim n74 hh)
      have n190 : ¬ P 2 61 := by
        intro hh
        exact off 2 61 (by decide +kernel) (by decide +kernel) hh
      have n189 : ¬ P 2 60 := by
        intro hh
        exact n190 (tri 2 8 9 60 61 (by decide +kernel) a137 a138 hh)
      have n129 : ¬ P 2 0 := by
        intro hh
        exact n189 (tri 2 0 2 62 60 (by decide +kernel) hh a131 a191)
      have n139 : ¬ P 2 10 := by
        intro hh
        exact n129 (tri 2 10 18 24 0 (by decide +kernel) hh a147 a153)
      have a11 : P 0 10 := by
        by_contra hh
        exact (cov 10).elim hh (fun h => h.elim n75 n139)
      have n99 : ¬ P 1 34 := by
        intro hh
        exact off 1 34 (by decide +kernel) (by decide +kernel) hh
      have n37 : ¬ P 0 36 := by
        intro hh
        exact off 0 36 (by decide +kernel) (by decide +kernel) hh
      have n101 : ¬ P 1 36 := by
        intro hh
        exact off 1 36 (by decide +kernel) (by decide +kernel) hh
      have a165 : P 2 36 := by
        by_contra hh
        exact (cov 36).elim n37 (fun h => h.elim n101 hh)
      have n163 : ¬ P 2 34 := by
        intro hh
        exact n129 (tri 2 6 34 36 0 (by decide +kernel) a135 hh a165)
      have a35 : P 0 34 := by
        by_contra hh
        exact (cov 34).elim hh (fun h => h.elim n99 n163)
      have n105 : ¬ P 1 40 := by
        intro hh
        exact off 1 40 (by decide +kernel) (by decide +kernel) hh
      have a161 : P 2 32 := by
        by_contra hh
        exact hh (tri 2 2 6 36 32 (by decide +kernel) a131 a135 a165)
      have n169 : ¬ P 2 40 := by
        intro hh
        exact n129 (tri 2 8 32 40 0 (by decide +kernel) a137 a161 hh)
      have a41 : P 0 40 := by
        by_contra hh
        exact (cov 40).elim hh (fun h => h.elim n105 n169)
      have n109 : ¬ P 1 44 := by
        intro hh
        exact off 1 44 (by decide +kernel) (by decide +kernel) hh
      have n173 : ¬ P 2 44 := by
        intro hh
        exact n143 (tri 2 2 32 44 14 (by decide +kernel) a131 a161 hh)
      have a45 : P 0 44 := by
        by_contra hh
        exact (cov 44).elim hh (fun h => h.elim n109 n173)
      have n8 : ¬ P 0 7 := by
        intro hh
        exact off 0 7 (by decide +kernel) (by decide +kernel) hh
      have n136 : ¬ P 2 7 := by
        intro hh
        exact off 2 7 (by decide +kernel) (by decide +kernel) hh
      have a72 : P 1 7 := by
        by_contra hh
        exact (cov 7).elim n8 (fun h => h.elim hh n136)
      have n76 : ¬ P 1 11 := by
        intro hh
        exact off 1 11 (by decide +kernel) (by decide +kernel) hh
      have n156 : ¬ P 2 27 := by
        intro hh
        exact off 2 27 (by decide +kernel) (by decide +kernel) hh
      have n140 : ¬ P 2 11 := by
        intro hh
        exact n156 (tri 2 2 11 18 27 (by decide +kernel) a131 hh a147)
      have a12 : P 0 11 := by
        by_contra hh
        exact (cov 11).elim hh (fun h => h.elim n76 n140)
      have n121 : ¬ P 1 56 := by
        intro hh
        exact off 1 56 (by decide +kernel) (by decide +kernel) hh
      have n185 : ¬ P 2 56 := by
        intro hh
        exact n179 (tri 2 2 8 56 50 (by decide +kernel) a131 a137 hh)
      have a57 : P 0 56 := by
        by_contra hh
        exact (cov 56).elim hh (fun h => h.elim n121 n185)
      have n5 : ¬ P 0 4 := by
        intro hh
        exact off 0 4 (by decide +kernel) (by decide +kernel) hh
      have n56 : ¬ P 0 55 := by
        intro hh
        exact n5 (tri 0 11 55 56 4 (by decide +kernel) a12 hh a57)
      have n184 : ¬ P 2 55 := by
        intro hh
        exact off 2 55 (by decide +kernel) (by decide +kernel) hh
      have a120 : P 1 55 := by
        by_contra hh
        exact (cov 55).elim n56 (fun h => h.elim hh n184)
      have a66 : P 1 1 := by
        by_contra hh
        exact hh (tri 1 7 49 55 1 (by decide +kernel) a72 a114 a120)
      have n98 : ¬ P 1 33 := by
        intro hh
        exact off 1 33 (by decide +kernel) (by decide +kernel) hh
      have n110 : ¬ P 1 45 := by
        intro hh
        exact n98 (tri 1 1 13 45 33 (by decide +kernel) a66 a78 hh)
      have n174 : ¬ P 2 45 := by
        intro hh
        exact off 2 45 (by decide +kernel) (by decide +kernel) hh
      have a46 : P 0 45 := by
        by_contra hh
        exact (cov 45).elim hh (fun h => h.elim n110 n174)
      have n2 : ¬ P 0 1 := by
        intro hh
        exact off 0 1 (by decide +kernel) (by decide +kernel) hh
      have n1 : ¬ P 0 0 := by
        intro hh
        exact n2 (tri 0 0 44 45 1 (by decide +kernel) hh a45 a46)
      exact n1 (tri 0 10 34 40 0 (by decide +kernel) a11 a35 a41)
  ·
    have n131 := a131
    have n67 : ¬ P 1 2 := by
      intro hh
      exact off 1 2 (by decide +kernel) (by decide +kernel) hh
    have a3 : P 0 2 := by
      by_contra hh
      exact (cov 2).elim hh (fun h => h.elim n67 n131)
    have n76 : ¬ P 1 11 := by
      intro hh
      exact off 1 11 (by decide +kernel) (by decide +kernel) hh
    have n14 : ¬ P 0 13 := by
      intro hh
      exact off 0 13 (by decide +kernel) (by decide +kernel) hh
    have n142 : ¬ P 2 13 := by
      intro hh
      exact off 2 13 (by decide +kernel) (by decide +kernel) hh
    have a78 : P 1 13 := by
      by_contra hh
      exact (cov 13).elim n14 (fun h => h.elim hh n142)
    have n29 : ¬ P 0 28 := by
      intro hh
      exact off 0 28 (by decide +kernel) (by decide +kernel) hh
    have n157 : ¬ P 2 28 := by
      intro hh
      exact off 2 28 (by decide +kernel) (by decide +kernel) hh
    have a93 : P 1 28 := by
      by_contra hh
      exact (cov 28).elim n29 (fun h => h.elim hh n157)
    have n73 : ¬ P 1 8 := by
      intro hh
      exact off 1 8 (by decide +kernel) (by decide +kernel) hh
    have n90 : ¬ P 1 25 := by
      intro hh
      exact n73 (tri 1 13 25 28 8 (by decide +kernel) a78 hh a93)
    have n10 : ¬ P 0 9 := by
      intro hh
      exact off 0 9 (by decide +kernel) (by decide +kernel) hh
    have n74 : ¬ P 1 9 := by
      intro hh
      exact off 1 9 (by decide +kernel) (by decide +kernel) hh
    have a138 : P 2 9 := by
      by_contra hh
      exact (cov 9).elim n10 (fun h => h.elim n74 hh)
    have n19 : ¬ P 0 18 := by
      intro hh
      exact off 0 18 (by decide +kernel) (by decide +kernel) hh
    have n83 : ¬ P 1 18 := by
      intro hh
      exact off 1 18 (by decide +kernel) (by decide +kernel) hh
    have a147 : P 2 18 := by
      by_contra hh
      exact (cov 18).elim n19 (fun h => h.elim n83 hh)
    have n154 : ¬ P 2 25 := by
      intro hh
      exact n131 (tri 2 9 18 25 2 (by decide +kernel) a138 a147 hh)
    have a26 : P 0 25 := by
      by_contra hh
      exact (cov 25).elim hh (fun h => h.elim n90 n154)
    have n18 : ¬ P 0 17 := by
      intro hh
      exact off 0 17 (by decide +kernel) (by decide +kernel) hh
    have n11 : ¬ P 0 10 := by
      intro hh
      exact n18 (tri 0 2 10 25 17 (by decide +kernel) a3 hh a26)
    have n75 : ¬ P 1 10 := by
      intro hh
      exact off 1 10 (by decide +kernel) (by decide +kernel) hh
    have a139 : P 2 10 := by
      by_contra hh
      exact (cov 10).elim n11 (fun h => h.elim n75 hh)
    have n25 : ¬ P 0 24 := by
      intro hh
      exact off 0 24 (by decide +kernel) (by decide +kernel) hh
    have n89 : ¬ P 1 24 := by
      intro hh
      exact off 1 24 (by decide +kernel) (by decide +kernel) hh
    have a153 : P 2 24 := by
      by_contra hh
      exact (cov 24).elim n25 (fun h => h.elim n89 hh)
    have a129 : P 2 0 := by
      by_contra hh
      exact hh (tri 2 10 18 24 0 (by decide +kernel) a139 a147 a153)
    have n148 : ¬ P 2 19 := by
      intro hh
      exact off 2 19 (by decide +kernel) (by decide +kernel) hh
    have n140 : ¬ P 2 11 := by
      intro hh
      exact n148 (tri 2 0 11 24 19 (by decide +kernel) a129 hh a153)
    have a12 : P 0 11 := by
      by_contra hh
      exact (cov 11).elim hh (fun h => h.elim n76 n140)
    have n4 : ¬ P 0 3 := by
      intro hh
      exact n11 (tri 0 2 3 11 10 (by decide +kernel) a3 hh a12)
    have n7 : ¬ P 0 6 := by
      intro hh
      exact off 0 6 (by decide +kernel) (by decide +kernel) hh
    have n71 : ¬ P 1 6 := by
      intro hh
      exact off 1 6 (by decide +kernel) (by decide +kernel) hh
    have a135 : P 2 6 := by
      by_contra hh
      exact (cov 6).elim n7 (fun h => h.elim n71 hh)
    have n152 : ¬ P 2 23 := by
      intro hh
      exact off 2 23 (by decide +kernel) (by decide +kernel) hh
    have n132 : ¬ P 2 3 := by
      intro hh
      exact n152 (tri 2 3 6 18 23 (by decide +kernel) hh a135 a147)
    have a68 : P 1 3 := by
      by_contra hh
      exact (cov 3).elim n4 (fun h => h.elim hh n132)
    have n79 : ¬ P 1 14 := by
      intro hh
      exact off 1 14 (by decide +kernel) (by decide +kernel) hh
    have n143 : ¬ P 2 14 := by
      intro hh
      exact n157 (tri 2 0 14 18 28 (by decide +kernel) a129 hh a147)
    have a15 : P 0 14 := by
      by_contra hh
      exact (cov 14).elim hh (fun h => h.elim n79 n143)
    have n20 : ¬ P 0 19 := by
      intro hh
      exact off 0 19 (by decide +kernel) (by decide +kernel) hh
    have n32 : ¬ P 0 31 := by
      intro hh
      exact n20 (tri 0 2 14 31 19 (by decide +kernel) a3 a15 hh)
    have n160 : ¬ P 2 31 := by
      intro hh
      exact off 2 31 (by decide +kernel) (by decide +kernel) hh
    have a96 : P 1 31 := by
      by_contra hh
      exact (cov 31).elim n32 (fun h => h.elim hh n160)
    have n31 : ¬ P 0 30 := by
      intro hh
      exact n19 (tri 0 2 14 30 18 (by decide +kernel) a3 a15 hh)
    have n159 : ¬ P 2 30 := by
      intro hh
      exact off 2 30 (by decide +kernel) (by decide +kernel) hh
    have a95 : P 1 30 := by
      by_contra hh
      exact (cov 30).elim n31 (fun h => h.elim hh n159)
    have n65 : ¬ P 1 0 := by
      intro hh
      exact n67 (tri 1 0 28 30 2 (by decide +kernel) hh a93 a95)
    exact n65 (tri 1 3 28 31 0 (by decide +kernel) a68 a93 a96)
theorem noCanonical (z : Nat) (hz : z < 20) (P : Fin 3 → Board → Prop) : ¬ Fits (shCode z) P := by
  intro h
  interval_cases z
  · exact no0 P h
  · exact no1 P h
  · exact no2 P h
  · exact no3 P h
  · exact no4 P h
  · exact no5 P h
  · exact no6 P h
  · exact no7 P h
  · exact no8 P h
  · exact no9 P h
  · exact no10 P h
  · exact no11 P h
  · exact no12 P h
  · exact no13 P h
  · exact no14 P h
  · exact no15 P h
  · exact no16 P h
  · exact no17 P h
  · exact no18 P h
  · exact no19 P h
end PEqualNP.Outside.L_pcx_119_aux.Entry
namespace PEqualNP.Outside.L_pcx_119_aux.Entry
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_712.Rows PEqualNP.Outside.L_pcx_712.Occupancy
open PEqualNP.Outside.L_pcx_712.Graph PEqualNP.Outside.L_pcx_712.Charge

variable {C : Nat → LinClause V} {S : Finset Nat}
attribute [local instance] Classical.propDecidable

theorem noThreeFlats (F : Fin 3 → Point → Prop) (a b : Fin 3 → Row)
    (closed : ∀ i, Closed (F i)) (cover : ∀ h, ∃ i, F i h)
    (ban : ∀ i h, F i h → misses (a i) h ∨ misses (b i) h) : False := by
  classical
  let e (i : Fin 3) := named (a i) (b i)
  let d := certData (e 0) (e 1) (e 2)
  let z := d % 32
  have spec := canonical (e 0) (e 1) (e 2)
  change z < 20 ∧ (∀ i : Fin 3, ∃ k, order d k = i) ∧ _ at spec
  let P (k : Fin 3) (x : Board) := F (order d k) (lift (action d) x)
  apply noCanonical z spec.1 P
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := cover (lift (action d) x)
    obtain ⟨k,hk⟩ := spec.2.1 i
    have hk' : P k x := by simpa [P,hk] using hi
    fin_cases k <;> simp_all
  · intro i x y w u h
    exact closed (order d i) (action d) x y w u h
  · intro k x r s hx
    let i := order d k
    have heAll (j : Fin 3) : sel (e 0) (e 1) (e 2) j = e j := by fin_cases j <;> rfl
    have he := heAll i
    have hs := spec.2.2 k
    change (action d (pairRow (shCode z) k false) = term (sel (e 0) (e 1) (e 2) i) false ∧
            action d (pairRow (shCode z) k true) = term (sel (e 0) (e 1) (e 2) i) true) ∨
           (action d (pairRow (shCode z) k false) = term (sel (e 0) (e 1) (e 2) i) true ∧
            action d (pairRow (shCode z) k true) = term (sel (e 0) (e 1) (e 2) i) false) at hs
    rw [he] at hs
    have hn := names (a i) (b i)
    change (term (e i) false = a i ∧ term (e i) true = b i) ∨
      (term (e i) false = b i ∧ term (e i) true = a i) at hn
    obtain ⟨j,hj⟩ := r
    obtain ⟨l,hl⟩ := s
    have vr : lift (action d) x j = action d (pairRow (shCode z) k false) := congrArg _ hj
    have vs : lift (action d) x l = action d (pairRow (shCode z) k true) := congrArg _ hl
    rcases ban i (lift (action d) x) hx with m|m <;>
      rcases hs with ⟨r,s⟩|⟨r,s⟩ <;> rcases hn with ⟨u,v⟩|⟨u,v⟩ <;>
      first | exact m j (vr.trans (r.trans u)) | exact m j (vr.trans (r.trans v)) |
              exact m l (vs.trans (s.trans u)) | exact m l (vs.trans (s.trans v))

theorem fourEntries (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) :
    4 ≤ (S.filter (entry p)).card := by
  classical
  let E := S.filter (entry p)
  by_contra low
  have n : Fintype.card E ≤ 3 := by
    change ¬ 4 ≤ E.card at low
    simpa using (show E.card ≤ 3 by omega)
  obtain ⟨j,jm,je,_⟩ := firstObserved p full (fun _ => 0)
  let defaultE : E := ⟨j,Finset.mem_filter.mpr ⟨jm,je⟩⟩
  let numbering : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let f (k : Fin 3) : E := if h : k.val < Fintype.card E then numbering.symm ⟨k.val,h⟩ else defaultE
  have onto : Function.Surjective f := by
    intro x
    have h := (numbering x).isLt
    refine ⟨⟨(numbering x).val,by omega⟩,?_⟩
    change (if ok : (numbering x).val < Fintype.card E then numbering.symm ⟨(numbering x).val,ok⟩ else defaultE) = x
    rw [dif_pos h]
    exact numbering.symm_apply_apply x
  have bank (k : Fin 3) := entryFlat p (i := (f k).val)
    (Finset.mem_filter.mp (f k).property).1 (Finset.mem_filter.mp (f k).property).2
  choose F a b closed contains exits using bank
  apply noThreeFlats F a b closed _ exits
  intro h
  obtain ⟨i,im,ie,w⟩ := firstObserved p full h
  obtain ⟨k,hk⟩ := onto ⟨i, Finset.mem_filter.mpr ⟨im,ie⟩⟩
  exact ⟨k,contains k h (by rw [hk]; exact w)⟩

theorem sevenSteps (p : Program C S) (full : ∃ i ∈ S, ∀ h, bad (C i) h) : 7 ≤ S.card := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,na,nb,nc⟩ := internal_three p full
  let E := S.filter (entry p)
  have three : 3 ≤ (S \ E).card := by
    have sub : ({a,b,c} : Finset Nat) ⊆ S \ E := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp_all [E]
    simpa [ab,ac,bc] using Finset.card_le_card sub
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (entry p) S)
  change (S \ E).card + E.card = S.card at partition
  have pos : 4 ≤ E.card := fourEntries p full
  omega

theorem many_steps7 {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (root : ∀ h, bad (C r) h) : 7 ≤ (steps C P r).card := by
  obtain ⟨p⟩ := compressed rules
  have rn : ¬ zero C r := fun z => z ⟨fun _ => 0,root _⟩
  obtain ⟨x,ok,cov⟩ := proxy rules r ((live_iff rules).2 .refl) rn
  cases x with
  | inl row => exact ((cov (fun _ => row) (root _) : misses row (fun _ => row)) 0 rfl).elim
  | inr j => exact sevenSteps p ⟨j,ok.1,fun h => cov h (root h)⟩

theorem newLength {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r) :
    47 + (WithArity P r 1).card ≤ (Live P r).card := by
  have root : ∀ h, bad (C r) h := fun h => fr _
  have budget := conservation rules root
  have progress := many_steps7 rules root
  have axes := ax_count rules fr
  have collisions := col_count rules fr
  omega

theorem shortSectors {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule Formula C P i) (fr : ∀ a, FalseAt C a r)
    (useful : ∀ i ≤ r, ∃ a, FalseAt C a i) (len : r+1 ≤ 51) :
    let W := (WithArity P r 1).card
    let T := (steps C P r).card
    let B := zeroSurplus C P r + zeroInbound C P r
    (W = 3 ∧ T = 7 ∧ B ≤ 1) ∨ (W = 3 ∧ T = 8 ∧ B = 0) ∨ (W = 4 ∧ T = 7 ∧ B = 0) := by
  dsimp only
  have count := (physical_boundary rules fr).1
  have live := (live_card_le P r).trans len
  have advances := many_steps7 rules (fun h => fr _)
  have paid := PEqualNP.Outside.PhpLiveLog.threePaid rules useful fr len
  omega

open PEqualNP.Outside.L_pcx_712.Strip PEqualNP.Outside.L_pcx_712.Main
theorem floor50 (π : List (LinClause Grid)) (refute : IsLinRefutation (PHP 4 3) π) : 50 ≤ π.length := by
  classical
  by_contra low
  let π' := π.filter useful
  have hempty : ∅ ∈ π' := List.mem_filter.2
    ⟨refute.2,(useful_spec _).2 ⟨fun _ => false,by simp [LinClauseSat]⟩⟩
  obtain ⟨C,P,graph⟩ := build_graph (prune_taut refute.1)
  obtain ⟨r,lr,fr,_,_,_,_,_,_,_,_,_,_⟩ := first_false graph hempty php_ax_sat
  have len : r+1 ≤ π.length := (Nat.succ_le_of_lt lr).trans (List.length_filter_le _ _)
  have rules : ∀ i ≤ r, Rule Formula C P i := fun i h => graph.1 i (h.trans_lt lr)
  have live : ∀ i ≤ r, ∃ a, FalseAt C a i := fun i h => encoded_useful graph (h.trans_lt lr)
  have w := PEqualNP.Outside.PhpLiveLog.threePaid rules live fr (by omega)
  have charge := newLength rules fr
  have card := (live_card_le P r).trans len
  omega
end PEqualNP.Outside.L_pcx_119_aux.Entry
