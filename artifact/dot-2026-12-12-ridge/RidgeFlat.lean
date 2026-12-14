import RidgeTape

/-!
# Two ports touched twice and a corner turn force a four-slot clock

The two negative ports meet at some turn A. Number the next visit B.
Its two bits differ. Let h denote its unique negative port. The h slots
are A,B. The opposite port's slots are A and one further visit C.
Successive switching forces the cyclic order A,B,D,C, where D touches
neither negative port.
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

def Code (i : Int) (h a b : Bool) :=
  (L.read i).port h = a ∧ (L.read i).port (!h) = b

theorem code_tag {i : Int} {h a b : Bool} (hc : L.Code i h a b) :
    (L.read i).tag = (a == b) := by
  obtain ⟨ha,hb⟩ := hc
  cases h <;> simp [Bead.port] at ha hb <;> simp only [Bead.tag,ha,hb]
  cases a <;> cases b <;> rfl

theorem code_ne {i j : Int} {h a b d e : Bool}
    (hi : L.Code i h a b) (hj : L.Code j h d e)
    (hh : a≠d ∨ b≠e) : i%L.n ≠ j%L.n := by
  intro he
  unfold Code at hi
  rw [L.period he] at hi
  exact hh.elim (fun h => h (hi.1.symm.trans hj.1)) (fun h => h (hi.2.symm.trans hj.2))

theorem code_cases (i : Int) (h : Bool) :
    L.Code i h true true ∨ L.Code i h true false ∨
    L.Code i h false true ∨ L.Code i h false false := by
  unfold Code
  cases (L.read i).port h <;> cases (L.read i).port (!h) <;> simp

theorem negative_code {i : Int} (hf : (L.read i).tag = false) :
    ∃ h, L.Code i h true false := by
  unfold Bead.tag at hf
  cases hw : (L.read i).west
  · exact ⟨false,by simp [Code,Bead.port,hw];simpa [hw] using hf⟩
  · exact ⟨true,by simp [Code,Bead.port,hw];simpa [hw] using hf⟩

theorem pair_away {P : Int → Prop} (hp : L.Pair P) {a : Int} (ha : P a) :
    ∃ b, P b ∧ a%L.n ≠ b%L.n ∧ ∀ i, P i → i%L.n=a%L.n ∨ i%L.n=b%L.n := by
  obtain ⟨i,j,hi,hj,hn,hu⟩ := hp
  rcases hu a ha with he|he
  · exact ⟨j,hj,by omega,fun t ht => by rw [he];exact hu t ht⟩
  · exact ⟨i,hi,by omega,fun t ht => by rw [he];exact (hu t ht).symm⟩

theorem pair_cover {P : Int → Prop} (hp : L.Pair P) {a b : Int}
    (ha : P a) (hb : P b) (hn : a%L.n ≠ b%L.n) :
    ∀ i, P i → i%L.n=a%L.n ∨ i%L.n=b%L.n := by
  obtain ⟨j,_,_,hj⟩ := L.pair_away hp ha
  intro i hi
  have := hj b hb
  have := hj i hi
  omega

structure Clock (p : Point) (a b d c : Int) (h : Bool) : Prop where
  ab : L.Link p a b
  bd : L.Link p b d
  dc : L.Link p d c
  ca : ∃ u, L.Link p c u ∧ u%L.n=a%L.n
  aa : L.Code a h true true
  bb : L.Code b h true false
  dd : L.Code d h false false
  cc : L.Code c h false true
  cover : ∀ t, L.At p t → t%L.n=a%L.n ∨ t%L.n=b%L.n ∨ t%L.n=d%L.n ∨ t%L.n=c%L.n

private theorem mixed {p : Point} {a b : Int} {h : Bool}
    (ha : L.Hit p (!h) true a) (hb : L.Hit p h true b) (bb : L.Code b h true false)
    (ah : L.Hit p h true a) (hn : a%L.n≠b%L.n)
    (hp : ∀ f : Bool, L.Pair (L.Hit p f true)) :
    ∃ c, L.At p c ∧ L.Code c h false true ∧
      (∀ t, L.At p t → (L.read t).tag=false → t%L.n=b%L.n ∨ t%L.n=c%L.n) ∧
      ∀ t, L.At p t → (L.read t).tag=true → t%L.n≠a%L.n → L.Code t h false false := by
  have he := L.pair_cover (hp h) ah hb hn
  obtain ⟨c,hc,hac,hf⟩ := L.pair_away (hp (!h)) ha
  have hcb : c%L.n≠b%L.n := by
    intro eq
    have hh := hc.2
    rw [L.period eq,bb.2] at hh
    contradiction
  have cc : L.Code c h false true := by
    refine ⟨?_,hc.2⟩
    cases hd : (L.read c).port h with
    | false => rfl
    | true => exact False.elim ((he c ⟨hc.1,hd⟩).elim (fun e => hac e.symm) hcb)
  have tagA : (L.read a).tag=true := L.code_tag (h := h) (a := true) (b := true) ⟨ah.2,ha.2⟩
  refine ⟨c,hc.1,cc,?_,?_⟩
  · intro i hi ht
    have hna : i%L.n≠a%L.n := by intro e;rw [L.period e,tagA] at ht;contradiction
    rcases L.code_cases i h with hh|hh|hh|hh
    · exact Or.inl ((he i ⟨hi,hh.1⟩).resolve_left hna)
    · exact Or.inl ((he i ⟨hi,hh.1⟩).resolve_left hna)
    · exact Or.inr ((hf i ⟨hi,hh.2⟩).resolve_left hna)
    · rw [L.code_tag hh] at ht;contradiction
  · intro i hi ht hna
    have hnb : i%L.n≠b%L.n := by intro e;rw [L.period e,L.code_tag bb] at ht;contradiction
    have hnc : i%L.n≠c%L.n := by intro e;rw [L.period e,L.code_tag cc] at ht;contradiction
    rcases L.code_cases i h with hh|hh|hh|hh
    · exact False.elim ((he i ⟨hi,hh.1⟩).elim hna hnb)
    · exact False.elim ((he i ⟨hi,hh.1⟩).elim hna hnb)
    · exact False.elim ((hf i ⟨hi,hh.2⟩).elim hna hnc)
    · exact hh

theorem clock {p : Point} (hr : L.Restored p) (hp : ∀ h, L.Pair (L.Hit p h true))
    {a : Int} (ha : L.At p a) (he : ∀ h, (L.read a).port h = true) :
    ∃ b d c h, L.Clock p a b d c h := by
  obtain ⟨b,ab⟩ := L.next_link ha
  have hta : (L.read a).tag=true := L.code_tag (h := true) (a := true) (b := true) ⟨he _,he _⟩
  have htb : (L.read b).tag=false := by have := hr ab;simpa [hta] using this
  obtain ⟨h,bb⟩ := L.negative_code htb
  have aa : L.Code a h true true := ⟨he _,he _⟩
  obtain ⟨u,hu,uu,hbc,hdd⟩ := L.mixed ⟨ha,he _⟩ ⟨ab.2.2.1,bb.1⟩ bb ⟨ha,he _⟩
    (L.code_ne aa bb (by decide)) hp
  obtain ⟨d,bd⟩ := L.next_link ab.2.2.1
  have hda : d%L.n≠a%L.n := fun eq =>
    (L.two_cycle ab bd eq hu).elim (L.code_ne uu aa (by decide)) (L.code_ne uu bb (by decide))
  have htd : (L.read d).tag=true := by have := hr bd;simpa [htb] using this
  have dd := hdd d bd.2.2.1 htd hda
  obtain ⟨c,dc⟩ := L.next_link bd.2.2.1
  have htc : (L.read c).tag=false := by have := hr dc;simpa [htd] using this
  have hcb : c%L.n≠b%L.n := fun h => hda (L.prev_eq dc ab h)
  have hcu := (hbc c dc.2.2.1 htc).resolve_left hcb
  have cc : L.Code c h false true := by unfold Code;rw [L.period hcu];exact uu
  have uniq {t : Int} (ht : L.At p t) (tt : (L.read t).tag=true) (hn : t%L.n≠a%L.n) :
      t%L.n=d%L.n := by
    obtain ⟨v,tv⟩ := L.next_link ht
    have hv : (L.read v).tag=false := by have := hr tv;simpa [tt] using this
    rcases hbc v tv.2.2.1 hv with hvb|hvu
    · exact False.elim (hn (L.prev_eq tv ab hvb))
    · exact L.prev_eq tv dc (hvu.trans hcu.symm)
  refine ⟨b,d,c,h,ab,bd,dc,?_,aa,bb,dd,cc,?_⟩
  · obtain ⟨m,cm⟩ := L.next_link dc.2.2.1
    have hm : (L.read m).tag=true := by have := hr cm;simpa [htc] using this
    exact ⟨m,cm,Classical.byContradiction (fun hn => hcb
      (L.prev_eq cm bd (uniq cm.2.2.1 hm hn)))⟩
  · intro t ht
    cases hm : (L.read t).tag with
    | true =>
      by_cases hn : t%L.n=a%L.n
      · exact Or.inl hn
      · exact Or.inr (Or.inr (Or.inl (uniq ht hm hn)))
    | false =>
      rcases hbc t ht hm with hb|hc
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (Or.inr (hc.trans hcu.symm)))

end LangtonsAnt.Ridge.Tape

/-!
# Polarity of the clock

The four possible turns occur cyclically, not in an arbitrary
permutation. In one polarity the departure side matches the next
arrival side. An excursion around a southwest corner forces that
polarity, hence precludes the opposite excursion around a southeast
corner at the same cell.
-/
namespace LangtonsAnt.Ridge.Tape

variable (L : Tape)

theorem paired_slots {p : Point} {a b d c : Int} {h : Bool}
    (q : L.Clock p a b d c h) (g : Bool) : L.Pair (L.Hit p g false) := by
  by_cases hg : g=h
  · subst g
    refine ⟨d,c,⟨q.bd.2.2.1,q.dd.1⟩,⟨q.dc.2.2.1,q.cc.1⟩,
      L.code_ne q.dd q.cc (by decide),fun t ht => ?_⟩
    have hv := ht.2
    rcases q.cover t ht.1 with ha|hb|hd|hc
    · rw [L.period ha,q.aa.1] at hv;contradiction
    · rw [L.period hb,q.bb.1] at hv;contradiction
    · exact Or.inl hd
    · exact Or.inr hc
  · have he : g= !h := by cases g <;> cases h <;> simp_all
    subst g
    refine ⟨b,d,⟨q.ab.2.2.1,q.bb.2⟩,⟨q.bd.2.2.1,q.dd.2⟩,
      L.code_ne q.bb q.dd (by decide),fun t ht => ?_⟩
    have hv := ht.2
    rcases q.cover t ht.1 with ha|hb|hd|hc
    · rw [L.period ha,q.aa.2] at hv;contradiction
    · exact Or.inl hb
    · exact Or.inr hd
    · rw [L.period hc,q.cc.2] at hv;contradiction

theorem follows {p : Point} {a b d c : Int} {h : Bool} (q : L.Clock p a b d c h)
    {i j : Int} (hl : L.Link p i j) :
    (L.read i).port (!h) = (L.read j).port h ∧
      (L.read i).port h ≠ (L.read j).port (!h) := by
  rcases q.cover i hl.2.1 with ha|hb|hd|hc
  · rw [L.period ha,L.period (L.next_eq hl q.ab ha),q.aa.2,q.aa.1,q.bb.1,q.bb.2]
    decide
  · rw [L.period hb,L.period (L.next_eq hl q.bd hb),q.bb.2,q.bb.1,q.dd.1,q.dd.2]
    decide
  · rw [L.period hd,L.period (L.next_eq hl q.dc hd),q.dd.2,q.dd.1,q.cc.1,q.cc.2]
    decide
  · obtain ⟨u,hu,he⟩ := q.ca
    rw [L.period hc,L.period ((L.next_eq hl hu hc).trans he),q.cc.2,q.cc.1,q.aa.1,q.aa.2]
    decide

structure Flat (p : Point) (h : Bool) : Prop where
  follows : ∀ {i j}, L.Link p i j → (L.read i).port (!h) = (L.read j).port h
  outside : ∀ g, L.Pair (L.Hit p g false)
  mixed : ∃ i, L.At p i ∧ (L.read i).west=false ∧ (L.read i).south=true

theorem flat {p : Point} {f : Bool} (hr : L.Restored p) (hp : ∀ h, L.Pair (L.Hit p h true))
    {i j : Int} (hl : L.Link p i j) (ho : (L.read i).port (!f) = true)
    (hi : (L.read j).port f=true) : L.Flat p f := by
  have ha : ∃ a, L.At p a ∧ ∀ g, (L.read a).port g = true := by
    by_cases he : (L.read i).port f=true
    · refine ⟨i,hl.2.1,fun g => ?_⟩
      cases f <;> cases g <;> first | exact he | exact ho
    by_cases hx : (L.read j).port (!f)=true
    · refine ⟨j,hl.2.2.1,fun g => ?_⟩
      cases f <;> cases g <;> first | exact hi | exact hx
    have h1 : L.Code i f false true := ⟨by simpa using he,ho⟩
    have h2 : L.Code j f true false := ⟨hi,by simpa using hx⟩
    exact False.elim (hr hl ((L.code_tag h1).trans (L.code_tag h2).symm))
  obtain ⟨a,aa,hh⟩ := ha
  obtain ⟨b,d,c,h,q⟩ := L.clock hr hp aa hh
  have he : f=h := by
    by_cases hf : f=h
    · exact hf
    have hne : f= !h := by cases f <;> cases h <;> simp_all
    rw [hne,Bool.not_not] at ho
    rw [hne] at hi
    exact False.elim ((L.follows q hl).2 (ho.trans hi.symm))
  subst f
  refine ⟨fun hl => (L.follows q hl).1,L.paired_slots q,?_⟩
  cases h
  · exact ⟨b,q.ab.2.2.1,q.bb.2,q.bb.1⟩
  · exact ⟨c,q.dc.2.2.1,q.cc.1,q.cc.2⟩

end LangtonsAnt.Ridge.Tape
