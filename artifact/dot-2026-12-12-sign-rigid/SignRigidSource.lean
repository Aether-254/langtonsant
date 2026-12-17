import SignRigidSeed

/-!
# Conditional canonical transfer

No compactness assumption is used in this module. A raw seed prefix
must be available after the square probe has settled. In particular,
an actual standard read limit supplies such prefixes, but mere agreement
of equality patterns does not furnish a raw seed prefix.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

variable {s z : State} {t T : Nat}

theorem seed_read (i : Nat) : readColor highwaySeed.toState i=standardColor i := by
  simpa only [Nat.zero_add] using highwaySeed_standard.2 i

theorem align (hz : Cluster s z) (he : EventuallyStandard z) :
    Cluster s highwaySeed.toState := by
  obtain ⟨U,_,_,_,hh⟩ := he
  intro n B
  obtain ⟨i,hi,_,hx⟩ := hz (U+n) B
  refine ⟨i+U,by omega,trivial,?_⟩
  intro a ha
  rw [Nat.add_assoc,hx _ (by omega),hh,seed_read]

theorem canonical (he : EventuallyStandard s) : Cluster s highwaySeed.toState := by
  obtain ⟨U,_,_,_,hh⟩ := he
  intro n B
  refine ⟨U+104*B,by omega,trivial,?_⟩
  intro i hi
  rw [Nat.add_assoc,hh,seed_read,standardColor,standardColor,
    show (104*B+i)%104=i%104 by omega]

theorem settle (he : EventuallyStandard s) : Stable s 104 := by
  obtain ⟨_,_,_,h,_⟩ := he
  exact from_full (physical h)

theorem cut (hg : Guide highwaySeed.toState 208)
    (hr : Repeats s T 104) (ht : T≤t) (h : Seeded s highwaySeed.toState t 208) :
    StandardHighwayFrom s t (rotatePoint (run s t).dir (-2,-2)) := by
  have hp := launch (by omega) ht hr period_seed (by omega) h
  exact standard_of_trace fun i => (propagate hg hp h i).trans (seed_read i)

theorem marker_iff (hg : Guide highwaySeed.toState 208) :
    EventuallyStandard s ↔ Fixed s 104 4 ∧ Marker s highwaySeed.toState 208 := by
  constructor
  · intro h
    refine ⟨finite.mp (settle h) 4,?_⟩
    intro B
    obtain ⟨t,ht,_,he⟩ := canonical h 208 B
    exact ⟨t,ht,he⟩
  rintro ⟨⟨T,hT⟩,hm⟩
  obtain ⟨t,ht,he⟩ := hm T
  exact ⟨t,_,diagonal_rotated_southwest _,cut hg hT ht he⟩

theorem standard_limit (hg : Guide highwaySeed.toState 208)
    (hh : Fixed s 104 4) (hz : Cluster s z) (he : EventuallyStandard z) :
    EventuallyStandard s := by
  refine (marker_iff hg).mpr ⟨hh,?_⟩
  intro B
  obtain ⟨t,ht,_,hx⟩ := align hz he 208 B
  exact ⟨t,ht,hx⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
