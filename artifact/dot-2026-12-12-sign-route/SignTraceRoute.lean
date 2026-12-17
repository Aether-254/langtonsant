import SignRouteMotion

/-!
# Bursts and translating read limits

Each burst prices every admissible chronological route from the old
observations. Only the last corollaries use a period-104 bridge, and
they take that bridge as an explicit hypothesis to keep this module
independent of the numerical classifier.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral Bilateral.Trim Bilateral.Active LangtonsAnt.Onset.Cost

variable {s : State} {P T A D B a b i j m t K : Nat} {xs : List Nat}

def Burst (s : State) :=
  ∃ T K, 0<K ∧ ∀ L, ∃ b t, T≤b ∧ b+L≤t ∧
    ∀ p xs, T≤p → p≤b → Trace s p t xs → t-b<K*xs.length

theorem burst_iff : Burst s ↔ ¬Slow s := by
  constructor
  · rintro ⟨T,K,_,hk⟩ hs
    obtain ⟨L,hl⟩ := hs T K
    obtain ⟨b,t,hb,ht,hh⟩ := hk L
    obtain ⟨p,xs,hp,hp',hx,he⟩ := hl b t hb ht
    exact (Nat.not_le_of_lt (hh _ _ hp hp' hx)) he
  intro h
  apply Classical.byContradiction
  intro hb
  apply h
  intro T K
  by_cases hk : 0<K
  · apply Classical.byContradiction
    intro hn
    apply hb
    refine ⟨T,K,hk,?_⟩
    intro L
    apply Classical.byContradiction
    intro hu
    apply hn
    refine ⟨L,?_⟩
    intro b t he ht
    apply Classical.byContradiction
    intro hx
    apply hu
    refine ⟨b,t,he,ht,?_⟩
    intro p xs hp hp' hy
    exact Nat.lt_of_not_ge (fun hv => hx ⟨p,xs,hp,hp',hy,hv⟩)
  have he : K=0 := by omega
  subst K
  exact ⟨0,fun b t ht hl => ⟨b,_,ht,Nat.le_refl _,between s (by omega : b≤t),by simp⟩⟩

theorem free (hs : Supply s) (h : Stable s P) (hp : 0<P) (hu : Unlimited s) : Slow s := by
  obtain ⟨_,_,hh⟩ := fixed hs h hp hu
  exact slow hh

theorem Burst.supplied (hb : Burst s) (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    ∃ z, Cluster s z ∧ Supply z := by
  apply Classical.byContradiction
  intro hn
  exact burst_iff.mp hb (free hs h hp (fun z hz hf => hn ⟨z,hz,hf⟩))

theorem Burst.translated (hb : Burst s) (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    ∃ z U v, Cluster s z ∧ Supply z ∧ HighwayFrom z U P v := by
  obtain ⟨z,hh,hz⟩ := hb.supplied hs h hp
  obtain ⟨U,v,hv⟩ := hh.translation h (Bridge.supply.mp hz)
  exact ⟨z,U,v,hh,hz,hv⟩

theorem actual (hf : FiniteSupport s.board) (h : Stable s P) (hp : 0<P)
    {o : Point} (he : Peaks s o) :
    ∃ z U v, Cluster s z ∧ Supply z ∧ HighwayFrom z U P v :=
  (burst_iff.mpr he.not_slow).translated (Supply.of_finite hf) h hp

def Bridge104 (s : State) :=
  Stable s 104 → (∃ z, Cluster s z ∧ Supply z) → EventuallyStandard s

theorem standard_motion (he : EventuallyStandard s) (o : Point) :
    Stable s 104 ∧ Escapes s o := by
  obtain ⟨_,_,_,hh,_⟩ := he
  exact ⟨from_full (physical hh),translates hh (by omega) o⟩

theorem standard_iff (hs : Supply s) (hb : Bridge104 s) :
    EventuallyStandard s ↔ Stable s 104 ∧ Burst s := by
  constructor
  · intro he
    obtain ⟨hh,hp⟩ := standard_motion he (site s 0)
    exact ⟨hh,burst_iff.mpr hp.peaks.not_slow⟩
  rintro ⟨hh,hp⟩
  exact hb hh (hp.supplied hs hh (by omega))

theorem peaks_iff (hs : Supply s) (hb : Bridge104 s) (o : Point) :
    EventuallyStandard s ↔ Stable s 104 ∧ Peaks s o := by
  constructor
  · intro he
    obtain ⟨hh,hp⟩ := standard_motion he o
    exact ⟨hh,hp.peaks⟩
  rintro ⟨hh,hp⟩
  exact (standard_iff hs hb).mpr ⟨hh,burst_iff.mpr hp.not_slow⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route
