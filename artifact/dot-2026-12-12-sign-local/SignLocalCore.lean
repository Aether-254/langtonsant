import SignLocalRoster

/-!
# A simultaneous persistent core and the two ends of a long link

For each fixed bound the core eventually accounts for every return
below that bound. That start can depend on the chosen bound. The
positive lines themselves, being finite, do have one common start.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

structure Core (s : State) (P T W : Nat) : Prop where
  bound : ∀ r d, Line s P r d → d≤W
  live : ∀ i d, T≤i → Line s P (i%P) d → Hit s i d
  exact : ∀ i d, T≤i → 0<d → d≤W → Hit s i d → Line s P (i%P) d

def Sink (s : State) (P r : Nat) := ∀ t, ¬Arc s P r t
def Source (s : State) (P r : Nat) := ∀ t, ¬Arc s P t r

structure Next (s : State) (i j : Nat) : Prop where
  order : i<j
  same : (run s i).pos=(run s j).pos
  clear : ∀ k, i<k → k<j → (run s k).pos≠(run s i).pos

variable {s : State} {P T W i j n : Nat}

theorem width (s : State) (P : Nat) :
    ∃ W, ∀ r d, Line s P r d → d≤W := by
  obtain ⟨L,_,_,hl⟩ := lines s (Nat.one_dvd P) (Nat.one_dvd _)
  by_cases h : L.map Prod.snd=[]
  · refine ⟨0,?_⟩
    intro r d hd
    have he : d∈L.map Prod.snd := List.mem_map.mpr ⟨_,(hl r d).mpr hd,rfl⟩
    simp [h] at he
  exact ⟨(L.map Prod.snd).max h,fun r d hd => List.le_max_of_mem (l:=L.map Prod.snd)
    (List.mem_map.mpr ⟨_,(hl r d).mpr hd,rfl⟩)⟩

theorem core (h : Stable s P) (hp : 0<P) : ∃ T W, Core s P T W := by
  obtain ⟨W,hw⟩ := width s P
  obtain ⟨T,ht⟩ := window_lines h hp (W+1)
  exact ⟨T,W,hw,fun i d hi hd => (ht i d hi hd.2.1
    (Nat.lt_succ_of_le (hw _ _ hd))).mpr hd,fun i d hi hd hn =>
      (ht i d hi hd (Nat.lt_succ_of_le hn)).mp⟩

theorem desert (h : Stable s P) (hp : 0<P) (hc : Core s P T W) (n : Nat) :
    ∃ U, ∀ i d, U≤i → W<d → d≤n → ¬Hit s i d := by
  obtain ⟨U,hu⟩ := window_lines h hp (n+1)
  exact ⟨U,fun _ _ hi hd hn he => Nat.not_le_of_lt hd
    (hc.bound _ _ ((hu _ _ hi (by omega) (by omega)).mp he))⟩

theorem ends (hc : Core s P T W) (hi : T≤i) (hn : Next s i j) (hg : W<j-i) :
    Sink s P (i%P) ∧ Source s P (j%P) := by
  have ho := hn.order
  constructor
  · rintro _ ⟨d,hd,_⟩
    have hb := hc.bound _ _ hd
    have hs := hd.2.1
    exact hn.clear (i+d) (by omega) (by omega) (hc.live i d hi hd)
  rintro r ⟨d,hd,he⟩
  have hb := hc.bound _ _ hd
  have hs := hd.2.1
  have hx : (j-d)%P=r := by
    have hh := cancel (show (j-d+d)%P=(r+d)%P by rw [show j-d+d=j by omega,he])
    rwa [Nat.mod_eq_of_lt hd.1] at hh
  have hh := hc.live (j-d) d (by omega) (by rwa [hx])
  rw [Hit,Delta.Same,show j-d+d=j by omega] at hh
  exact hn.clear (j-d) (by omega) (by omega) (hh.symm.trans hn.same.symm)

end LangtonsAnt.SignTrace.Grid.Local
