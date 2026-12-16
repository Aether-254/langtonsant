import QuietFiveStep

/-!
# The earlier profile cannot drop on an unselected query

If a view omits the head at its center, the exceptional lag
three is impossible. Even the top rank of every nonempty hue
therefore covers the next snapshot.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RangePower.Root.Phase (Hue hue part)
open RankUnion (View Sound Valid load count snapshot book mass)
open XorArea (support)
noncomputable section

def samples (s : State) (a : Nat) := book s [a,a+5]

variable {s : State} {a i : Nat} {e : View} {E : List View}

theorem survives (h : Sound s e) (hn : (run s e.time).pos∉e.sites)
    (C : Hue) (j : Nat) (hj : 0<j) (hm : j≤count e C) :
    RankUnion.bit s e C j (e.time+1)=1 := by
  obtain ⟨⟨t,hh⟩,hx⟩ := RankClip.each h.1 h.2 C hj hm
  have ht : RankClip.lag e.time (RankClip.phase s C)
      (RankArea.height s e.time (part C e.sites) j)≠3 :=
    fun he => hn (List.mem_filter.mp (hx he).1).1
  have := RankClip.alignment hh
  have := RankClip.endpoints hh
  have := hh.positive
  apply RankUnion.bit_one.mpr
  refine ⟨hj,hm,?_,?_⟩ <;> unfold RankClip.lag at * <;> omega

theorem retained (h : Valid s E) (he : e∈E) (hn : (run s e.time).pos∉e.sites) (C : Hue) :
    count e C≤load s E C (e.time+1) := by
  by_cases hp : 0<count e C
  · apply (RankUnion.stack h hp).mp
    exact RankUnion.mask_one.mpr ⟨e,he,survives (h e he) hn C _ hp (Nat.le_refl _)⟩
  omega

theorem valid (s : State) (a : Nat) : Valid s (samples s a) := RankUnion.valid_book _ _

theorem left (s : State) (a : Nat) (C : Hue) :
    load s (samples s a) C a=mass s C a :=
  RankUnion.observed (valid s a) (RankUnion.complete s (by simp : a∈[a,a+5]) C)

theorem right (s : State) (a : Nat) (C : Hue) :
    load s (samples s a) C (a+5)=mass s C (a+5) :=
  RankUnion.observed (valid s a) (RankUnion.complete s (by simp : a+5∈[a,a+5]) C)

theorem lower (hn : (run s a).pos∉support s a) (C : Hue) :
    mass s C a≤load s (samples s a) C (a+1) :=
  retained (valid s a) (e:=snapshot s a) (List.mem_cons_self ..) hn C

theorem upper (s : State) (a i : Nat) (C : Hue) :
    load s (samples s a) C i≤max (mass s C a) (mass s C (a+5)) := by
  have ht (t : Nat) : load s [snapshot s t] C i≤mass s C t := by
    rw [RankUnion.singleton (RankUnion.genuine _ _)]
    exact RankUnion.units (fun _ => by unfold RankClip.pulse;split <;> omega) _
  have hw (t : Nat) := RankUnion.single.mpr (RankUnion.genuine s t)
  change load s ([snapshot s a]++[snapshot s (a+5)]) C i≤_
  rw [RankUnion.merge (hw a) (hw (a+5))]
  have := ht a
  have := ht (a+5)
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankFive
