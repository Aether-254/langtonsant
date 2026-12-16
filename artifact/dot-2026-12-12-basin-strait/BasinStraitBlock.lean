import BasinStraitSwitch

/-!
# The finite target bounds the number of table launches

The same physical western-sojourn invariant as Channel is used
with the profile-dependent option list. The western board need
not return to its former state, even on a spent pulse.
-/
namespace LangtonsAnt.Basin.Strait
open Grid Cone Spray
open Cape.Channel (Family Leg Stable Status Enter level first_entry first_status)

def Covers (s : State) (q : Bool) (m : Shape) (X Y : Int) (N : Nat)
    (I : Family) (i : Nat) (b : Bool) : Prop :=
  ∃ t, t≤N ∧ Leg s X i t ∧
    ∀ a c, (a,c)∈options q m b (level s Y t) → I (run s t).board a c

variable {s : State} {q b : Bool} {m : Shape} {X y : Int} {N i : Nat} {I : Family}

theorem Covers.later (e : Frame s q X y m)
    (he : X≤(run s N).pos.1) (hs : Stable X I) (h : Status s q X y i b)
    (hc : Covers s q m X (base 9 q y) N I i b) :
    ∃ j c, i<j ∧ j≤N ∧ Enter s X j ∧ Status s q X y j c ∧
      I (run s j).board (level s (base 9 q y) j) c := by
  obtain ⟨t,ht,⟨hlt,hx,hw⟩,hi⟩ := hc
  obtain ⟨j,hj,hc⟩ := hx.channel ht he
  obtain ⟨c,hc',ha⟩ := e.switch hc (h.right (Nat.le_of_lt hlt) hw)
  exact ⟨j,c,Nat.lt_trans hlt hc.later,hj,hc.back,ha,
    hs _ _ (fun _ hp => hc.retain hp) _ _ (hi _ _ hc')⟩

theorem blockade (e : Frame s q X y m)
    (he : X≤(run s N).pos.1) (I : Family) (hs : Stable X I)
    (init : ∀ h, h∈initial q m → I s.board h false)
    (step : ∀ i b, i≤N → Enter s X i → Status s q X y i b →
      I (run s i).board (level s (base 9 q y) i) b →
      Covers s q m X (base 9 q y) N I i b) : False := by
  obtain ⟨t,ht,hf⟩ := Spray.crossing e.trigger.edge.side he
  have hi := init _ (first_menu e hf)
  have hu : I (run s t).board (level s (base 9 q y) t) false := by
    apply hs _ _ _ _ _ hi
    intro p hp
    exact Cape.Channel.retain_board (t:=0) (fun i _ h => hf.2 i h) (Nat.zero_le _) hp
  have progress (k i : Nat) (b : Bool) (hk : i+k=N)
      (hx : Enter s X i) (hb : Status s q X y i b)
      (ha : I (run s i).board (level s (base 9 q y) i) b) : False := by
    induction k using Nat.strongRecOn generalizing i b with
    | ind k ih =>
      obtain ⟨j,c,hj,hm,hx',hb',ha'⟩ :=
        (step i b (by omega) hx hb ha).later e he hs hb
      exact ih (N-j) (by omega) j c (by omega) hx' hb' ha'
  exact progress (N-t) t false (by omega) (first_entry e.trigger.edge.side hf) (first_status e.bounce hf) hu

end LangtonsAnt.Basin.Strait
