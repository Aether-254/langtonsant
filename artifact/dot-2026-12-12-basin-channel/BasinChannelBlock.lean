import BasinChannelOptions

/-!
# Soundness of a return-closed finite table

An invariant need not describe any board to the west. A verified
launch keeps the pose in the eastern half-plane until its certified
exit, then covers every permitted option, on the unchanged eastern
part of the board. The observed target gives a finite bound on the
induction even when the western sojourn lengths are not bounded.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone Spray

abbrev Family := Board → Int → Bool → Prop

def Leg (s : State) (X : Int) (i t : Nat) : Prop :=
  i<t ∧ Exit s X t ∧ ∀ r, i≤r → r<t → X≤(run s r).pos.1

def Covers (s : State) (q : Bool) (X Y : Int) (N : Nat)
    (I : Family) (i : Nat) (b : Bool) : Prop :=
  ∃ t, t≤N ∧ Leg s X i t ∧
    ∀ a c, (a,c)∈options q b (level s Y t) → I (run s t).board a c

def Stable (X : Int) (I : Family) : Prop :=
  ∀ u v : Board, (∀ p, X≤p.1 → u p=v p) → ∀ a b, I u a b → I v a b

variable {s : State} {q b : Bool} {X y : Int} {N i : Nat} {I : Family}

theorem Covers.later (e : Single s q X y) (u : Bounce s q X y)
    (he : X≤(run s N).pos.1) (hs : Stable X I) (h : Status s q X y i b)
    (hc : Covers s q X (base 9 q y) N I i b) :
    ∃ j c, i<j ∧ j≤N ∧ Enter s X j ∧ Status s q X y j c ∧
      I (run s j).board (level s (base 9 q y) j) c := by
  obtain ⟨t,ht,⟨hlt,hx,hw⟩,hi⟩ := hc
  obtain ⟨j,hj,hc⟩ := hx.channel ht he
  obtain ⟨c,hc',ha⟩ := hc.switch e u (h.right (Nat.le_of_lt hlt) hw)
  exact ⟨j,c,Nat.lt_trans hlt hc.later,hj,hc.back,ha,
    hs _ _ (fun _ hp => hc.retain hp) _ _ (hi _ _ hc')⟩

theorem blockade (e : Single s q X y) (u : Bounce s q X y)
    (he : X≤(run s N).pos.1) (I : Family) (hs : Stable X I)
    (init : ∀ h, h∈initial q → I s.board h false)
    (step : ∀ i b, i≤N → Enter s X i → Status s q X y i b →
      I (run s i).board (level s (base 9 q y) i) b →
      Covers s q X (base 9 q y) N I i b) : False := by
  obtain ⟨t,ht,hf⟩ := Spray.crossing e.edge.side he
  have hi := init _ (first_menu e u hf)
  have hu : I (run s t).board (level s (base 9 q y) t) false := by
    apply hs _ _ _ _ _ hi
    intro p hp
    exact retain_board (t:=0) (fun i _ h => hf.2 i h) (Nat.zero_le _) hp
  have progress (k i : Nat) (b : Bool) (hk : i+k=N)
      (hx : Enter s X i) (hb : Status s q X y i b)
      (ha : I (run s i).board (level s (base 9 q y) i) b) : False := by
    induction k using Nat.strongRecOn generalizing i b with
    | ind k ih =>
      obtain ⟨j,c,hj,hm,hx',hb',ha'⟩ :=
        (step i b (by omega) hx hb ha).later e u he hs hb
      exact ih (N-j) (by omega) j c (by omega) hx' hb' ha'
  exact progress (N-t) t false (by omega) (first_entry e.edge.side hf) (first_status u hf) hu

end LangtonsAnt.Basin.Cape.Channel
