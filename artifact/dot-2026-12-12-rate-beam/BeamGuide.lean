import TipCode

/-!
# A shifted fresh half-plane with a finite exemption for earlier reads
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open EastExcursionReplay

def Guide (X : Int) (w : Point) (s t : State) :=
  Agrees (X+w.1) (translate w s) t

variable {X : Int} {s t : State} {w : Point} {P H : Nat}

theorem Guide.pose (h : Guide X w s t) :
    t.pos=(s.pos.1+w.1,s.pos.2+w.2) ∧ t.dir=s.dir := by
  have he : (w.1+s.pos.1,w.2+s.pos.2)=t.pos := h.1
  exact ⟨he.symm.trans (Prod.ext (Int.add_comm ..) (Int.add_comm ..)),h.2.1.symm⟩

theorem Guide.color (h : Guide X w s t) (hx : X≤s.pos.1) :
    s.board s.pos=t.board t.pos := by
  have he := read_of_agrees h (by unfold East translate addPoint;dsimp only;omega)
  simpa only [translate,subPoint_addPoint] using he

theorem Guide.next (h : Guide X w s t) (hc : s.board s.pos=t.board t.pos) :
    Guide X w (step s) (step t) := by
  have hh : (translate w s).board (translate w s).pos=t.board t.pos := by
    simpa only [translate,subPoint_addPoint] using hc
  have hd : turn ((translate w s).board (translate w s).pos) (translate w s).dir=
      turn (t.board t.pos) t.dir := by rw [hh,h.2.1]
  unfold Guide
  rw [←translate_step]
  refine ⟨?_,hd,?_⟩
  · change move _ _=move _ _
    rw [hd,h.1]
  intro p hp
  change flip _ _ p=flip _ _ p
  simp only [flip,h.1,h.2.2 _ hp]

/-- Reads of the first H ticks are equal by direct comparison; only
the following P positions must stay east of X. Earlier reads are free
to go arbitrarily far west, and no vertical bound is needed. -/
theorem Guide.lift (h : Guide X w s (run s P)) (hp : 0<P) (hw : 0≤w.1)
    (hc : ∀ i<H, readColor s i=readColor s (i+P))
    (he : ∀ i, H≤i → i<H+P → X≤(run s i).pos.1) (n : Nat) :
    (H≤n → X≤(run s n).pos.1) ∧ Guide X w (run s n) (run s (n+P)) ∧
    readColor s n=readColor s (n+P) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hx : H≤n → X≤(run s n).pos.1 := by
      intro hn
      by_cases hl : n<H+P
      · exact he n hn hl
      obtain ⟨ha,hb,_⟩ := ih (n-P) (by omega)
      have hp' := hb.pose.1
      rw [Nat.sub_add_cancel (by omega)] at hp'
      rw [hp'];dsimp only
      have := ha (by omega)
      omega
    have hh : Guide X w (run s n) (run s (n+P)) := by
      cases n with
      | zero => simpa only [Nat.zero_add,run_zero] using h
      | succ n =>
        obtain ⟨_,ha,hb⟩ := ih n (by omega)
        rw [show n+1+P=n+P+1 by omega]
        exact ha.next hb
    refine ⟨hx,hh,?_⟩
    by_cases hn : n<H
    · exact hc n hn
    exact hh.color (hx (by omega))

theorem Guide.pump (h : Guide X w s (run s P)) (hp : 0<P) (hw : 0≤w.1)
    (hc : ∀ i<H, readColor s i=readColor s (i+P))
    (he : ∀ i, H≤i → i<H+P → X≤(run s i).pos.1) :
    HighwayFrom s 0 P w ∧ ∀ i, readColor s i=readColor s (i+P) :=
  ⟨fun i _ => (h.lift hp hw hc he i).2.1.pose,fun i => (h.lift hp hw hc he i).2.2⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Guide.pose
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Guide.color
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Guide.next
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Guide.lift
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Guide.pump
