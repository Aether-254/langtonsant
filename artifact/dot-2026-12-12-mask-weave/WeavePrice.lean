import ImprintCheck

/-!
# Every genuine rail has space for at least nine whole strides
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

open Span

variable {s : State} {p a : Nat} {x : Nat → Nat}

theorem gain (h : Rail s p a) (n : Nat) :
    (run s (tick p n)).pos.1=s.pos.1+↑(n*a) := by
  induction n with
  | zero => simp [tick_zero]
  | succ n ih =>
    rw [h.gain,ih,Nat.succ_mul]
    omega

theorem charge_finite (h : Rail s p a) (hf : FiniteSupport s.board) : 21*a≤p := by
  obtain ⟨xs,hx⟩ := hf
  let lo := -top (fun z => -z.1) xs
  let b := s.pos.1
  have hh (z : Point) (hz : s.board z=true) : lo≤z.1 ∧ z.1≤b := by
    have hs : -z.1≤top (fun q => -q.1) xs := (top_le.mp (Int.le_refl _)).2 z (hx _ hz)
    have ht := (h.posts 0).fresh 0 (Nat.le_refl 0) z
    rw [tick_zero] at ht
    have he : ¬s.pos.1≤z.1 := by
      intro hle
      have he' : s.board z=false := ht hle
      rw [hz] at he';contradiction
    unfold lo b
    omega
  let N := tick p 616
  have hc : 42*(width s lo b N-width s lo b 0)+2*min 147 (width s lo b 0)≤N+615 := by
    simpa only [Nat.zero_add] using forty_two_growth hh 0 N
  have hb : eastEnd s b 0=b := by simp [eastEnd,edge,b,run]
  have hg : s.pos.1+↑(616*a)≤eastEnd s b N := by
    rw [←gain h]
    exact (head s lo b N).2
  have hn := (edges_mono s lo b (Nat.zero_le N)).1
  have hi : westEnd s lo 0≤b := (head s lo b 0).1
  have ht : N=2*p*616 := rfl
  unfold width at hc
  change b+↑(616*a)≤_ at hg
  omega

/-- No support bound on the input rail is needed. Its physical code
    path supplies a finite reference seed with the same price. -/
theorem charge (h : Rail s p a) : 21*a≤p := by
  let f := seed p a (codes p a s 0)
  have hf : FiniteSupport f.toState.board := ⟨f.black,fun _ hp => of_decide_eq_true hp⟩
  exact charge_finite ((follows h).rail 0) hf

theorem broad (h : Rail s p a) : tick p 9≤window p a := by
  have hp := charge h
  have hh := Punch.ten h.price.1 hp
  have hm := Nat.mul_le_mul_left (2*(p-a)) hh
  rw [window_eq,tick]
  omega

theorem fits (h : Path (hop p a) x) : 2*p≤window p a := by
  have hh := broad (h.rail 0)
  unfold tick at hh
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.gain
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.charge_finite
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.charge
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.broad
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.fits
