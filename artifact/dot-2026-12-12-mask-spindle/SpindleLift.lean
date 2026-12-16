import SpindleStep

/-!
# Marked sources select canonical surviving vertices without encoding any extra board bits
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

open Punch.Bright Span

def start (v : View) (T : Nat) (m : List Bool) (i : Nat) :=
  run v.s (first T (anchor m) (half m.length) i)

def actual (v : View) (T : Nat) (m : List Bool) (i : Nat) :=
  encode m (start v T m i)

variable {m : List Bool} {v : View} {s t : State} {T i : Nat}

theorem source_step (v : View) (T : Nat) (m : List Bool) (i : Nat) :
    start v T m (i+1)=run (start v T m i) (2*half m.length) := by
  unfold start first
  rw [tick_succ,←run_add,Nat.add_assoc]

theorem encode_eq (m : List Bool) (h : ∀ n, readColor s n=readColor t n) :
    encode m s=encode m t := by
  rw [encode,encode,funext h]

theorem unroll {p a : Nat} (hr : Rail s p a) :
    Punch.Causal.expand p a (Punch.Causal.code p a s)=code p a s := by
  have he := Punch.Causal.restore_encoded hr 0 (window p a)
  have hd : (run s 0).dir=.east := Punch.Causal.east_post hr 0
  rw [hd,←List.range_eq_range'] at he
  unfold Punch.Causal.expand Punch.Causal.code
  rw [he,pack_map]
  rfl

theorem canonical_at (h : Pattern v T m) (hl : v.Legit)
    (hr : Rail (start v T m i) (half m.length) (fee m)) :
    decode m (actual v T m i)=code (half m.length) (fee m) (start v T m i) := by
  unfold actual decode start
  rw [restore_code h hl i]
  exact unroll hr

theorem copy_at (h : Pattern v T m) (hl : v.Legit)
    (hr : Rail (start v T m i) (half m.length) (fee m)) :
    Copy (start v T m i) (body m (actual v T m i)) := by
  rw [body,canonical_at h hl hr]
  exact project hr

theorem lift (h : Pattern v T m) (hl : v.Legit)
    (hr : ∀ i, Rail (start v T m i) (half m.length) (fee m)) :
    Path (advance m) (actual v T m) := by
  intro i
  have hc := copy_at h hl (hr i)
  apply advance_iff.mpr
  refine ⟨(encode_eq m hc.color).symm,?_,?_⟩
  · change encode m _=encode m (start v T m (i+1))
    rw [source_step]
    apply encode_eq
    intro n
    rw [read_at,read_at,hc.color]
  rw [canonical_at h hl (hr i),canonical_at h hl (hr (i+1)),source_step]
  exact rail_hop (hr i)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.source_step
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.encode_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.unroll
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.canonical_at
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.copy_at
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.lift
