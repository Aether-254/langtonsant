import ChartLocal

/-!
# Constructing bounded charts by cutting precisely the least cycle vertices
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

variable {f : Nat → Option Nat} {r b : Nat → Nat} {C i z y k : Nat}

theorem walk_lt (hf : Closed f C) (hz : z<C) (hw : walk f z i=some y) : y<C := by
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hw
    exact hz
  | succ i =>
    rw [walk] at hw
    cases he : walk f z i with
    | none => rw [he] at hw;contradiction
    | some w =>
      rw [he,Option.bind_some] at hw
      exact (hf w y hw).2

theorem tip_at (hf : Closed f C) (hc : 0<C)
    (he : f z=some y) (hp : pivot f C z=true) : tip f C y=z := by
  obtain ⟨k,hz⟩ := (head_iff hf).mp hp
  obtain ⟨ht,hs⟩ := arrives hf hc y
  have hw : walk f z (depth f C y+1)=some (tip f C y) := by
    rw [walk_next,he,Option.bind_some,ht]
  obtain ⟨x,hx,hy,_⟩ := circuit_iff.mp (rotate hz.1 hw)
  have hu : f (tip f C y)=some (x 1) := hy ▸ hx 0
  have hh : pivot f C (tip f C y)=true := by
    unfold trim at hs
    split at hs
    · assumption
    rw [hu] at hs;contradiction
  obtain ⟨j,hj⟩ := (head_iff hf).mp hh
  rw [Turns.loop_mod hz.1.2.1 (depth f C y+1)] at hw
  exact (only_head hz hj (Nat.mod_lt _ hz.1.1) hw).symm

theorem build (hf : Closed f C) (hc : 0<C) : Guide f (depth f C) (tip f C) := by
  intro z
  have hm := (measure hf hc z).2
  unfold Local
  cases he : f z with
  | none =>
    have hd : depth f C z=0 := by simpa [trim,he] using hm
    exact ⟨hd,by simp [tip,hd,walk]⟩
  | some y =>
    cases hp : pivot f C z with
    | false =>
      have hd : depth f C z=depth f C y+1 := by simpa [trim,hp,he] using hm
      simp only [ite_eq_right (by omega : depth f C z≠0)]
      exact ⟨hd,by rw [tip,hd,walk_next,he,Option.bind_some,(arrives hf hc y).1];rfl⟩
    | true =>
      have hd : depth f C z=0 := by simpa [trim,hp] using hm
      simp [hd,tip_at hf hc he hp]
      simp [tip,hd,walk]

theorem bounded (hf : Closed f C) (hc : 0<C) (hz : z<C) :
    depth f C z<C ∧ tip f C z<C :=
  ⟨(measure hf hc z).1,walk_lt hf hz (arrives hf hc z).1⟩

theorem canonical (hf : Closed f C) (hc : 0<C) :
    Claim f (depth f C) z k ↔ Head f z k := by
  have hg := build hf hc
  constructor
  · intro ht
    have hl := circuit hg ht
    obtain ⟨hr,y,he,_⟩ := ht
    have hm := (measure hf hc z).2
    have hp : pivot f C z=true := by
      cases hh : pivot f C z with
      | false => simp [trim,hh,he,hr] at hm
      | true => rfl
    obtain ⟨_,_,hb⟩ := (head_iff hf).mp hp
    exact ⟨hl,hb⟩
  intro hz
  have hp := (head_iff hf).mpr ⟨k,hz⟩
  have hd : depth f C z=0 := by simpa [trim,hp] using (measure hf hc z).2
  have ht := (selected hg hz.1).2.2
  rwa [halt hg hd] at ht

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.walk_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.tip_at
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.build
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.bounded
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.canonical
