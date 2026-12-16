import BrightPair

/-!
# Mark indexing at every launch, and the exact clipped union of white pairs
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

def mark (m : List Bool) (i : Nat) := atBit m (anchor m+i)

def glowing (m : List Bool) (i : Nat) :=
  mark m i || (decide (0<i) && mark m (i-1))

def panelSize (m : List Bool) := window (half m.length) (fee m)

def fixed (m : List Bool) := (List.range (panelSize m)).filter (glowing m)

variable {v : View} {m : List Bool} {T i j u : Nat}

theorem fixed_iff : i∈fixed m ↔
    i<panelSize m ∧ ∃ j, mark m j=true ∧ (i=j ∨ i=j+1) := by
  rw [fixed,List.mem_filter,List.mem_range,glowing,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro (h|⟨hi,h⟩)
    · exact ⟨i,h,.inl rfl⟩
    exact ⟨i-1,h,.inr (by omega)⟩
  rintro ⟨j,h,hj⟩
  rcases hj with rfl|rfl
  · exact .inl h
  exact .inr ⟨by omega,h⟩

theorem after_mark (h : Pattern v T m) (hl : v.Legit) (u : Nat)
    (hm : mark m j=true) :
    let U := first T (anchor m) (half m.length) u
    readColor (run v.s U) j=false ∧ readColor (run v.s U) (j+1)=false := by
  let p := half m.length
  let d := anchor m
  let A := T+(d+j)+tick p (p+u)
  have hn : m.length∣tick p (p+u) :=
    Nat.dvd_trans (half_dvd m.length) (Nat.dvd_mul_right _ _)
  have hf : v.front A := by
    change lamp v (T+(d+j)+tick p (p+u))=true
    rw [Nat.add_assoc,h]
    exact ((cyclic m).of_dvd hn _).trans hm
  have he : first T d p u+j=A+1 := by
    unfold first launch A
    rw [tick_add]
    omega
  change readColor (run v.s (first T d p u)) j=false ∧
    readColor (run v.s (first T d p u)) (j+1)=false
  rw [read_at,read_at,←Nat.add_assoc,he]
  exact record_whites hl hf

theorem at_fixed (h : Pattern v T m) (hl : v.Legit) (u : Nat) (hi : i∈fixed m) :
    readColor (run v.s (first T (anchor m) (half m.length) u)) i=false := by
  obtain ⟨_,j,hj,he⟩ := fixed_iff.mp hi
  rcases he with rfl|rfl
  · exact (after_mark h hl u hj).1
  exact (after_mark h hl u hj).2

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.fixed_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.after_mark
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.at_fixed
