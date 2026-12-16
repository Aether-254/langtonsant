import SignPulseRecover

/-!
# Recovery at the actual physical entrance

The phase origin U is used in correctness statements but is NOT a
decoder argument. Translation may already hold at the first observation
time t, earlier than that origin.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode
open Delta (EndAt)

def Consecutive (n : Nat) : Prop :=
  ∀ a b, (∀ j, j<n → lag (a+j)=lag (b+j)) → a%104=b%104

theorem window (n : Nat) : Consecutive n ↔ 3≤n := by
  constructor
  · intro h
    by_cases hn : 3≤n
    · exact hn
    have he := h 14 15 (by
      intro j hj
      have : j=0 ∨ j=1 := by omega
      rcases this with rfl|rfl <;> decide)
    omega
  intro hn a b h
  exact minimum_spacing.2.2 _ _ (h 0 (by omega)) (h 2 (by omega))

variable {s : State} {U t p g D E : Nat} {v w : Point}

theorem shifted_phase (U t g : Nat) :
    (phase U t+g)%104=phase U (t+g) := by unfold phase;omega

theorem sample (hs : StandardHighwayFrom s U v) (h : HighwayFrom s t p w) (hp : 0<p)
    (hd : EndAt s t D) (he : EndAt s (t+g) E) :
    recover g (D-t) (E-(t+g)) (tag g (phase U t))=some (phase U t) := by
  have h' : HighwayFrom s (t+g) p w := fun i hi => h i (by omega)
  rw [Delta.unique hd (rewind hs h hp),Delta.unique he (rewind hs h' hp),
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,←shifted_phase,mod_lag]
  have hh := actual g (phase U t)
  rwa [Nat.mod_eq_of_lt (by unfold phase;omega : phase U t<104)] at hh

theorem raw (hs : StandardHighwayFrom s U v) (h : HighwayFrom s t p w) (hp : 0<p)
    (j : Nat) : readColor s (t+j)=standardColor (phase U t+j) := by
  have h' := Oblique.Clock.repeat_shift (Oblique.Clock.pull h hp hs.1) U
  rw [←h'.reads_periodic (by omega : t≤t+j),
      show t+j+104*U=U+(t+j+104*U-U) by omega,hs.2]
  unfold standardColor phase
  rw [show (t+j+104*U-U)%104=((t+(104-U%104))%104+j)%104 by omega]

theorem observe (hs : StandardHighwayFrom s U v) (h : HighwayFrom s t p w) (hp : 0<p)
    (hd : EndAt s t D) (he : EndAt s (t+g) E) (hg : ¬Bad (g%104)) :
    ∃ i, recover g (D-t) (E-(t+g)) 0=some i ∧
      i=phase U t ∧ ∀ j, readColor s (t+j)=standardColor (i+j) := by
  have ha := sample hs h hp hd he
  rw [no_tag hg] at ha
  exact ⟨_,ha,rfl,raw hs h hp⟩

theorem blank_samples (t : Nat) (ht : 9977≤t)
    (hd : EndAt blank t D) (he : EndAt blank (t+2) E) :
    recover 2 (D-t) (E-(t+2)) 0=some (phase 10000 t) := by
  have hh : HighwayFrom blank t 104 (-2,-2) :=
    fun i hi => Oblique.Clock.first_clock.shift i (by omega)
  have ha := sample Oblique.Clock.first_standard hh (by decide) hd he
  rwa [no_tag (by decide : ¬Bad (2%104))] at ha

end LangtonsAnt.SignTrace.Pulse.Decode
