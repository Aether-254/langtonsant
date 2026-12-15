import MeterWhitelist

/-!
# Exact observation complexity for immediate cyclic behavior

A decision here may inspect a prefix of the *read colors*, not the
initial black list. Giving the count, position and heading as side
information does not improve the worst-case horizon. The pairs used
in the lower bound have precisely equal counts and poses.
-/
namespace LangtonsAnt.Pigment.Meter
open Fuse Seal
set_option maxHeartbeats 0
variable {f g : FiniteState} {n c cap : Nat} {s : State} {P : State → Prop}

def sample (s : State) (n : Nat) := (List.range n).map (readColor s)

def motif (i : Fin 104) (n : Nat) := (List.range n).map fun k => hue (i.val+k)

def screen (xs : List Bool) : Bool := xs == motif 12 xs.length || xs == motif 83 xs.length

theorem motif_iff (i : Fin 104) :
    sample s n=motif i n ↔ Window s i n := by
  simp only [sample,motif,List.map_inj_left,List.mem_range,Window]

theorem screen_iff (cap : f.black.length≤11) (le : 96≤n) :
    screen (sample f.toState n)=true ↔ Immediate f.toState := by
  have l : (sample f.toState n).length=n := by simp [sample]
  rw [screen,l,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,motif_iff,motif_iff,listed cap le]

theorem Twins.agree (h : Twins n c f g) :
    sample f.toState n=sample g.toState n := by
  simp only [sample,List.map_inj_left,List.mem_range]
  exact h.same

def ColorJudge (P : State → Prop) (cap n : Nat) :=
  ∃ test : List Bool → Bool, ∀ f : FiniteState, f.black.Nodup → f.black.length≤cap →
    (test (sample f.toState n)=true ↔ P f.toState)

def PoseJudge (P : State → Prop) (cap n : Nat) :=
  ∃ test : Nat → Point → Direction → List Bool → Bool, ∀ f : FiniteState,
    f.black.Nodup → f.black.length≤cap →
    (test f.black.length f.pos f.dir (sample f.toState n)=true ↔ P f.toState)

def Enough (cap n : Nat) : Prop := cap≤10 ∨ (cap=11 ∧ 96≤n)

theorem ColorJudge.pose (j : ColorJudge P cap n) : PoseJudge P cap n := by
  obtain ⟨test,h⟩ := j
  exact ⟨fun _ _ _ => test,h⟩

theorem Twins.exclude (h : Twins n c f g) (e : ∀ u : FiniteState, P u.toState ↔ Immediate u.toState)
    (le : c≤cap) : ¬PoseJudge P cap n := by
  rintro ⟨test,ok⟩
  have pos := (ok f h.left (h.sizeL ▸ le)).mpr ((e f).mpr h.good)
  rw [h.sizeL,←h.sizeR,h.pos,h.dir,h.agree] at pos
  exact h.bad ((e g).mp ((ok g h.right (h.sizeR ▸ le)).mp pos))

theorem cutoff (e : ∀ u : FiniteState, P u.toState ↔ Immediate u.toState) :
    (ColorJudge P cap n ↔ Enough cap n) ∧ (PoseJudge P cap n ↔ Enough cap n) := by
  have need : PoseJudge P cap n → Enough cap n := by
    intro j
    by_cases a : cap≤10
    · exact Or.inl a
    by_cases b : cap=11
    · right
      refine ⟨b,?_⟩
      by_cases l : 96≤n
      · exact l
      obtain ⟨_,_,q⟩ := eleven_twins
      exact ((q.shorten (m:=n) (by omega)).exclude e (cap:=cap) (by omega) j).elim
    obtain ⟨_,_,q⟩ := twelve_twins n
    exact (q.exclude e (cap:=cap) (by omega) j).elim
  have give : Enough cap n → ColorJudge P cap n := by
    rintro (a|⟨b,l⟩)
    · refine ⟨fun _ => false,?_⟩
      intro f _ le
      rw [e]
      constructor
      · intro u;contradiction
      rintro ⟨_,h⟩
      have z := h.eleven
      omega
    exact ⟨screen,fun f _ le => (screen_iff (by omega) l).trans (e f).symm⟩
  exact ⟨⟨fun q => need q.pose,give⟩,⟨need,fun a => (give a).pose⟩⟩

theorem threshold (cap n : Nat) :
    (ColorJudge Immediate cap n ↔ Enough cap n) ∧
    (PoseJudge Immediate cap n ↔ Enough cap n) := cutoff (fun _ => Iff.rfl)

#print axioms motif_iff
#print axioms screen_iff
#print axioms Twins.agree
#print axioms Twins.exclude
#print axioms cutoff
#print axioms threshold
end LangtonsAnt.Pigment.Meter
