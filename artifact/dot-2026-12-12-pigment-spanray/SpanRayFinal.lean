import SpanRayData
import SpanRayTwins

/-!
# Sharp radius-dependent read horizon

Let R ≥ 7. Uniform observation of the initial read prefix requires
52R+81 reads at even radii or 52R+71 reads at odd radii. In either
case the lower examples first disagree on the final read in that
prefix. Radius refers to initial support relative to the head.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial Fuse Meter
set_option maxHeartbeats 0
variable {R n c : Nat} {f g : FiniteState} {P : State → Prop}
    {s : State} {i : Fin 104}

def ColorJudge (P : State → Prop) (R n : Nat) :=
  ∃ test : List Bool → Bool, ∀ f : FiniteState, f.black.Nodup → Bounded f.toState R →
    (test (sample f.toState n)=true ↔ P f.toState)

def PoseJudge (P : State → Prop) (R n : Nat) :=
  ∃ test : Nat → Point → Direction → List Bool → Bool, ∀ f : FiniteState,
    f.black.Nodup → Bounded f.toState R →
    (test f.black.length f.pos f.dir (sample f.toState n)=true ↔ P f.toState)

theorem locks (big : 7≤R) (long : horizon R≤n) (old : Bounded s R) (w : Window s i n) :
    Signal s i := forced corners rays big long old w

theorem identifies (big : 7≤R) (long : horizon R≤n) (old : Bounded s R) :
    screen (sample s n)=true ↔ Immediate s := possible corners rays big long old

theorem last_read (big : 7≤R) (a : Bounded f.toState R) (b : Bounded g.toState R)
    (h : Twins (horizon R-1) c f g) :
    readColor f.toState (horizon R-1)≠readColor g.toState (horizon R-1) := by
  intro eq
  have e : sample f.toState (horizon R)=sample g.toState (horizon R) := by
    simp only [sample,List.map_inj_left,List.mem_range]
    intro k l
    by_cases x : k=horizon R-1
    · rw [x];exact eq
    exact h.same k (by omega)
  have y := (identifies big (Nat.le_refl _) a).mpr h.good
  rw [e] at y
  exact h.bad ((identifies big (Nat.le_refl _) b).mp y)

theorem pair (big : 7≤R) :
    ∃ c f g, 12≤c ∧ c≤23 ∧ Twins (horizon R-1) c f g ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      readColor f.toState (horizon R-1)≠readColor g.toState (horizon R-1) := by
  obtain ⟨k,a,b,l,u,t,x,y⟩ := hard big markers
  exact ⟨k,a,b,l,u,t,x,y,last_read big x y t⟩

theorem cutoff (big : 7≤R) (eq : ∀ u : FiniteState, P u.toState ↔ Immediate u.toState) :
    (ColorJudge P R n ↔ horizon R≤n) ∧ (PoseJudge P R n ↔ horizon R≤n) := by
  have up : horizon R≤n → ColorJudge P R n :=
    fun l => ⟨screen,fun u _ h => (identifies big l h).trans (eq u).symm⟩
  have extra : ColorJudge P R n → PoseJudge P R n := by
    rintro ⟨test,ok⟩
    exact ⟨fun _ _ _ => test,ok⟩
  have down : PoseJudge P R n → horizon R≤n := by
    rintro ⟨test,ok⟩
    by_cases e : horizon R≤n
    · exact e
    obtain ⟨_,x,y,_,_,w,a,b⟩ := hard big markers
    have t := w.shorten (m:=n) (by omega)
    have yes := (ok x t.left a).mpr ((eq x).mpr t.good)
    rw [t.sizeL,←t.sizeR,t.pos,t.dir,t.agree] at yes
    exact (t.bad ((eq y).mp ((ok y t.right b).mp yes))).elim
  exact ⟨⟨fun j => down (extra j),up⟩,⟨down,fun l => extra (up l)⟩⟩

theorem sharp (big : 7≤R) (n : Nat) :
    (ColorJudge Immediate R n ↔ horizon R≤n) ∧ (PoseJudge Immediate R n ↔ horizon R≤n) :=
  cutoff big (fun _ => Iff.rfl)

#print axioms locks
#print axioms identifies
#print axioms last_read
#print axioms pair
#print axioms cutoff
#print axioms sharp
end LangtonsAnt.Pigment.SpanRay
