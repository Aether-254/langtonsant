import PulseGeometry

/-!
# Uniform 21-step pauses from the finite checker

Charge the first 6,762 ticks separately. Either they already contain
quiet starts, or both spans have become large enough to receive the
full boundary discount. A common inequality interpolates the cases.
-/
namespace LangtonsAnt.FinitePassage.Pulse
open Span

theorem quiet_add (s : State) (a b c d : Int) (T B M N : Nat) :
    quietCount s a b c d T B (M+N)=
      quietCount s a b c d T B M+quietCount s a b c d (T+M) B N := by
  induction N with
  | zero => simp [quietCount]
  | succ n ih =>
    rw [←Nat.add_assoc]
    simp only [quietCount,←Nat.add_assoc T M n]
    omega

theorem quiet_mono (s : State) (a b c d : Int) (T B : Nat) {M N : Nat} (h : M≤N) :
    quietCount s a b c d T B M≤quietCount s a b c d T B N := by
  have he := quiet_add s a b c d T B M (N-M)
  rw [Nat.add_sub_of_le h] at he
  omega

private theorem warm_budget {u v r l M Q : Nat}
    (h : 6742≤Q+21*M) (hx : 42*(r-u)≤7377)
    (hy : 42*(l-v)≤7377) (he : r+l=u+v+M) :
    301≤min 147 r+min 147 l+min 7 (min r l/3)+2*Q := by
  omega

private theorem warm (v : View) (h : v.Legit) (T : Nat) :
    301≤margin v.s v.a v.b v.c v.d (T+6762)+v.credit (T+6762)+
      2*quietCount v.s v.a v.b v.c v.d T 21 6762 := by
  have hx := forty_two_growth (s:=v.s) (a:=v.a) (b:=v.b)
    (fun p hp => (h p hp).1) T 6762
  have hy := forty_two_growth (s:=v.yaw.s) (a:=v.c) (b:=v.d)
    (fun p hp => ((v.yaw_legit h) p hp).1) T 6762
  have hc := pause_cover v.s v.a v.b v.c v.d T 21 6742
  have hm := quiet_mono v.s v.a v.b v.c v.d T 21 (by decide : 6742≤6762)
  have he := event_change v.s v.a v.b v.c v.d T 6762
  apply warm_budget (u:=v.spanX T) (v:=v.yaw.spanX T)
    (M:=(events v.s v.a v.b v.c v.d T 6762).length)
  · change 6742≤_+21*(events v.s v.a v.b v.c v.d T 6762).length at hc
    omega
  · exact Nat.le_trans (Nat.le_add_right _ _) hx
  · exact Nat.le_trans (Nat.le_add_right _ _) hy
  exact he

variable {s : State} {a b c d : Int}

theorem uniform_count (h : NoCorner) (hl : InkRectangle s a b c d) (T N : Nat) :
    N≤254*quietCount s a b c d T 21 N+50195 := by
  by_cases hi : N<6762
  · omega
  let v : View := ⟨s,a,b,c,d⟩
  have hw := warm v hl T
  have hh := View.lower_score (v:=v) h hl (T+6762) (N-6762)
  have hs := score_cap hl (T+6762) (N-6762)
  have hc := quiet_add s a b c d T 21 6762 (N-6762)
  rw [show 6762+(N-6762)=N by omega] at hc
  have hk : v.credit (T+6762+(N-6762))≤7 := Nat.min_le_left _ _
  change 301≤margin s a b c d (T+6762)+v.credit (T+6762)+
    2*quietCount s a b c d T 21 6762 at hw
  change N-6762+(N-6762)/127+v.credit (T+6762) ≤
    score s a b c d (T+6762) 21 (N-6762)+v.credit (T+6762+(N-6762)) at hh
  omega

theorem quiet_start {T B N : Nat} (h : 0<quietCount s a b c d T B N) :
    ∃ j<N, events s a b c d (T+j) B=[] := by
  induction N with
  | zero => unfold quietCount at h;omega
  | succ n ih =>
    rw [quietCount] at h
    split at h
    · next he => exact ⟨n,by omega,he⟩
    obtain ⟨j,hj,hq⟩ := ih (by omega)
    exact ⟨j,by omega,hq⟩

theorem uniform_pause (h : NoCorner) (hl : InkRectangle s a b c d) (T : Nat) :
    ∃ j<50196, events s a b c d (T+j) 21=[] := by
  have hm := uniform_count h hl T 50196
  exact quiet_start (by omega)

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.quiet_add
#print axioms LangtonsAnt.FinitePassage.Pulse.uniform_count
#print axioms LangtonsAnt.FinitePassage.Pulse.uniform_pause
