import PulseTrain

/-!
# Critical-gap density from a finite corner exclusion

Whenever a sequence of 127 starts has only singleton windows it either
forces a 105-step blank-corner train or raises a bounded progress
counter. Thus the critical length 21 also admits a density conclusion
conditional on the finite corner exclusion alone.
-/
namespace LangtonsAnt.FinitePassage.Pulse
open Span

def NoCorner : Prop :=
  ∀ (v : View) (t : Nat), v.Train t 5 → v.Legit → v.wide t →
    v.facing t=.east → v.facing (t+21)=.south → False

namespace View
variable {v : View} {t n : Nat}

theorem span_mono (v : View) {i j : Nat} (h : i≤j) : v.spanX i≤v.spanX j :=
  width_mono _ _ _ h

theorem progress_step (v : View) (h : v.front t) (hd : (v.facing t).horizontal=true) :
    v.spanX (t+1)=v.spanX t+1 := by
  have he := v.horizontal_crosses h hd
  have hn : newColumn v.s v.a v.b t=true := decide_eq_true he
  unfold spanX;rw [width_step,hn];rfl

private theorem pair_grows (p : v.Train t (n+2)) :
    v.spanX t+1≤v.spanX (t+22) := by
  by_cases h : (v.facing t).horizontal=true
  · rw [←v.progress_step p.first h];apply span_mono;omega
  have hd : (v.facing (t+21)).horizontal=true := by
    rw [horizontal_shift,Bool.eq_false_iff.mpr h];rfl
  have h₀ := v.span_mono (show t≤t+21 by omega)
  have h₁ := v.span_mono (show t+21+1≤t+22 by omega)
  have h₂ := v.progress_step p.tail.first hd
  omega

private theorem three_gains (p : v.Train t 6) :
    v.spanX t+3≤v.spanX (t+106) := by
  have h₀ := pair_grows p
  have h₁ := pair_grows p.tail.tail
  have h₂ := pair_grows p.tail.tail.tail.tail
  have h3 := v.span_mono (show t+22≤t+21+21 by omega)
  have h4 := v.span_mono (show t+21+21+22≤t+21+21+21+21 by omega)
  rw [show t+21+21+21+21+22=t+106 by omega] at h₂
  omega

def credit (v : View) (t : Nat) : Nat :=
  min 7 (min (v.spanX t) (v.yaw.spanX t)/3)

theorem credit_mono (v : View) {t u : Nat} (h : t≤u) : v.credit t≤v.credit u := by
  have hx := v.span_mono h
  have hy := v.yaw.span_mono h
  unfold credit;omega

private theorem spend (h : NoCorner) (hl : v.Legit) (T : Nat) :
    128+v.credit T ≤ score v.s v.a v.b v.c v.d T 21 127 + v.credit (T+127) := by
  obtain ⟨hg,hr⟩ := score_min v.s v.a v.b v.c v.d T 21 127
  have hm := v.credit_mono (show T≤T+127 by omega)
  by_cases he : score v.s v.a v.b v.c v.d T 21 127=127
  · obtain ⟨u,hu,hp⟩ := train_of_singletons v T (hr he)
    have hn : ¬v.wide (T+u) := by
      intro hw
      obtain ⟨w,t,p,h1,h2,h3,h4⟩ := hp.corner hl hw
      exact h w t p h1 h2 h3 h4
    have small (w : View) (p : w.Train (T+u) 6) :
        w.spanX T+3≤w.spanX (T+127) := by
      have h0 := w.span_mono (show T≤T+u by omega)
      have h1 := three_gains p
      have h2 := w.span_mono (show T+u+106≤T+127 by omega)
      omega
    have hx := small v hp
    have hy := small v.yaw hp.yaw
    have hx₀ := v.span_mono (show T≤T+u by omega)
    have hy₀ := v.yaw.span_mono (show T≤T+u by omega)
    unfold wide at hn
    unfold credit
    omega
  omega

theorem lower_score (h : NoCorner) (hl : v.Legit) (T N : Nat) :
    N+N/127+v.credit T ≤ score v.s v.a v.b v.c v.d T 21 N+v.credit (T+N) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<127
    · have h0 := (score_min v.s v.a v.b v.c v.d T 21 n).1
      have h1 := v.credit_mono (show T≤T+n by omega)
      omega
    have hs := spend h hl (T+(n-127))
    have hi := ih (n-127) (by omega)
    have he := score_add v.s v.a v.b v.c v.d T 21 (n-127) 127
    rw [show n-127+127=n by omega] at he
    rw [show T+(n-127)+127=T+n by omega] at hs
    omega

end View

theorem critical_count (h : NoCorner) {s : State} {a b c d : Int}
    (hl : InkRectangle s a b c d) (T N : Nat) :
    N/127+margin s a b c d T ≤ 642+2*quietCount s a b c d T 21 N := by
  let v : View := ⟨s,a,b,c,d⟩
  have hb := View.lower_score (v:=v) h hl T N
  have hh := score_cap hl T N
  change N+N/127+v.credit T≤score s a b c d T 21 N+v.credit (T+N) at hb
  have hc : v.credit (T+N)≤7 := Nat.min_le_left _ _
  omega

theorem critical_pause (h : NoCorner) {s : State} {a b c d : Int}
    (hl : InkRectangle s a b c d) (T : Nat) :
    ∃ j<81661, events s a b c d (T+j) 21=[] := by
  have hh := critical_count h hl T 81661
  apply Classical.byContradiction
  intro he
  have hz (N : Nat) (hn : N≤81661) : quietCount s a b c d T 21 N=0 := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [quietCount,ite_eq_right (fun h' => he ⟨n,by omega,h'⟩),ih (by omega)]
  have := hz 81661 (Nat.le_refl _)
  omega

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.View.lower_score
#print axioms LangtonsAnt.FinitePassage.Pulse.critical_count
#print axioms LangtonsAnt.FinitePassage.Pulse.critical_pause
