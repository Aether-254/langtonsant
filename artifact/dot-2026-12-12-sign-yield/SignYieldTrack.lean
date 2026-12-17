import SignYieldGap

/-!
# A full reset period leaves at most a bounded deficit

This direction needs no finite-ink assumption. In the converse all
three comparisons force a finite-active read limit, not necessarily
a translating source without a further bridge.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral Bilateral.Active Limit Limit.Age

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem close {x y : Nat} (h : y≤x+C) (hn : d*C≤n) : d*y≤d*x+n := by
  have hx := Nat.mul_le_mul_left d h
  rw [Nat.mul_add] at hx
  omega

theorem bounded (he : Equal s s T (T+P)) (hp : 0<P) (a : Nat) :
    ∃ C, (∀ b n, size s b n ≤ size s a n+C) ∧
      (∀ z, Cluster s z → ∀ b n, size z b n ≤ size s a n+C) := by
  obtain ⟨U,W,hb⟩ := base s hp
  have h := from_full he
  have hl := law h hp hb.bound
  refine ⟨(T-a)+(P-1)+(U+W),?_,?_⟩
  · intro b n
    have := trimmed he hp a n
    have := offset hp s a b n
    have := hb.cap b n
    omega
  intro z hz b n
  obtain ⟨r,hr⟩ := Limit.label hp hz
  rw [limit_pattern h hr]
  have := trimmed he hp a n
  have := offset hp s a (r+b) n
  have := (hl.squeeze (r+b) n).2
  omega

theorem follows (he : Equal s s T (T+P)) (hp : 0<P) (a : Nat) :
    Follows s a := by
  obtain ⟨C,hc,_⟩ := bounded he hp a
  intro d _ B
  exact ⟨B+d*C,by omega,fun b => ⟨b,Nat.le_refl _,close (hc b _) (by omega)⟩⟩

theorem tracks (he : Equal s s T (T+P)) (hp : 0<P)
    (hz : Cluster s z) (a b : Nat) : Tracks s z a b := by
  obtain ⟨C,_,hc⟩ := bounded he hp a
  intro d _ B
  exact ⟨B+d*C,by omega,close (hc z hz b _) (by omega)⟩

theorem at_slope (he : Equal s s T (T+P)) (hp : 0<P) (a : Nat) :
    AtSlope s P a := by
  intro d _ B
  let m := B+d*(T-a)
  have hw := trimmed he hp a (m*P)
  rw [blocks] at hw
  have := Nat.le_mul_of_pos_right m hp
  exact ⟨m,by unfold m;omega,close hw (by unfold m at *;omega)⟩

theorem finite_limit (hs : Supply s) (h : Stable s P) (hp : 0<P)
    (ho : Follows s a ∨ AtSlope s P a ∨ ∃ z b, Cluster s z ∧ Tracks s z a b) :
    ∃ z, Cluster s z ∧ Supply z := by
  apply Classical.byContradiction
  intro hn
  have hu : Unlimited s := fun z hz hh => hn ⟨z,hz,hh⟩
  obtain ⟨D,hd,hl⟩ := lost hs h hp hu
  obtain ⟨C,hc⟩ := hl a
  have hh := hc.deficit h hp
  rcases ho with hf|hf|⟨z,b,hz,hf⟩
  · exact hh.no_follows hd hf
  · exact hc.no_slope hd hp hf
  exact hh.no_tracks hd hz b hf

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
