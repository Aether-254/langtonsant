import SignReaderBuild

/-!
# Finite support of the decoder

All films, even invalid ones, give identical output rows whenever
they agree in the requested observation box. In a critical column
the change indicators need only offsets strictly below the larger
of the requested offset and the ambiguity bound.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}

variable {F G : Film} {l l' b₀ b₁ : Nat → Nat}

def Know (F G : Film) (L n : Nat) :=
  ∀ a k, 0<k → 4*k+1≤n → a+(4*k+2)≤L → F a k=G a k

def Agree (l l' : Nat → Nat) (L n : Nat) :=
  ∀ i, i+n≤L → l i=l' i

theorem launch_eq (hc : need n≤L) (h : Know F G L n) (hm : m+2≤n)
    (hr : (m+2)%4=1) (hl : Agree l l' L m) (hb : Agree b₀ b₁ L (m+1))
    (hi : i+(m+2)≤L) : launch F m l b₀ i=launch G m l' b₁ i := by
  have hw := Runway.cap hm hr
  apply row_eq
  intro a ha
  have ht : a+(m+3)≤L := by omega
  have hg : mass l b₀ a=mass l' b₁ a := by
    unfold mass
    rw [hb a (by omega),hb (a+1) (by omega),hb (a+2) (by omega),
      hl (a+1) (by omega),hl (a+2) (by omega)]
  have hx := h a ((m+1)/4) (by omega) (by omega) (by omega)
  unfold signal
  rw [hg,hx]

theorem next_eq (hc : need n≤L) (h : Know F G L n) (hm : m+2≤n)
    (hl : Agree l l' L m) (hb : Agree b₀ b₁ L (m+1)) :
    Agree (nextRow F m l b₀) (nextRow G m l' b₁) L (m+2) := by
  intro i hi
  have hx : bump l b₀ i=bump l' b₁ i := by
    unfold bump
    rw [hb (i+1) (by omega),hl (i+1) (by omega),hb i (by omega)]
  unfold nextRow
  by_cases hr : (m+2)%4=1
  · rw [ite_eq_left hr,ite_eq_left hr,launch_eq hc h hm hr hl hb hi,
      hb i (by omega),hx]
  rw [ite_eq_right hr,ite_eq_right hr,hx]

theorem locality (hc : need n≤L) (h : Know F G L n) (hm : m≤n) :
    Agree (build F m) (build G m) L m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact fun _ _ => rfl
    | 1 => exact fun _ _ => rfl
    | d+2 =>
      rw [build,build]
      exact next_eq hc h hm (ih d (by omega) (by omega))
        (ih (d+1) (by omega) (by omega))

def clip (F : Film) (L n : Nat) : Film :=
  fun a k => if 0<k ∧ 4*k+1≤n ∧ a+(4*k+2)≤L then F a k else false

theorem known (F : Film) (L n : Nat) : Know (clip F L n) F L n := by
  intro a k hk hn hl
  unfold clip
  rw [ite_eq_left ⟨hk,hn,hl⟩]

theorem clipped (s : State) (hc : need n≤L) (hm : m≤n) (hi : i+m≤L) :
    build (clip (reel s) L n) m i = size s i m :=
  (locality hc (known _ _ _) hm i hi).trans (answer s i m)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
