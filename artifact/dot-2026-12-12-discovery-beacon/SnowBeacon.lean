import SnowJetty

/-!
# Maximum query length under a repeat cap

All initial black sites count, whether or not they are queried.
There is no restriction on the initial head or heading and no
common seed is imposed for the different budgets.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Beacon
open Survey Surf

def Fits (B R N : Nat) : Prop :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧ N≤reach f.toState N+R

def Last (B R H : Nat) : Prop := Fits B R H ∧ ∀ N, Fits B R N → N≤H

def upper (B R : Nat) := (11*R+10*B+23)/4

variable {B R N M V H K : Nat}

theorem Fits.earlier (h : Fits B R N) (hm : M≤N) : Fits B R M := by
  obtain ⟨f,hd,hb,hv⟩ := h
  have := Harbor.truncate f.toState M N
  exact ⟨f,hd,hb,by omega⟩

theorem Fits.later (h : Fits B R N) (k : Nat) : Fits B (R+k) (N+k) := by
  obtain ⟨f,hd,hb,hv⟩ := h
  have := Harbor.truncate f.toState (N+k) N
  exact ⟨f,hd,hb,by omega⟩

theorem Fits.bound (h : Fits B R N) : N≤upper B R := by
  obtain ⟨f,hd,hb,hv⟩ := h
  have := Glaze.finite (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) N
  unfold upper
  omega

theorem exists_last (B R : Nat) : ∃ H, Last B R H := by
  have h₀ : Fits B R 0 := by
    obtain ⟨f,hd,hb,_⟩ := Harbor.lower B 0 (by omega)
    exact ⟨f,hd,hb,Nat.zero_le _⟩
  have he : ∃ n, ¬Fits B R n := by
    refine ⟨upper B R+1,fun h => ?_⟩
    exact Nat.not_succ_le_self _ h.bound
  obtain ⟨n,hn,hp⟩ := exists_first_nat (fun n => ¬Fits B R n) he
  cases n with
  | zero => exact (hn h₀).elim
  | succ k =>
    refine ⟨k,Classical.byContradiction (hp k (by omega)),?_⟩
    intro m hm
    exact Nat.le_of_not_gt (fun h => hn (hm.earlier h))

theorem Last.classify (h : Last B R H) : Fits B R N ↔ N≤H :=
  ⟨h.2 _,h.1.earlier⟩

theorem Last.unique (h : Last B R H) (k : Last B R K) : H=K :=
  Nat.le_antisymm (k.2 _ h.1) (h.2 _ k.1)

theorem Last.step (h : Last B R H) (k : Last B (R+N) K) : H+N≤K :=
  k.2 _ (h.1.later N)

theorem Last.stops (h : Last B R H) (f : FiniteState)
    (hd : f.black.Nodup) (hb : f.black.length=B) :
    reach f.toState (H+1)+R≤H := by
  apply Nat.le_of_not_gt
  intro hh
  exact Nat.not_succ_le_self _ (h.2 (H+1) ⟨f,hd,hb,hh⟩)

theorem Last.forced (h : Last B R H) (f : FiniteState)
    (hd : f.black.Nodup) (hb : f.black.length=B)
    (hf : H≤reach f.toState H+R) :
    reach f.toState H+R=H ∧ reach f.toState (H+1)=reach f.toState H ∧
      Survey.fresh f.toState H=false := by
  have he := h.stops f hd hb
  have ht := Harbor.truncate f.toState (H+1) H
  refine ⟨by omega,by omega,?_⟩
  by_cases hg : Survey.fresh f.toState H=true
  · have hg' : reach f.toState (H+1)=reach f.toState H+1 := by
      unfold reach
      rw [advance,hg]
      rfl
    omega
  exact Bool.eq_false_iff.mpr hg

theorem Last.plateau (h : Last B R H) :
    R≤H ∧ Wins B H (H-R) ∧ Wins B (H+1) (H-R) := by
  obtain ⟨f,hd,hb,hf⟩ := h.1
  obtain ⟨he,ht,_⟩ := h.forced f hd hb hf
  refine ⟨by omega,⟨⟨f,hd,hb,by omega⟩,?_⟩,⟨f,hd,hb,by omega⟩,?_⟩
  · intro g hg hl
    have := h.stops g hg hl
    have := Harbor.truncate g.toState (H+1) H
    omega
  intro g hg hl
  have := h.stops g hg hl
  omega

theorem iff_plateau : Last B R H ↔
    R≤H ∧ Wins B H (H-R) ∧ Wins B (H+1) (H-R) := by
  refine ⟨Last.plateau,?_⟩
  rintro ⟨hr,⟨⟨f,hd,hb,hf⟩,_⟩,ht⟩
  refine ⟨⟨f,hd,hb,by omega⟩,?_⟩
  intro n hn
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨g,hg,hl,hh⟩ := hn.earlier (show H+1≤n from h)
  have := ht.2 g hg hl
  omega

theorem flat (h : Wins B H V) (h' : Wins B (H+1) V) : Last B (H-V) H := by
  obtain ⟨f,_,_,he⟩ := h.1
  have := Winding.size f.toState H
  exact iff_plateau.mpr ⟨by omega,by rw [show H-(H-V)=V by omega];exact ⟨h,h'⟩⟩

#print axioms Fits.earlier
#print axioms Fits.later
#print axioms Fits.bound
#print axioms exists_last
#print axioms Last.classify
#print axioms Last.unique
#print axioms Last.step
#print axioms Last.forced
#print axioms Last.plateau
#print axioms iff_plateau
#print axioms flat
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Beacon

/-!
# Direct inverse brackets near the rail edge

The d=3 interval has width two: the unresolved forward phases
seven and eight can both affect the inverse. We do not select
one value in either of the unresolved cases.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Beacon
open Survey Surf

def low (d : Nat) := if d<2 then d else d+3

def high (d : Nat) := 11*d/4

def elbows (B R : Nat) := (2*B+2-R)/4

def phase (B R : Nat) := R+1+4*elbows B R-2*B

variable {B R H d k : Nat}

theorem bracket (h : Last B R H) (hb : budget k≤B) (hd : d≤3)
    (he : R+1+4*k=2*B+d) :
    Jetty.startAt B k+low d≤H ∧ H≤Jetty.startAt B k+high d := by
  obtain ⟨ht,hh,f,hf,hl,hv⟩ := Jetty.end0 hb
  have hu := h.1.bound
  unfold upper at hu
  refine ⟨?_,by unfold high;omega⟩
  by_cases hs : d<2
  · have hi := Harbor.truncate f.toState (Jetty.startAt B k+d) (Jetty.startAt B k)
    rw [low,ite_eq_left hs]
    exact h.2 _ ⟨f,hf,hl,by omega⟩
  obtain ⟨g,hg,hm,hw⟩ := Jetty.end5 hb
  have hi := Harbor.truncate g.toState (Jetty.startAt B k+(d+3)) (Jetty.startAt B k+5)
  rw [low,ite_eq_right hs]
  exact h.2 _ ⟨g,hg,hm,by omega⟩

theorem chart (h : Last B R H) (hb : budget k≤B) (hd : d≤3)
    (he : R+1+4*k=2*B+d) :
    let n := Jetty.startAt B k
    (d=0 ∧ H=n) ∨ (d=1 ∧ n+1≤H ∧ H≤n+2) ∨
    (d=2 ∧ H=n+5) ∨ (d=3 ∧ n+6≤H ∧ H≤n+8) := by
  have hh := bracket h hb hd he
  unfold low high at hh
  dsimp only
  split at hh <;> omega

theorem locate (hr : R≤2*B+2) :
    phase B R≤3 ∧ R+1+4*elbows B R=2*B+phase B R := by
  unfold phase elbows
  omega

theorem direct (h : Last B R H) (hr : R≤2*B+2) (hb : budget (elbows B R)≤B) :
    let d := phase B R
    let n := Jetty.startAt B (elbows B R)
    n+low d≤H ∧ H≤n+high d ∧ high d≤low d+2 ∧ (d%2=0 → H=upper B R) := by
  obtain ⟨hd,he⟩ := locate hr
  obtain ⟨hl,hu⟩ := bracket h hb hd he
  have ht := (Jetty.end0 hb).1
  refine ⟨hl,hu,?_⟩
  unfold low at hl
  unfold high at hu
  unfold upper high low
  by_cases hx : phase B R<2
  · rw [ite_eq_left hx] at hl ⊢;omega
  rw [ite_eq_right hx] at hl ⊢;omega

theorem pinned (hr : R≤2*B+2) (hb : budget (elbows B R)≤B) (ho : R%2=1) :
    Last B R (upper B R) := by
  obtain ⟨H,h⟩ := exists_last B R
  have he := (direct h hr hb).2.2.2
  have hh := (locate hr).2
  rw [←he (by omega)]
  exact h

#print axioms bracket
#print axioms chart
#print axioms locate
#print axioms direct
#print axioms pinned
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Beacon
