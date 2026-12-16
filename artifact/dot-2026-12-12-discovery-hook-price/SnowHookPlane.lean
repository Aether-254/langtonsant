import SnowHook
import SnowClear
import SnowPalm

/-!
# The extra discovery vertex at fourteen initial marks

The all-fresh vertex is (39,39), not (40,40). A physical
single-return witness supplies (43,42). Between slopes 2/3 and
3/4 this is the sole maximizing time-volume pair.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Helix
open Survey
open Tiny (Realized Best)

variable {B p q n V : Nat}

theorem returned (h : 4≤B) (ht : B≤15) : Realized B (z B+3) (z B+2) := by
  obtain ⟨f,hf,hb,hv,_⟩ := Spiral.Twin.Hook.short h (.inl ht)
  unfold z
  rw [ite_eq_right (show B≠0 by omega)]
  exact ⟨f,hf,hb,hv⟩

theorem return_face (h : 4≤B) (ht : B≤15) (hf : ¬Square.Fine B)
    (hq : 0<q) (hl : 3*p=2*q) : Best B p q (z B+3) (z B+2) := by
  rw [broad_face (by omega) ht hf hq hl]
  refine ⟨returned h ht,?_⟩
  unfold z Rise.time Rise.count Rise.index
  unfold Square.Fine at hf
  rw [ite_eq_right (show B≠0 by omega)]
  split <;> (by_cases hb : B=13 ∨ B=15)
  all_goals first | exact ⟨2,by omega,by omega,by omega⟩ | exact ⟨4,by omega,by omega,by omega⟩

def freshEnd (B : Nat) := if B=14 then 39 else z B

theorem diagonal15 (hb : B≤15) : Realized B n n ↔ n≤freshEnd B := by
  unfold freshEnd
  split
  next he =>
    subst B
    exact Glaze.Clear.fourteen
  next he =>
    by_cases hh : B=15
    · exact all_fresh (by unfold Settled;omega)
    exact diagonal (through_thirteen (by omega))

namespace Fourteen

theorem fresh : Realized 14 39 39 := Glaze.Clear.fourteen.mpr (Nat.le_refl _)
theorem single : Realized 14 43 42 := returned (by decide : 4≤14) (by decide)

theorem walls (h : Realized 14 n V) :
    3*V≤2*n+40 ∧ 4*V≤3*n+39 ∧
    (4*V=3*n+39 ↔ (n=39 ∧ V=39) ∨ (n=43 ∧ V=42)) := by
  have he : 3*V≤2*n+40 := line (by decide : 0<14) (by decide) h
  have hv : V≤n := by obtain ⟨f,_,_,rfl⟩ := h;exact Tiny.size _ _
  have hx : V=n → n≤39 := by
    intro e
    rw [e] at h
    exact Glaze.Clear.fourteen.mp h
  omega

theorem bridge (hq : 0<q) (hl : 2*q≤3*p) (hu : 4*p≤3*q) (h : Realized 14 n V) :
    q*V+p*43≤p*n+q*42 ∧
    (q*V+p*43=p*n+q*42 ↔
      n=43 ∧ V=42 ∨ (2*q=3*p ∧ 3*V=2*n+40) ∨ (4*p=3*q ∧ n=39 ∧ V=39)) := by
  obtain ⟨ha,hb,hc⟩ := walls h
  have hg := Square.sandwich (t:=43) (m:=42) (n:=n) (V:=V) (by decide : 0<3)
    (by decide : 0<4) hq hl hu (by omega) (by omega)
  rw [hg.2]
  exact ⟨hg.1,by omega⟩

theorem high (hq : 0<q) (hl : 3*q≤4*p) (hu : p≤q) (h : Realized 14 n V) :
    q*V+p*39≤p*n+q*39 ∧
    (q*V+p*39=p*n+q*39 ↔
      n=39 ∧ V=39 ∨ (3*q=4*p ∧ n=43 ∧ V=42) ∨ (p=q ∧ V=n)) := by
  obtain ⟨_,hb,hc⟩ := walls h
  have hv : V≤n := by obtain ⟨f,_,_,rfl⟩ := h;exact Tiny.size _ _
  have hg := Square.sandwich (t:=39) (m:=39) (n:=n) (V:=V) (by decide : 0<4)
    (by decide : 0<1) hq hl (show 1*p≤1*q by omega) (by omega) (by omega)
  rw [hg.2]
  exact ⟨hg.1,by omega⟩

theorem ties (hq : 0<q) (hl : 2*q≤3*p) (hu : 4*p≤3*q) :
    Best 14 p q n V ↔
      n=43 ∧ V=42 ∨ (2*q=3*p ∧ Realized 14 n V ∧ 3*V=2*n+40) ∨
      (4*p=3*q ∧ n=39 ∧ V=39) := by
  have aux : Best 14 p q n V ↔
      Realized 14 n V ∧ q*V+p*43=p*n+q*42 := by
    constructor
    · rintro ⟨h,hh⟩
      have := hh _ _ single
      have := (bridge hq hl hu h).1
      exact ⟨h,by omega⟩
    · rintro ⟨h,he⟩
      refine ⟨h,?_⟩
      intro i j hj
      have := (bridge hq hl hu hj).1
      omega
  rw [aux]
  constructor
  · rintro ⟨h,he⟩
    rcases (bridge hq hl hu h).2.mp he with ha|⟨hb,hc⟩|hd
    · exact .inl ha
    · exact .inr (.inl ⟨hb,h,hc⟩)
    · exact .inr (.inr hd)
  · rintro (⟨rfl,rfl⟩|⟨ha,h,hc⟩|⟨ha,rfl,rfl⟩)
    · exact ⟨single,by omega⟩
    · exact ⟨h,(bridge hq hl hu h).2.mpr (.inr (.inl ⟨ha,hc⟩))⟩
    · exact ⟨fresh,(bridge hq hl hu fresh).2.mpr (.inr (.inr ⟨ha,rfl,rfl⟩))⟩

#print axioms fresh
#print axioms single
#print axioms walls
#print axioms bridge
#print axioms high
#print axioms ties
end Fourteen
#print axioms returned
#print axioms return_face
#print axioms diagonal15
end LangtonsAnt.Oblique.Clock.Snow.Helix
