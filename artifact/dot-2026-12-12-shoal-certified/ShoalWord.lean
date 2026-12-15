import ShoalScale
import SunsetSharp

/-!
# Exact affine bounds up to slope six

The only obstruction to the standard seed supporting the whole
profile is an actual contact with the lower parallel. Below slope
six a finite prefix of the contact indices suffices.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal

/-- A contact at width 10+2n and period 100+12n. -/
def Hit (n : Nat) :=
  ∃ r, ConsistentWord (100+12*n) r ∧ wordDrift (100+12*n) r=(2,-2) ∧
    layerWidth (100+12*n) r=10+2*(n:Int)

def First (n : Nat) := Hit n ∧ ∀ m, Hit m → n≤m

def Bound (A B C : Int) :=
  ∀ {P : Nat} {r : Nat → Bool}, ConsistentWord P r → wordDrift P r=(2,-2) →
    A*layerWidth P r+C ≤ B*(P:Int)

variable {A B C : Int} {n : Nat}

theorem first_of_hit (h : Hit n) : ∃ m, First m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ k, k<n ∧ Hit k
    · obtain ⟨k,hk,hh⟩ := he
      exact ih k hk hh
    · exact ⟨n,h,fun m hm => Nat.le_of_not_gt (fun hlt => he ⟨m,hlt,hm⟩)⟩

theorem First.unique {m : Nat} (hn : First n) (hm : First m) : n=m :=
  Nat.le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

theorem Bound.standard (hb : Bound A B C) : C≤base A B := by
  obtain ⟨r,h,hd,hW⟩ := attained
  have := hb h hd
  rw [hW] at this
  unfold base
  omega

theorem Bound.touch (hb : Bound A B C) (hh : Hit n) : C ≤ contact A B n := by
  obtain ⟨r,h,hd,hW⟩ := hh
  have := hb h hd
  rw [hW] at this
  apply contact_iff.mp
  simpa using this

theorem Hit.lower (hh : Hit n) : 3≤n := by
  obtain ⟨r,h,_,_⟩ := hh
  by_cases hp : 100+12*n<136
  · have := MidPeriod.consistent_period_below_136 h hp
    omega
  · omega

variable (tab : Sunset.Checked)
include tab

theorem reduction (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B) :
    Bound A B C ↔ C≤base A B ∧ ∀ n, Hit n → C≤contact A B n := by
  constructor
  · exact fun h => ⟨h.standard,fun _ => h.touch⟩
  rintro ⟨hc,hh⟩ P r h hd
  obtain ⟨hw,hp⟩ := tab.frontier h hd
  have he := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  have hm := TwoCellDiagonal.period_mod_four_eq_zero h hd
  by_cases hq : (P:Int)=6*layerWidth P r+40
  · obtain ⟨n,_,hn,hW⟩ := contact_index (P:=(P:Int)) (W:=layerWidth P r)
      (by omega) (by omega) he hq
    have hf : Hit n := by
      have eq : P=100+12*n := by omega
      subst P
      exact ⟨r,h,hd,hW⟩
    rw [hn,hW]
    exact contact_iff.mpr (hh n hf)
  · exact away ha hb hs hc (by omega) (by omega)

theorem optimal_of_first (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B)
    (hf : First n) :
    Bound A B C ↔ C ≤ min (base A B) (contact A B n) := by
  rw [reduction tab ha hb hs,Int.le_min]
  exact ⟨fun ⟨hc,h⟩ => ⟨hc,h n hf.1⟩,
    fun ⟨hc,h⟩ => ⟨hc,fun m hm => Int.le_trans h (contact_mono hs (hf.2 m hm))⟩⟩

theorem optimal_of_none (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B)
    (hn : ∀ n, ¬Hit n) : Bound A B C ↔ C ≤ base A B := by
  rw [reduction tab ha hb hs]
  exact ⟨And.left,fun h => ⟨h,fun n he => (hn n he).elim⟩⟩

theorem supported (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B) :
    Bound A B (base A B) ↔ ∀ n : Nat, 3≤n → (6*B-A)*(n:Int)<2*B → ¬Hit n := by
  rw [reduction tab ha hb hs]
  constructor
  · exact fun h n _ hn he => (Int.not_lt.mpr (base_contact.mp (h.2 n he))) hn
  · exact fun h => ⟨Int.le_refl _,fun n he =>
      base_contact.mpr (Int.le_of_not_gt (fun hlt => h n he.lower hlt he))⟩

theorem finite_support_test (ha : 0≤A) (hb : 0<B) (hs : A<6*B) :
    Bound A B (base A B) ↔
      ∀ n : Nat, 3≤n → (n:Int)<2*B → (6*B-A)*(n:Int)<2*B → ¬Hit n := by
  rw [supported tab ha (by omega) (by omega)]
  exact ⟨fun h n hn _ => h n hn,fun h n hn hg => h n hn (finite hs hg) hg⟩

theorem slope_test {m : Nat} (hm : 0<m) :
    Bound (6*(m:Int)-2) m (44*(m:Int)+20) ↔ ∀ n, n<m → ¬Hit n := by
  rw [show 44*(m:Int)+20=base (6*(m:Int)-2) m by unfold base;omega,
    supported tab (by omega) (by omega) (by omega)]
  rw [show 6*(m:Int)-(6*(m:Int)-2)=2 by omega]
  constructor
  · intro h n hn he
    exact h n he.lower (by omega) he
  · exact fun h n _ hn => h n (by omega)

theorem six_test :
    Bound 6 1 44 ↔ ∀ n, ¬Hit n := by
  rw [show (44:Int)=base 6 1 by decide,supported tab (by decide) (by decide) (by decide)]
  constructor
  · intro h n hn
    exact h n hn.lower (by simp) hn
  · exact fun h n _ _ => h n

end LangtonsAnt.RankPorts.TwinWall.Shoal
