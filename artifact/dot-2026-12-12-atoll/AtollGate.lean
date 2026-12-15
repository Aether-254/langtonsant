import PelagicRevenue

/-! # Alignment across a seam at arbitrary positive winding -/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

private theorem arith {k x y a : Int} {z w : Bool}
    (hl : z=true ↔ k ∣ x) (hr : w=true ↔ k ∣ y)
    (hd : k ∣ x-y+a) (hw : z=true ∨ w=true) : k ∣ a ↔ z=w := by
  constructor
  · intro ha
    have he := Int.dvd_sub hd ha
    rw [show x-y+a-a=x-y by omega] at he
    apply Bool.eq_iff_iff.mpr
    rw [hl,hr]
    constructor
    · intro hx
      simpa only [show x-(x-y)=y by omega] using Int.dvd_sub hx he
    · intro hy
      simpa only [show x-y+y=x by omega] using Int.dvd_add he hy
  · intro he
    have hx := hl.mp (by grind)
    have hy := hr.mp (by grind)
    simpa only [show x-y+a-(x-y)=a by omega] using Int.dvd_sub hd (Int.dvd_sub hx hy)

theorem congruence (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (ha : L.align=true ∨ H.align=true) :
    (wordDrift P r).1 ∣ ((L.extra true).length:Int) + L.matched true -
        (H.extra false).length - H.matched false ↔ L.align=H.align := by
  have al : L.align=true ↔ (wordDrift P r).1 ∣
      (wordPos r L.down).1+1-(wordPos r L.up).1 := by
    rw [Roster.align,decide_eq_true_eq,←Spark.offset_iff]
  have ah : H.align=true ↔ (wordDrift P r).1 ∣
      (wordPos r H.down).1+1-(wordPos r H.up).1 := by
    rw [Roster.align,decide_eq_true_eq,←Spark.offset_iff]
  apply arith al ah _ ha
  have hd := Current.lane_law h hz L H
  unfold Current.difference Current.x at hd
  obtain ⟨q,hq⟩ := hd
  exact ⟨q,by omega⟩

def gate (e m : Nat) (z : Bool) (f n : Nat) (w : Bool) : Prop :=
  (z=true ∧ w=true → e+m+1≠f+n ∧ f+n+1≠e+m) ∧ (z≠w → e+m≠f+n)

instance (e m : Nat) (z : Bool) (f n : Nat) (w : Bool) : Decidable (gate e m z f n w) := by
  unfold gate
  infer_instance

theorem gate_ok (L : Roster P r t) (H : Roster P r (t+2))
    (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) :
    gate (L.extra true).length (L.matched true) L.align
      (H.extra false).length (H.matched false) H.align := by
  let v := ((L.extra true).length:Int)+L.matched true-(H.extra false).length-H.matched false
  constructor
  · intro h₁
    have hv : (wordDrift P r).1 ∣ v :=
      (congruence L H h hz (.inl h₁.1)).mpr (h₁.1.trans h₁.2.symm)
    have h₂ : ¬ (wordDrift P r).1 ∣ 1 := fun h₃ => by
      have := Int.eq_one_of_dvd_one (by omega) h₃
      omega
    have hs : v≠(-1) := by intro he;rw [he] at hv;exact h₂ (Int.dvd_neg.mp hv)
    have ht : v≠1 := by intro he;rw [he] at hv;exact h₂ hv
    unfold v at hs ht
    omega
  · intro h₁ he
    have hw : L.align=true ∨ H.align=true := by
      cases e : L.align <;> cases f : H.align <;> grind
    have hv : (wordDrift P r).1 ∣ v := by rw [show v=0 by unfold v;omega];exact ⟨0,by simp⟩
    exact h₁ ((congruence L H h hz hw).mp hv)

end LangtonsAnt.OddTransit.Atoll
