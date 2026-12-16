import QuietEdgeBoundary

/-!
# Recognizing triangular profiles

The two boundary heights vanish exactly when the computed
profile is the elementary triangle. This is not a criterion
for equality of the actual restricted Hamming area.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RankClip (profile past future)
open RankArea (cost)
open Tubes (area)

variable {s : State} {xs : List Point} {n m d w : Nat}

theorem surround (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    let u := early s n xs
    let v := late s n xs
    xs.length*xs.length+u*u+v*v≤4*cost s n xs ∧
      4*cost s n xs≤xs.length*xs.length+u*(n-u)+v*(n+3-v) := by
  have := early_account hd hb
  have := late_account hd hb
  rw [identity hd hb,Tubes.append _ (Nat.zero_le n) (by omega)]
  dsimp only at *
  omega

theorem prefix_tight (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*past s n xs=xs.length*(xs.length+1) ↔ early s n xs=0 := by
  have hh := early_account hd hb
  dsimp only at hh
  rw [prior hd hb]
  constructor
  · intro he
    by_cases hz : 0<early s n xs
    · have := Nat.mul_pos hz hz
      omega
    omega
  intro he
  rw [he,Nat.zero_mul] at hh
  omega

theorem future_tight (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*future s n xs+xs.length=xs.length*xs.length ↔ late s n xs=0 := by
  have hh := late_account hd hb
  dsimp only at hh
  rw [later hd hb]
  constructor
  · intro he
    by_cases hz : 0<late s n xs
    · have := Nat.mul_pos hz hz
      omega
    omega
  intro he
  rw [he,Nat.zero_mul] at hh
  omega

theorem tight (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*cost s n xs=xs.length*xs.length ↔ early s n xs=0 ∧ late s n xs=0 := by
  have hh := surround hd hb
  dsimp only at hh
  constructor
  · intro he
    constructor
    · by_cases hz : 0<early s n xs
      · have := Nat.mul_pos hz hz
        omega
      omega
    by_cases hz : 0<late s n xs
    · have := Nat.mul_pos hz hz
      omega
    omega
  rintro ⟨hu,hv⟩
  rw [hu,hv] at hh
  simp only [Nat.zero_mul] at hh
  omega

theorem minimal (hw : w≤m) (hl : m-d≤w) (hz : delay m d w=0) : w=m-d := by
  unfold delay at hz
  by_cases he : m-d<w
  · have := Nat.mul_pos (by omega : 0<w) (by omega : 0<d-(m-w))
    omega
  omega

theorem exact_triangle (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*cost s n xs=xs.length*xs.length ↔ profile s n xs=tent n xs.length := by
  constructor
  · intro he
    funext i
    have ht := triangle hd hb i
    unfold tent at *
    rcases Nat.le_total i n with hi|hi
    · have := surcharge hd hb hi (Nat.le_refl _)
      rw [show n-i+(i-n)=n-i by omega]
      exact minimal ht.2 (by omega) (by omega)
    have := surcharge hd hb (Nat.le_refl _) hi
    rw [show n-i+(i-n)=i-n by omega]
    exact minimal ht.2 (by omega) (by omega)
  intro he
  have := elapsed hd hb
  rw [tight hd hb,early,late,he]
  unfold tent
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
