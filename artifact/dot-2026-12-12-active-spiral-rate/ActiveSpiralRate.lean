import ActiveTurnsDeep

/-!
# Blocks that can pay a preceding deficit

Slack r means 29x+r≤18m in a length-m block containing at most x
hits. The block can be shorter than its stated length limit H.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralRate
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

def Saved (s : State) (J b H r : Nat) :=
  ∃ m x, 0<m ∧ m≤H ∧ Cost s J b m x ∧ 29*x+r≤18*m

theorem save (hx : Cost s J b m x) (hm : 0<m) (hl : m≤H)
    (he : 29*x+r≤18*m) : Saved s J b H r :=
  ⟨m,x,hm,hl,hx,he⟩

theorem Saved.relax (h : Saved s J b H r) (hu : H≤U) (hd : d≤r) :
    Saved s J b U d := by
  obtain ⟨m,x,hm,hl,hx,he⟩ := h
  exact ⟨m,x,hm,by omega,hx,by omega⟩

theorem Saved.pay (h : Saved s J (b+n) H r) (hc : Cost s J b n y)
    (hl : n+H≤U) (he : 29*y+d≤18*n+r) : Saved s J b U d := by
  obtain ⟨m,x,hm,hu,hx,ht⟩ := h
  exact ⟨n+m,y+x,by omega,by omega,hc.join hx,by omega⟩

end LangtonsAnt.Bilateral.Active.SpiralRate

/-!
# Only E and F have a deficit at 18/29

Every strictly cheaper greedy piece from the 5/8 bound contributes
at least two units. E owes one, F owes two.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralRate
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem margin (hm : m≤17) (hl : 8*x<5*m) : 29*x+2≤18*m := by
  by_cases h : m≤13
  · omega
  have ht : m=14 ∨ m=15 ∨ m=16 ∨ m=17 := by omega
  rcases ht with rfl|rfl|rfl|rfl <;> omega

theorem initial (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P) (b : Nat) :
    Saved s J b 17 2 ∨ Eight s J b ∨ Sixteen s J b := by
  obtain ⟨m,x,hm,hl,hx,he,hq⟩ := greedy h hg hp b
  by_cases ht : 8*x=5*m
  · rcases hq ht with ⟨_,ha⟩|⟨_,ha⟩
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  exact Or.inl (save hx hm hl (margin hl (by omega)))

theorem priceE (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Eight s J b) : Cost s J b 8 5 :=
  ((double h hg hp b).join (double h hg hp (b+3))).join (single he.2.2.1)

theorem priceF (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) : Cost s J b 16 10 := by
  obtain ⟨_,_,_,h₃,_,h₅⟩ := hf
  have ha : Cost s J b 11 7 :=
    (((double h hg hp b).join (double h hg hp (b+3))).join
      (double h hg hp (b+6))).join (single h₃.1)
  exact (ha.join (double h hg hp (b+11))).join (single h₅.1)

end LangtonsAnt.Bilateral.Active.SpiralRate

/-!
# After F at least three units are available within ten positions

The next position is low. A third consecutive A is impossible;
if a full E follows, its next low must be isolated.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralRate
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem afterF (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) : Saved s J (b+16) 10 3 := by
  have hl : low s J (b+16) := hf.2.2.2.2.2.2
  by_cases h₀ : Duo s J (b+16)
  · by_cases h₁ : Duo s J (b+19)
    · have hs : Solo s J (b+22) := SpiralFive.either (restart h hg hp h₁)
        (noFAAA h hg hp hf h₀ h₁)
      have hx : Cost s J (b+16) 8 5 :=
        ((double h hg hp (b+16)).join (double h hg hp (b+19))).join (single hs)
      by_cases ht : low s J (b+24)
      · have he : Eight s J (b+16) := ⟨h₀,h₁,hs,ht⟩
        exact save (hx.join (single (isolated h hg hp hf he))) (by omega) (by omega) (by omega)
      · exact save (hx.join (miss ht)) (by omega) (by omega) (by omega)
    · have hs := SpiralFive.either (restart h hg hp h₀) h₁
      exact save ((double h hg hp (b+16)).join (single hs)) (by omega) (by omega) (by omega)
  · exact save (single (SpiralFive.either hl h₀)) (by omega) (by omega) (by omega)

theorem earned (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) : Saved s J b 26 1 :=
  (afterF h hg hp hf).pay (priceF h hg hp hf) (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralRate

/-!
# E cannot be followed by E, so 34 positions suffice at every start
-/
namespace LangtonsAnt.Bilateral.Active.SpiralRate
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem afterE (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Eight s J b) : Saved s J (b+8) 26 1 := by
  rcases initial h hg hp (b+8) with hs|he'|hf
  · exact hs.relax (by omega) (by omega)
  · exact False.elim (noEE h hg hp he he')
  · exact earned h hg hp hf

theorem pays (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (b : Nat) : Saved s J b 34 0 := by
  rcases initial h hg hp b with hs|he|hf
  · exact hs.relax (by omega) (by omega)
  · exact (afterE h hg hp he).pay (priceE h hg hp he) (by omega) (by omega)
  · exact (earned h hg hp hf).relax (by omega) (by omega)

theorem covers (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P) :
    Cover s J 34 29 18 := by
  intro b
  obtain ⟨m,x,hm,hl,hx,he⟩ := pays h hg hp b
  exact ⟨m,x,hm,hl,hx,by omega⟩

end LangtonsAnt.Bilateral.Active.SpiralRate

/-!
# A bounded end correction on translating tails

Below length 34 use the earlier explicit 5/8 tail bound.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralRate
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem ends (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hn : n<34) (he : Sampled (low s J) b n es) : 29*es.length≤18*n+33 := by
  have := SpiralFive.suffix_bound h (translates hg hp) (Nat.zero_le _) he
  omega

theorem suffix_bound (h : Minimal J) (ht : Translates s i) (hb : i≤b)
    (he : Sampled (low s J) b n es) : 29*es.length≤18*n+33 := by
  obtain ⟨P,v,hp,_,hg⟩ := ht
  have hu : ∀ j, j<n → low s J (b+j) → low (run s b) J j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hl⟩ := Density.rebase he hu
  rw [← hl]
  have hm := suffix hg hb
  exact (SpiralRate.covers h hm hp).bound (fun _ _ _ => ends h hm hp) hy

end LangtonsAnt.Bilateral.Active.SpiralRate

/-!
# Strict improvement of the uniform 5/8 price
-/
namespace LangtonsAnt.Bilateral.Active.SpiralRate
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem price (h : Minimal J) : Rate (All J) 18 29 := by
  apply Average.sufficient
  intro s _ P v hp hg es he
  exact (SpiralRate.covers h hg hp).period hg he

theorem additive (h : Minimal J) : Affine (All J) 18 29 := by
  obtain ⟨q,Q,g⟩ := exists_best J
  exact (Growth.finite_price g (Threshold.interior h g).1 18 29).mpr
    ((g.iff_rate _ _).mp (SpiralRate.price h))

theorem below_five (h : Minimal J) (g : Best J x P) :
    29*x≤18*P ∧ 8*x<5*P := by
  have hx := (g.iff_rate _ _).mp (SpiralRate.price h)
  have hp := g.denominator
  rw [Nat.mul_comm x] at hx
  omega

end LangtonsAnt.Bilateral.Active.SpiralRate
