import ActiveTurnsBridge

/-!
# Savings against a target slope of 8/13

A block of length m and cost x has r spare units if 13x+r≤8m.
All subsequent choices concern actual low timestamps, whether
or not they were chosen in a particular sample.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

def Spare (s : State) (J b H r : Nat) :=
  ∃ m x, 0<m ∧ m≤H ∧ Cost s J b m x ∧ 13*x+r≤8*m

theorem save (hx : Cost s J b m x) (hm : 0<m) (hl : m≤H)
    (he : 13*x+r≤8*m) : Spare s J b H r :=
  ⟨m,x,hm,hl,hx,he⟩

theorem Spare.relax (h : Spare s J b H r) (hu : H≤U) (hd : d≤r) :
    Spare s J b U d := by
  obtain ⟨m,x,hm,hl,hx,he⟩ := h
  exact ⟨m,x,hm,by omega,hx,by omega⟩

theorem Spare.pay (h : Spare s J (b+n) H r) (hc : Cost s J b n y)
    (hl : n+H≤U) (he : 13*y+d≤8*n+r) : Spare s J b U d := by
  obtain ⟨m,x,hm,hu,hx,ht⟩ := h
  exact ⟨n+m,y+x,by omega,by omega,hc.join hx,by omega⟩

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# Unless two consecutive pairs start here, five positions suffice

An initial miss, an isolated low or a pair followed by an isolated
low already saves one. In particular this applies after G.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem thin (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hn : Duo s J b → Duo s J (b+3) → False) : Spare s J b 5 1 := by
  by_cases hl : low s J b
  · by_cases ha : Duo s J b
    · have hs := SpiralFive.either (restart h hg hp ha) (hn ha)
      exact save ((double h hg hp b).join (single hs)) (by omega) (by omega) (by omega)
    · exact save (single (SpiralFive.either hl ha)) (by omega) (by omega) (by omega)
  · exact save (miss hl) (by omega) (by omega) (by omega)

theorem gate (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hh : Gate s J b) : Spare s J b 18 1 := by
  have hx : Cost s J b 13 8 :=
    ((((double h hg hp b).join (double h hg hp (b+3))).join
      (double h hg hp (b+6))).join (single hh.2.2.2.1.1)).join (single hh.2.2.2.2.1)
  exact (thin h hg hp (noGAA h hg hp hh)).pay hx (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# How to handle FE and its following isolated low

A true B after FE forbids two more consecutive pairs. If it is
not a skip, include the missed next position instead.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem counter (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (he : Eight s J (b+16)) :
    Spare s J (b+16) 15 3 := by
  have hs := isolated h hg hp hf he
  have hx : Cost s J (b+16) 10 6 :=
    (SpiralRate.priceE h hg hp he).join (single hs)
  by_cases hl : low s J (b+26)
  · have hb : Skip s J (b+24) := ⟨hs,hl⟩
    have hr : Spare s J (b+26) 5 1 := thin h hg hp (noFEBAA h hg hp hf he hb)
    exact Spare.pay (b:=b+16) (n:=10) hr hx (by omega) (by omega)
  · exact save (hx.join (miss hl)) (by omega) (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# Every F is followed by a saving of at least three within 15 slots

FAAA is impossible. If only one A follows and a B is available,
FABA is impossible too. If two As follow, split on the exact
successor before invoking FE.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem afterF (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) : Spare s J (b+16) 15 3 := by
  have hl : low s J (b+16) := hf.2.2.2.2.2.2
  by_cases h₀ : Duo s J (b+16)
  · by_cases h₁ : Duo s J (b+19)
    · have hs : Solo s J (b+22) := SpiralFive.either (restart h hg hp h₁)
        (noFAAA h hg hp hf h₀ h₁)
      by_cases ht : low s J (b+24)
      · exact counter h hg hp hf ⟨h₀,h₁,hs,ht⟩
      have hx : Cost s J (b+16) 8 5 :=
        ((double h hg hp (b+16)).join (double h hg hp (b+19))).join (single hs)
      exact save (hx.join (miss ht)) (by omega) (by omega) (by omega)
    · have hs := SpiralFive.either (restart h hg hp h₀) h₁
      have hx : Cost s J (b+16) 5 3 := (double h hg hp (b+16)).join (single hs)
      rcases TurnsBridge.fork h hg hp hf h₀ hs with hm|⟨_,hy⟩
      · exact save (hx.join (miss hm)) (by omega) (by omega) (by omega)
      · exact save (hx.join (single hy)) (by omega) (by omega) (by omega)
  · exact save (single (SpiralFive.either hl h₀)) (by omega) (by omega) (by omega)

theorem long (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) : Spare s J b 31 1 :=
  (afterF h hg hp hf).pay (SpiralRate.priceF h hg hp hf) (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# Three leading pairs lead to a paid group

Split every isolated low into its two possible continuations.
F and G require their final B to have an actual successor low.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem three (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (h₀ : Duo s J b) (h₁ : Duo s J (b+3)) (h₂ : Duo s J (b+6)) :
    Spare s J b 31 1 := by
  have h₃ : Solo s J (b+9) :=
    SpiralFive.either (restart h hg hp h₂) (Spiral.four h hg hp h₀ h₁ h₂)
  have x : Cost s J b 11 7 :=
    (((double h hg hp b).join (double h hg hp (b+3))).join
      (double h hg hp (b+6))).join (single h₃)
  by_cases hy : low s J (b+11)
  · have hs : Skip s J (b+9) := ⟨h₃,hy⟩
    by_cases h₄ : Duo s J (b+11)
    · have h₅ : Solo s J (b+14) := SpiralFive.either (restart h hg hp h₄)
        (Turns.blocked h hg hp h₀ h₁ h₂ h₃ h₄)
      by_cases hz : low s J (b+16)
      · exact SpiralEight.long h hg hp ⟨h₀,h₁,h₂,hs,h₄,h₅,hz⟩
      have y : Cost s J b 16 10 :=
        (x.join (double h hg hp (b+11))).join (single h₅)
      exact save (y.join (miss hz)) (by omega) (by omega) (by omega)
    · have hc := SpiralFive.either hy h₄
      by_cases hz : low s J (b+13)
      · exact (gate h hg hp ⟨h₀,h₁,h₂,hs,hc,hz⟩).relax (by omega) (by omega)
      exact save ((x.join (single hc)).join (miss hz)) (by omega) (by omega) (by omega)
  · exact save (x.join (miss hy)) (by omega) (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# Only E may still need a unit from its successor
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem initial (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P) (b : Nat) :
    Spare s J b 31 1 ∨ Eight s J b := by
  by_cases hx : Duo s J b ∧ Duo s J (b+3)
  · obtain ⟨h₀,h₁⟩ := hx
    by_cases h₂ : Duo s J (b+6)
    · exact Or.inl (three h hg hp h₀ h₁ h₂)
    have hs := SpiralFive.either (restart h hg hp h₁) h₂
    by_cases ht : low s J (b+8)
    · exact Or.inr ⟨h₀,h₁,hs,ht⟩
    have hc : Cost s J b 8 5 :=
      ((double h hg hp b).join (double h hg hp (b+3))).join (single hs)
    exact Or.inl (save (hc.join (miss ht)) (by omega) (by omega) (by omega))
  exact Or.inl ((thin h hg hp (fun ha hb => hx ⟨ha,hb⟩)).relax (by omega) (by omega))

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# No two E blocks can occur in succession
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem pays (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (b : Nat) : Spare s J b 39 0 := by
  rcases initial h hg hp b with hs|he
  · exact hs.relax (by omega) (by omega)
  rcases initial h hg hp (b+8) with hs|he'
  · exact hs.pay (SpiralRate.priceE h hg hp he) (by omega) (by omega)
  exact False.elim (noEE h hg hp he he')

theorem covers (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P) :
    Cover s J 39 13 8 := by
  intro b
  obtain ⟨m,x,hm,hl,hx,he⟩ := pays h hg hp b
  exact ⟨m,x,hm,hl,hx,by omega⟩

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# Finite-window and whole-period inequalities

A remainder shorter than 39 is controlled by the previous
explicit 5/8 bound.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem ends (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hn : n<39) (he : Sampled (low s J) b n es) : 13*es.length≤8*n+17 := by
  have := SpiralFive.suffix_bound h (translates hg hp) (Nat.zero_le _) he
  omega

theorem suffix_bound (h : Minimal J) (ht : Translates s i) (hb : i≤b)
    (he : Sampled (low s J) b n es) : 13*es.length≤8*n+17 := by
  obtain ⟨P,v,hp,_,hg⟩ := ht
  have hu : ∀ j, j<n → low s J (b+j) → low (run s b) J j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hl⟩ := Density.rebase he hu
  rw [← hl]
  have hm := suffix hg hb
  exact (SpiralEight.covers h hm hp).bound (fun _ _ _ => ends h hm hp) hy

theorem period (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) 0 P es) : 13*es.length≤8*P :=
  (SpiralEight.covers h hg hp).period hg he

end LangtonsAnt.Bilateral.Active.SpiralEight

/-!
# Uniform affine endpoint and rate
-/
namespace LangtonsAnt.Bilateral.Active.SpiralEight
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep TurnsBridge

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P H U r d : Nat}

theorem price (h : Minimal J) : Rate (All J) 8 13 := by
  apply Average.sufficient
  intro s _ P v hp hg es he
  exact SpiralEight.period h hg hp he

theorem additive (h : Minimal J) : Affine (All J) 8 13 := by
  obtain ⟨q,Q,g⟩ := exists_best J
  exact (Growth.finite_price g (Threshold.interior h g).1 8 13).mpr
    ((g.iff_rate _ _).mp (SpiralEight.price h))

theorem strict (h : Minimal J) (g : Best J x P) :
    13*x≤8*P ∧ 29*x<18*P := by
  have hx := (g.iff_rate _ _).mp (SpiralEight.price h)
  have hp := g.denominator
  rw [Nat.mul_comm x] at hx
  omega

end LangtonsAnt.Bilateral.Active.SpiralEight
