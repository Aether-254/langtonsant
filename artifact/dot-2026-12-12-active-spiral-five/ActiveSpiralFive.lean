import ActiveTurns

/-!
# Caps on sampled hits in half-open blocks

The samples can omit true hits. Only actual threshold hits are
used for choosing the blocks.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H : Nat}

def Cost (s : State) (J b m x : Nat) :=
  ∀ es, Sampled (low s J) b m es → es.length≤x

theorem Cost.join (a : Cost s J b n x) (c : Cost s J (b+n) m y) :
    Cost s J b (n+m) (x+y) := by
  intro es he
  obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left] at hz
  rw [hl]
  exact Nat.add_le_add (a _ hy) (c _ hz)

theorem miss (ha : ¬low s J b) : Cost s J b 1 0 := by
  intro es he
  have hh : es ⊆ ([] : List Nat) := by
    intro i hi
    obtain ⟨hl,hr,hx⟩ := he.2 i hi
    exact False.elim (ha (by rwa [show b=i by omega]))
  exact he.1.length_le_of_subset hh

theorem single (ha : Solo s J b) : Cost s J b 2 1 := by
  intro es he
  exact Nat.le_of_not_gt fun hl => ha.2 (Spiral.pair he hl).2

theorem double (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (b : Nat) : Cost s J b 3 2 :=
  fun _ he => Threshold.short h hg hp he

theorem either (hl : low s J b) (hn : ¬Duo s J b) : Solo s J b :=
  ⟨hl,fun ht => hn ⟨hl,ht⟩⟩

end LangtonsAnt.Bilateral.Active.SpiralFive

/-!
# The two exact-price block shapes

A = pair (cost 2 in length 3), B = isolated low with another
low at lag two (cost 1 in length 2). Every final B in these
shapes explicitly requires that next low.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H : Nat}

def Eight (s : State) (J b : Nat) :=
  Duo s J b ∧ Duo s J (b+3) ∧ Skip s J (b+6)

def Sixteen (s : State) (J b : Nat) :=
  Duo s J b ∧ Duo s J (b+3) ∧ Duo s J (b+6) ∧ Skip s J (b+9) ∧
    Duo s J (b+11) ∧ Skip s J (b+14)

def TightBlock (s : State) (J b m : Nat) :=
  (m=8 ∧ Eight s J b) ∨ (m=16 ∧ Sixteen s J b)

def Piece (s : State) (J b : Nat) :=
  ∃ m x, 0<m ∧ m≤17 ∧ Cost s J b m x ∧ 8*x≤5*m ∧
    (8*x=5*m → TightBlock s J b m)

theorem cheap (hx : Cost s J b m x) (hl : m≤17) (ht : 8*x<5*m) :
    Piece s J b :=
  ⟨m,x,by omega,hl,hx,by omega,fun hh => False.elim (Nat.ne_of_lt ht hh)⟩

end LangtonsAnt.Bilateral.Active.SpiralFive

/-!
# After three consecutive pairs

A fourth pair is impossible. A solo here either returns after
two or costs a further missed position. If followed by a pair,
the next pair would produce the forbidden contact at lag 16.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H : Nat}

theorem triple_start (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (h₀ : Duo s J b) (h₁ : Duo s J (b+3)) (h₂ : Duo s J (b+6)) :
    Piece s J b := by
  have h₃ : Solo s J (b+9) :=
    either (restart h hg hp h₂) (Spiral.four h hg hp h₀ h₁ h₂)
  have x : Cost s J b 11 7 :=
    (((double h hg hp b).join (double h hg hp (b+3))).join
      (double h hg hp (b+6))).join (single h₃)
  by_cases hy : low s J (b+11)
  · by_cases h₄ : Duo s J (b+11)
    · have h₅ : Solo s J (b+14) := either (restart h hg hp h₄)
        (Turns.blocked h hg hp h₀ h₁ h₂ h₃ h₄)
      have y : Cost s J b 16 10 :=
        (x.join (double h hg hp (b+11))).join (single h₅)
      by_cases hz : low s J (b+16)
      · exact ⟨16,10,by omega,by omega,y,by omega,fun _ =>
          Or.inr ⟨rfl,h₀,h₁,h₂,⟨h₃,hy⟩,h₄,h₅,hz⟩⟩
      · exact cheap (y.join (miss hz)) (by omega) (by omega)
    · exact cheap (x.join (single (either hy h₄))) (by omega) (by omega)
  · exact cheap (x.join (miss hy)) (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralFive

/-!
# All initial cases, including an initial miss

A and AA force a low just after them. Never use a pair or a
skip unless its true low witnesses have been supplied.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H : Nat}

theorem pair_start (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (h₀ : Duo s J b) : Piece s J b := by
  by_cases h₁ : Duo s J (b+3)
  · by_cases h₂ : Duo s J (b+6)
    · exact triple_start h hg hp h₀ h₁ h₂
    · have hs : Solo s J (b+6) := either (restart h hg hp h₁) h₂
      have x : Cost s J b 8 5 :=
        ((double h hg hp b).join (double h hg hp (b+3))).join (single hs)
      by_cases hl : low s J (b+8)
      · exact ⟨8,5,by omega,by omega,x,by omega,fun _ =>
          Or.inl ⟨rfl,h₀,h₁,hs,hl⟩⟩
      · exact cheap (x.join (miss hl)) (by omega) (by omega)
  · have hs := either (restart h hg hp h₀) h₁
    exact cheap ((double h hg hp b).join (single hs)) (by omega) (by omega)

theorem greedy (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (b : Nat) : Piece s J b := by
  by_cases hl : low s J b
  · by_cases ha : Duo s J b
    · exact pair_start h hg hp ha
    · exact cheap (single (either hl ha)) (by omega) (by omega)
  · exact cheap (miss hl) (by omega) (by omega)

end LangtonsAnt.Bilateral.Active.SpiralFive

/-!
# Paying arbitrary full chunks with one bounded remainder

Only a full chosen length may be deleted. The short-length
hypothesis is used once at the end; there is no alignment or
full-sample assumption.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H C : Nat}

def Cover (s : State) (J H d z : Nat) :=
  ∀ b, ∃ m x, 0<m ∧ m≤H ∧ Cost s J b m x ∧ d*x≤z*m

theorem covers (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P) :
    Cover s J 17 8 5 := by
  intro b
  obtain ⟨m,x,hm,hl,hx,ht,_⟩ := greedy h hg hp b
  exact ⟨m,x,hm,hl,hx,ht⟩

theorem Cover.bound (ha : Cover s J H d z)
    (shorter : ∀ b n es, n<H → Sampled (low s J) b n es → d*es.length≤z*n+C)
    (he : Sampled (low s J) b n es) : d*es.length≤z*n+C := by
  induction n using Nat.strongRecOn generalizing b es with
  | ind n ih =>
    by_cases hn : n<H
    · exact shorter b n es hn he
    obtain ⟨m,x,hm,hl,hx,ht⟩ := ha b
    obtain ⟨ys,zs,hy,hz,hh⟩ := split_sample he (by omega : m≤n)
    have h₁ := Nat.le_trans (Nat.mul_le_mul_left d (hx _ hy)) ht
    have h₂ := ih (n-m) (by omega) hz
    have h₃ : z*m+z*(n-m)=z*n := by
      rw [← Nat.mul_add,Nat.add_sub_of_le (by omega : m≤n)]
    rw [hh,Nat.mul_add]
    omega

theorem Cover.period (ha : Cover s J H d z) (hg : HighwayFrom s 0 P v)
    (he : Sampled (low s J) 0 P es) : d*es.length≤z*P := by
  have hs (b n : Nat) (xs : List Nat) (hl : n<H) (hx : Sampled (low s J) b n xs) :
      d*xs.length≤z*n+d*H := by
    have hh := Nat.mul_le_mul_left d (Nat.le_trans hx.size (Nat.le_of_lt hl))
    omega
  obtain ⟨xs,hx,hl⟩ := Average.repeat_sample hg he (d*H+1)
  have hh := ha.bound hs hx
  rw [hl,Nat.mul_left_comm d (d*H+1),Nat.mul_left_comm z (d*H+1)] at hh
  apply Nat.le_of_not_gt
  intro hn
  have hh' := Nat.mul_le_mul_left (d*H+1) (Nat.succ_le_of_lt hn)
  rw [Nat.mul_succ] at hh'
  omega

end LangtonsAnt.Bilateral.Active.SpiralFive

/-!
# A small end correction at the 5/8 slope

For fewer than 11 remaining positions use the three-position
price. Otherwise first charge seven for eleven and use that
short rule on the rest.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H C : Nat}

theorem thirds (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sampled (low s J) b n es) : 3*es.length≤2*n+2 := by
  obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he (by omega : 3*(n/3)≤n)
  have ha := Threshold.blocks h hg hp hy
  have hb := hz.size
  omega

theorem small (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hn : n<17) (he : Sampled (low s J) b n es) : 8*es.length≤5*n+8 := by
  by_cases hl : n<11
  · have := thirds h hg hp he
    omega
  obtain ⟨ys,zs,hy,hz,hx⟩ := split_sample he (by omega : 11≤n)
  have ha := Spiral.eleven h hg hp hy
  have hb := thirds h hg hp hz
  omega

theorem suffix_bound (h : Minimal J) (ht : Translates s i) (hb : i≤b)
    (he : Sampled (low s J) b n es) : 8*es.length≤5*n+8 := by
  obtain ⟨P,v,hp,_,hg⟩ := ht
  have hu : ∀ j, j<n → low s J (b+j) → low (run s b) J j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hl⟩ := Density.rebase he hu
  rw [← hl]
  have hm := suffix hg hb
  exact (covers h hm hp).bound (fun _ _ _ => small h hm hp) hy

end LangtonsAnt.Bilateral.Active.SpiralFive

/-!
# A uniform price on arbitrary sources

Pass from the actual whole-period bound to the global endpoint
via the variational and attainment theorems.
-/
namespace LangtonsAnt.Bilateral.Active.SpiralFive
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns

variable {s : State} {v : Point} {es : List Nat}
  {b n m x y i j k J P z d H C : Nat}

theorem price (h : Minimal J) : Rate (All J) 5 8 := by
  apply Average.sufficient
  intro s _ P v hp hg es he
  exact (covers h hg hp).period hg he

theorem additive (h : Minimal J) : Affine (All J) 5 8 := by
  obtain ⟨q,Q,g⟩ := exists_best J
  exact (Growth.finite_price g (Threshold.interior h g).1 5 8).mpr
    ((g.iff_rate _ _).mp (SpiralFive.price h))

end LangtonsAnt.Bilateral.Active.SpiralFive
