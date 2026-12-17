import ActiveDeadline
import ActivePlateau

/-!
# Two adjacent blocks of equal length

The cost of a single block is capped by its price plus C.
An overrun in the second block forces the sum of the two costs
to be strictly less than their combined price minus C.
-/
namespace LangtonsAnt.Bilateral.Active.Billing
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Trigger

variable {s r : State} {v : Point} {E : State → Nat → Prop} {F : Nat → Prop}
  {b i j k n m q z B C D L M N P Q : Nat} {xs ys es : List Nat}

def Bill (E : State → Nat → Prop) (q Q B C : Nat) :=
  0<B ∧
  (∀ s b xs, Sampled (E s) b B xs → Q*xs.length≤q*B+C) ∧
  (∀ s b xs ys, Sampled (E s) b B xs → Sampled (E s) (b+B) B ys →
    q*B<Q*ys.length → Q*(xs.length+ys.length)+C<q*(B+B))

theorem adjacent (ha : Sampled F b n xs) (hb : Sampled F (b+n) m ys) :
    Sampled F b (n+m) (xs++ys) := by
  refine ⟨List.pairwise_append.mpr ⟨ha.1,hb.1,?_⟩,?_⟩
  · intro i hi j hj
    have hu := (ha.2 i hi).2.1
    have hv := (hb.2 j hj).1
    omega
  intro i hi
  rcases List.mem_append.mp hi with hx|hy
  · obtain ⟨h₀,h₁,h₂⟩ := ha.2 i hx
    exact ⟨h₀,by omega,h₂⟩
  · obtain ⟨h₀,h₁,h₂⟩ := hb.2 i hy
    exact ⟨by omega,by omega,h₂⟩

theorem single_price (h : Bill E q Q B C) (ha : Sampled (E s) b B xs)
    (hb : Sampled (E s) (b+B) B ys) (hv : q*B<Q*ys.length) :
    Q*ys.length≤q*B+C ∧ Q*xs.length+C<q*B := by
  have hh := h.2.2 _ _ _ _ ha hb hv
  rw [Nat.mul_add,Nat.mul_add] at hh
  exact ⟨h.2.1 _ _ _ hb,by omega⟩

end LangtonsAnt.Bilateral.Active.Billing

/-!
# A length large enough to meet the onset deadline and divisible by every short period
-/
namespace LangtonsAnt.Bilateral.Active.Billing
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Trigger

variable {s r : State} {v : Point} {E : State → Nat → Prop} {F : Nat → Prop}
  {b i j k n m q z B C D L M N P Q : Nat} {xs ys es : List Nat}

def scale : Nat → Nat
  | 0 => 1
  | n+1 => scale n*(n+1)

theorem scale_pos (N : Nat) : 0<scale N := by
  induction N with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem scale_multiple (hp : 0<P) (hn : P≤N) : ∃ d, scale N=P*d := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [scale]
    by_cases he : P=N+1
    · exact ⟨scale N,by rw [he,Nat.mul_comm]⟩
    obtain ⟨d,hd⟩ := ih (by omega)
    exact ⟨d*(N+1),by rw [hd,Nat.mul_assoc]⟩

def Aligned (N B : Nat) := ∀ P, 0<P → P≤N → ∃ d, B=P*d

theorem length (N t : Nat) : ∃ B, t<B ∧ Aligned N B := by
  refine ⟨scale N*(t+1),?_,?_⟩
  · have hh := Nat.mul_le_mul_right (t+1) (scale_pos N)
    rwa [Nat.one_mul] at hh
  intro P hp hn
  obtain ⟨d,hd⟩ := scale_multiple hp hn
  exact ⟨d*(t+1),by rw [hd,Nat.mul_assoc]⟩

end LangtonsAnt.Bilateral.Active.Billing

/-!
# Payment on a whole aligned block

The short period must already hold at the block's very first
query. No part of an uncontrolled preperiod is included.
-/
namespace LangtonsAnt.Bilateral.Active.Billing
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Trigger

variable {s r : State} {v : Point} {E : State → Nat → Prop} {F : Nat → Prop}
  {b i j k n m q z B C D L M N P Q : Nat} {xs ys es : List Nat}

theorem aligned_cost (h : Rate (All k) q Q) (hb : 0<B) (ha : Aligned N B)
    (ht : At s N b) (he : Sampled (low s k) b B es) :
    Q*es.length≤q*B := by
  obtain ⟨P,v,hp,hn,_,hg⟩ := ht
  obtain ⟨d,hd⟩ := ha P hp hn
  have hh := Oblique.Clock.repeat_shift (suffix hg (Nat.le_refl _)) d
  rw [← hd] at hh
  obtain ⟨ys,hy,hl⟩ := Stability.pull_sample he
  rw [← hl]
  exact Stability.whole h hh hb hy

theorem tail_cost (h : Rate (All k) q Q) (hc : Chases k q Q N L D)
    (hl : L+D*C<B) (ha : Aligned N B)
    (hx : Sampled (low s k) b B xs) (hy : Sampled (low s k) (b+B) B ys)
    (hh : q*(B+B)≤Q*(xs.length+ys.length)+C) :
    Q*ys.length≤q*B := by
  have he := adjacent hx hy
  rw [← List.length_append] at hh
  obtain ⟨i,_,hi,ht⟩ := hc _ _ _ _ C he hh (by omega)
  have hu : i<b+B := by omega
  exact aligned_cost h (by omega) ha (Plateau.persist ht (Nat.le_of_lt hu)) hy

theorem road (h : Rate (All k) q Q) (hc : Chases k q Q N L D)
    (hp : Stability.Pays k q Q C) (hl : L+D*C<B) (ha : Aligned N B) :
    Bill (All k) q Q B C := by
  refine ⟨by omega,fun s b xs hx => hp s b _ xs hx,?_⟩
  intro s b xs ys hx hy hv
  apply Nat.lt_of_not_ge
  exact fun hh => Nat.not_le_of_lt hv (tail_cost h hc hl ha hx hy hh)

end LangtonsAnt.Bilateral.Active.Billing

/-!
# Every positive optimal rate has a two-block bound

For an intermediate optimum obtain the uniform chase and affine
intercept first. At saturation use the elementary length bound;
an overrun there cannot occur.
-/
namespace LangtonsAnt.Bilateral.Active.Billing
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Trigger

variable {s r : State} {v : Point} {E : State → Nat → Prop} {F : Nat → Prop}
  {b i j k n m q z B C D L M N P Q : Nat} {xs ys es : List Nat}

theorem interior (h : Best k q Q) (hq : 0<q) (hl : q<Q) :
    ∃ B C, Bill (All k) q Q B C := by
  obtain ⟨N,L,D,_,hc,_⟩ := Trigger.interior h hq hl
  obtain ⟨C,hp⟩ := Growth.endpoint h hq
  obtain ⟨B,hb,ha⟩ := Billing.length N (L+D*C)
  exact ⟨B,C,road h.1 hc hp hb ha⟩

theorem saturated (E : State → Nat → Prop) (B Q : Nat) (hb : 0<B) :
    Bill E Q Q B 0 := by
  refine ⟨hb,?_,?_⟩
  · intro s b xs hx
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_left Q hx.size
  intro s b xs ys _ hy hv
  exact False.elim (Nat.not_le_of_lt hv (Nat.mul_le_mul_left Q hy.size))

theorem actual (h : Best k q Q) (hq : 0<q) : ∃ B C, Bill (All k) q Q B C := by
  by_cases hl : q<Q
  · exact Billing.interior h hq hl
  have hh := Growth.fits h
  have he : q=Q := by omega
  subst q
  exact ⟨1,0,saturated _ _ _ Nat.zero_lt_one⟩

end LangtonsAnt.Bilateral.Active.Billing

/-!
# Project two visible blocks to a single genuine active profile

The two independent samples need not be ordered. Both sets of
timestamps are shifted by the original start b, not by separate
block starts, keeping the shared boundary at B.
-/
namespace LangtonsAnt.Bilateral.Active.Billing
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Trigger

variable {s r : State} {v : Point} {E : State → Nat → Prop} {F : Nat → Prop}
  {b i j k n m q z B C D L M N P Q : Nat} {xs ys es : List Nat}

def Probe (k M : Nat) (s : State) (i : Nat) := Observed s k M i

theorem recenter {H : Nat} (he : Sampled (Probe k M s) (b+i) n es)
    (hl : i+n≤H)
    (hf : ∀ j, j<H → ∀ k, Observed s k M (b+j) → low r k j) :
    Sampled (low r k) i n (es.map (fun x => x-b)) := by
  refine ⟨?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ he.1
    intro x y hx hy hne heq
    have h₀ := (he.2 _ hx).1
    have h₁ := (he.2 _ hy).1
    change x-b=y-b at heq
    exact hne (by omega)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb,hc⟩ := he.2 y hy
  refine ⟨by omega,by omega,hf _ (by omega) _ ?_⟩
  rw [Nat.add_sub_of_le (by omega : b≤y)]
  exact hc

theorem visible (ha : Bill (All k) q Q B C) (hm : Common (B+B) M) :
    Bill (Probe k M) q Q B C := by
  refine ⟨ha.1,?_,?_⟩
  · intro s b xs hx
    obtain ⟨r,_,_,_,hf,_⟩ := hm.transfer s b
    have hu := recenter (k:=k) (b:=b) (i:=0) hx (by omega : 0+B≤B+B) hf
    have hv := ha.2.1 r 0 _ hu
    rwa [List.length_map] at hv
  intro s b xs ys hx hy hh
  obtain ⟨r,_,_,_,hf,_⟩ := hm.transfer s b
  have hu := recenter (k:=k) (b:=b) (i:=0) hx (by omega : 0+B≤B+B) hf
  have hv := recenter (k:=k) (b:=b) (i:=B) hy (Nat.le_refl _) hf
  have hw := ha.2.2 r 0 _ (ys.map (fun x => x-b)) hu
  rw [Nat.zero_add] at hw
  have hw' := hw hv
  rw [List.length_map,List.length_map] at hw'
  exact hw' hh

end LangtonsAnt.Bilateral.Active.Billing

/-!
# Actual and visible costs obey the same two-block rule

The lookahead is uniform in the source and the start of the
two-block interval. A larger lookahead works as well.
-/
namespace LangtonsAnt.Bilateral.Active.Billing
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Deadline Uniform Optimum Trigger

variable {s r : State} {v : Point} {E : State → Nat → Prop} {F : Nat → Prop}
  {b i j k n m q z B C D L M N P Q : Nat} {xs ys es : List Nat}

theorem certificate (h : Best k q Q) (hq : 0<q) :
    ∃ B C M, Common (B+B) M ∧ Bill (All k) q Q B C ∧
      ∀ D, M≤D → Bill (Probe k D) q Q B C := by
  obtain ⟨B,C,ha⟩ := actual h hq
  obtain ⟨M,hm⟩ := Deadline.common (B+B)
  exact ⟨B,C,M,hm,ha,fun _ hd => visible ha (hm.extend hd)⟩

end LangtonsAnt.Bilateral.Active.Billing
