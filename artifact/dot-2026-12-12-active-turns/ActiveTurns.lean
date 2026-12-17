import ActiveSpiral

/-!
# Single-step and two-step active count bounds

A return from above a fixed cap to the cap must start on black.
Starting at the cap, any black departure at the second step
returns to or below the cap. Neither statement requires a period.
-/
namespace LangtonsAnt.Bilateral.Active.Turns
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Threshold Spiral

variable {s : State} {v p : Point} {d : Direction} {i b n t J k P : Nat}

theorem descending (hl : ¬Cap s k) (hr : Cap (step s) k) : s.board s.pos=true := by
  apply Classical.byContradiction
  intro hn
  apply hl
  obtain ⟨xs,hx,hc⟩ := hr
  refine ⟨xs,hx,?_⟩
  intro p hp
  have he : p≠s.pos := by
    rintro rfl
    exact hn hp.2
  exact hc p ((unchanged_off he).mpr hp)

theorem paid (hc : Cap s k) (hb : (step s).board (step s).pos=true) :
    Cap (step (step s)) k := by
  have hy := Growth.forward hc
  obtain ⟨xs,hx⟩ := hy.supply
  have hl := Compact.extent hy hx.clean (fun p => (hx.mem p).mp)
  have hh := hx.outflow hb
  refine ⟨_,?_,fun p => (hh.mem p).mpr⟩
  rw [List.length_erase_of_mem (hx.head.mpr hb)]
  omega

def Solo (s : State) (J b : Nat) := low s J b ∧ ¬low s J (b+1)

def Skip (s : State) (J b : Nat) := Solo s J b ∧ low s J (b+2)

theorem skip_iff (ha : Solo s J b) : Skip s J b ↔ readColor s (b+1)=true :=
  ⟨fun h => descending (s:=run s (b+1)) ha.2 h.2,
    fun hh => ⟨ha,paid (s:=run s b) ha.1 hh⟩⟩

end LangtonsAnt.Bilateral.Active.Turns

/-!
# A low pair forces the next low at offset three

Transport the dark reading from a positive shift by the period to
cover b=0, without assuming an available backward extension.
-/
namespace LangtonsAnt.Bilateral.Active.Turns
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Threshold Spiral

variable {s : State} {v p : Point} {d : Direction} {i b n t J k P : Nat}

theorem translates (hg : HighwayFrom s 0 P v) (hp : 0<P) : Translates s 0 :=
  ⟨P,v,hp,hg.drift_ne_zero hp,hg⟩

theorem pair_word (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (ha : Duo s J b) : WWB (run s b) := by
  have ht := translates hg hp
  have hw : WWB (run s (b+P)) := by
    have hx := ahead hg ha
    obtain ⟨i,hi⟩ : ∃ i, b+P=i+1 := ⟨b+P-1,by omega⟩
    rw [hi] at hx ⊢
    exact Spiral.words h ht hx
  have he : readColor s (b+2+P)=true := by
    rw [show b+2+P=b+P+2 by omega]
    exact hw.2.2
  rw [hg.reads_periodic (Nat.zero_le (b+2))] at he
  exact ⟨pale h (run_translates ht b) ha.1,
    pale h (run_translates ht (b+1)) ha.2,he⟩

theorem restart (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (ha : Duo s J b) : low s J (b+3) :=
  paid (s:=run s (b+1)) ha.2 (pair_word h hg hp ha).2.2

theorem final (h : Minimal J) (ht : Translates s 0) (ha : Duo s J b) (hn : b<n) :
    (run s n).pos≠(run s b).pos := by
  intro he
  have hs := run_translates ht b
  have hr : Scanned (step (run s b)) (run s b).pos := by
    refine ⟨n-(b+1),?_⟩
    change (run (run s (b+1)) _).pos=_
    rw [← run_add,Nat.add_sub_of_le hn,he]
  have hd := dark h hs ha.2 hr
  exact Bool.noConfusion (hd.symm.trans (pale h hs ha.1))

end LangtonsAnt.Bilateral.Active.Turns

/-!
# The symbolic pose maps of paired and isolated low blocks

A = white, white, black. B = white, black, requiring the next
low at lag two. The tip of A is the query just before its black
turn.
-/
namespace LangtonsAnt.Bilateral.Active.Turns
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Threshold Spiral

variable {s : State} {v p : Point} {d : Direction} {i b n t J k P : Nat}

def view (s : State) (i : Nat) := ((run s i).pos,(run s i).dir)

def pairMove (x : Point × Direction) := (Spiral.route x.1 x.2,x.2.right)

def skipMove (x : Point × Direction) := (move (move x.1 x.2.right) x.2,x.2)

def tip (x : Point × Direction) := move (move x.1 x.2.right) x.2.right.right

theorem advance (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (ha : Duo s J b) (ht : b+3=t) : view s t=pairMove (view s b) := by
  subst t
  have hx := Spiral.shift (pair_word h hg hp ha)
  exact Prod.ext hx.1 hx.2

theorem corner_at (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (ha : Duo s J b) (ht : b+2=t) : (view s t).1=tip (view s b) := by
  subst t
  obtain ⟨hx,hy,_⟩ := pair_word h hg hp ha
  change (step (step (run s b))).pos=_
  rw [(turn_right hy).1,(turn_right hx).1,(turn_right hx).2]
  rfl

end LangtonsAnt.Bilateral.Active.Turns

/-!
# A skip restores the heading
-/
namespace LangtonsAnt.Bilateral.Active.Turns
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Threshold Spiral

variable {s : State} {v p : Point} {d : Direction} {i b n t J k P : Nat}

theorem skip (h : Minimal J) (ht : Translates s 0)
    (ha : Skip s J b) (hl : b+2=t) : view s t=skipMove (view s b) := by
  subst t
  have hx := pale h (run_translates ht b) ha.1.1
  have hy : (step (run s b)).board (step (run s b)).pos=true :=
    (skip_iff ha.1).mp ha
  change ((step (step (run s b))).pos,(step (step (run s b))).dir)=_
  rw [(left_turn hy).1,(left_turn hy).2,(turn_right hx).1,(turn_right hx).2]
  have hd : (run s b).dir.right.left=(run s b).dir := by cases (run s b).dir <;> rfl
  rw [hd]
  rfl

theorem cancels (x : Point × Direction) :
    tip (pairMove (skipMove (pairMove (pairMove (pairMove x)))))=x.1 := by
  obtain ⟨p,d⟩ := x
  cases d <;> apply Prod.ext <;>
    simp [tip,pairMove,skipMove,Spiral.route,move,Direction.right] <;> omega

end LangtonsAnt.Bilateral.Active.Turns

/-!
# A forbidden contact at lag sixteen

The third A ends at lag nine. The B is isolated with the next
low at eleven; the fifth block starts then, the sixth at fourteen.
-/
namespace LangtonsAnt.Bilateral.Active.Turns
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Threshold Spiral

variable {s : State} {v p : Point} {d : Direction} {i b n t J k P : Nat}

theorem contact (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (h₀ : Duo s J b) (h₁ : Duo s J (b+3)) (h₂ : Duo s J (b+6))
    (h₃ : Skip s J (b+9)) (h₄ : Duo s J (b+11)) (h₅ : Duo s J (b+14)) :
    (view s (b+16)).1=(view s b).1 := by
  rw [corner_at h hg hp h₅ (show b+14+2=b+16 by omega),
    advance h hg hp h₄ (show b+11+3=b+14 by omega),
    skip h (translates hg hp) h₃ (show b+9+2=b+11 by omega),
    advance h hg hp h₂ (show b+6+3=b+9 by omega),
    advance h hg hp h₁ (show b+3+3=b+6 by omega),
    advance h hg hp h₀ rfl]
  exact cancels _

end LangtonsAnt.Bilateral.Active.Turns

/-!
# Exclude AAABAA on any immediate translating source
-/
namespace LangtonsAnt.Bilateral.Active.Turns
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Threshold Spiral

variable {s : State} {v p : Point} {d : Direction} {i b n t J k P : Nat}

theorem never (h : Minimal J) (ht : Translates s 0) (ha : Duo s J b) (hn : b<n) :
    (view s n).1≠(view s b).1 :=
  final h ht ha hn

theorem blocked (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (h₀ : Duo s J b) (h₁ : Duo s J (b+3)) (h₂ : Duo s J (b+6))
    (h₃ : Solo s J (b+9)) (h₄ : Duo s J (b+11)) (h₅ : Duo s J (b+14)) :
    False :=
  never h (translates hg hp) h₀ (by omega : b<b+16)
    (contact h hg hp h₀ h₁ h₂ ⟨h₃,h₄.1⟩ h₄ h₅)

end LangtonsAnt.Bilateral.Active.Turns
