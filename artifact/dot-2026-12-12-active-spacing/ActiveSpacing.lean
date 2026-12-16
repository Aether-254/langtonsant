import ActiveSweep

/-!
# Two standard stretches ending in opposite-color reads

No physical periodicity after either endpoint is assumed. When both
stretches already cover the 104 positions before the earlier end,
that end must be shared: there is no room for the first mismatch
inside the other still-standard stretch.
-/
namespace LangtonsAnt.Bilateral.Active.Spacing
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost

variable {s r : State} {p q x : Point} {d f : Direction}
  {a b i j k l m n t u v D R T : Nat} {c : Patch s k} {xs ys : List Point}

structure Scar (s : State) (a i : Nat) : Prop where
  before : ∀ j, j<i → readColor s (a+j)=standardColor j
  expected : standardColor i=false
  hit : readColor s (a+i)=true

theorem echo (i : Nat) (hi : 104≤i) : standardColor i=standardColor (i-104) := by
  have h := guide_next (i-104)
  rwa [show 104+(i-104)=i by omega,guide_reads] at h

theorem Scar.previous (h : Scar s a i) (hi : 104≤i) :
    readColor s (a+i-104)=false := by
  rw [show a+i-104=a+(i-104) by omega,h.before (i-104) (by omega),← echo _ hi,h.expected]

theorem Scar.cut (h : Scar s a i) (g : Scar s b j)
    (hi : 104≤i) (hb : b+104≤a+i) : b+j≤a+i := by
  apply Nat.le_of_not_gt
  intro hh
  let z := a+i-b
  have hz : 104≤z ∧ z<j ∧ b+z=a+i := by unfold z;omega
  have he := g.before z hz.2.1
  have hf := g.before (z-104) (by omega)
  rw [hz.2.2,h.hit,echo _ hz.1] at he
  rw [show b+(z-104)=a+i-104 by omega,h.previous hi] at hf
  have hc : true=false := he.trans hf.symm
  contradiction

theorem Scar.same (h : Scar s a i) (g : Scar s a j) : i=j := by
  by_cases h₀ : i<j
  · have he := g.before _ h₀
    rw [h.hit,h.expected] at he
    contradiction
  by_cases h₁ : j<i
  · have he := h.before _ h₁
    rw [g.hit,g.expected] at he
    contradiction
  omega

end LangtonsAnt.Bilateral.Active.Spacing

/-!
# A common bend would force a common return discrepancy

The fixed entrance is relative to each normalized snapshot, not to
absolute coordinates. The return clock is measured from the bend.
-/
namespace LangtonsAnt.Bilateral.Active.Spacing
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost

variable {s r : State} {p q x : Point} {d f : Direction}
  {a b i j k l m n t u v D R T : Nat} {c : Patch s k} {xs ys : List Point}

theorem first (h : Trip c a d x n b t q f) :
    Scar s (n+a) (phase49Time b) := by
  refine ⟨?_,h.bend.1,?_⟩
  · intro j hj
    rw [Nat.add_assoc]
    exact h.outbound hj
  · rw [Nat.add_assoc]
    exact h.bend.2

theorem second (h : Trip c a d x n b t q f) :
    Scar s (n+a+phase49Time b+trailDelay) (t-trailDelay) := by
  have he := Nat.add_sub_of_le h.back.late
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [show n+a+phase49Time b+trailDelay+j=n+(a+phase49Time b+(trailDelay+j)) by omega]
    exact h.inbound (by omega)
  · rw [← (Mirror.standard b).2,he]
    exact h.back.cut.white
  · rw [show n+a+phase49Time b+trailDelay+(t-trailDelay)=n+(a+phase49Time b+t) by omega]
    exact h.endpoint.2.2

theorem shared (h : Trip c a d x n (b+m) (t+104*m) q f)
    (g : Trip c a d x l (b+u) (t+104*u) q f)
    (hl : l+104≤n+phase49Time (b+m))
    (hn : n+104≤l+phase49Time (b+u)) : n=l ∧ m=u := by
  have h₀ := (first h).cut (first g) (by rw [← first_time];omega) (by omega)
  have h₁ := (first g).cut (first h) (by rw [← first_time];omega) (by omega)
  have hh := second h
  rw [Nat.le_antisymm h₁ h₀] at hh
  have he := hh.same (second g)
  have hb := h.back.late
  have hg := g.back.late
  unfold phase49Time at h₀ h₁
  omega

/-- All natural depths are admissible: even depth zero has 1,401
outbound reference reads after the fixed entrance. -/
theorem separation (h : Trip c a d x n (b+m) (t+104*m) q f)
    (g : Trip c a d x l (b+u) (t+104*u) q f)
    (hn : n<l) : n+phase49Time (b+m)<l+104 := by
  apply Nat.lt_of_not_ge
  intro he
  have hh := shared h g he (by rw [← first_time];omega)
  omega

/-- The spacing also controls the extra mark in the first snapshot.
The center x is the fixed entry origin in that normalized frame. -/
theorem radius (h : Trip c a d x n (b+m) (t+104*m) q f)
    (g : Trip c a d x l (b+u) (t+104*u) q f)
    (hn : n<l) (hp : c.extra n p=true) : Near x p ((l-n+470)/52) := by
  have hs := separation h g hn
  rw [← first_time] at hs
  rw [h.launch.marker] at hp
  have he : p=Exception.point d x (b+m+13) := of_decide_eq_true hp
  have hi (y : Point) (r : Nat) : Near x (world d x y) r ↔ Near (0,0) y r := by
    have hz : world d x (0,0)=x := by rw [world,rotatePoint_zero,addPoint_zero]
    have hh := (world_iso d x).near (0,0) y r
    rwa [hz] at hh
  rw [he,Exception.point,hi]
  have hv := trail_seed_run_strip 49
  rw [seed_cycle_pos 49 (by decide)] at hv
  have hw := cycle_weight_check ⟨49,by decide⟩
  simp only [Near,TrailStrip,trailCross,weight] at hv hw ⊢
  omega

def Isolated (P : Nat → Prop) :=
  ∀ D : Nat, ∃ T, ∀ n l, T≤n → n<l → P n → P l → n+D≤l

theorem isolate (hd : Deep c a d x) : Isolated c.sel := by
  obtain ⟨b,t,q,f,_,_,_,hh⟩ := hd
  intro D
  obtain ⟨T,ht⟩ := hh D 0
  refine ⟨T,?_⟩
  intro n l hn hl hs hg
  obtain ⟨m,hm,h₀,_⟩ := ht n hn hs
  obtain ⟨u,_,h₁,_⟩ := ht l (by omega) hg
  have he := separation h₀ h₁ hl
  rw [← first_time] at he
  omega

end LangtonsAnt.Bilateral.Active.Spacing

/-!
# All occurrences of one exact normalized inner stock

Use only the standardness of the literal board on the indicated
list, not a hypothesis on all smaller boards. At most one additional
future-active site is allowed at the sampled times.
-/
namespace LangtonsAnt.Bilateral.Active.Spacing
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost

variable {s r : State} {p q x : Point} {d f : Direction}
  {a b i j k l m n t u v D R T : Nat} {c : Patch s k} {xs ys : List Point}

def literal (xs : List Point) : State :=
  (FiniteState.mk xs (0,0) .north).toState

def Holds (s : State) (xs : List Point) (n : Nat) :=
  Cap (snap s n) (xs.length+1) ∧ ∀ p ∈ xs, Used (snap s n) p

theorem full (h : ¬Moves s) (hd : xs.Nodup) (hp : p ∉ xs) :
    ¬Frequent (fun n => Holds s xs n ∧ Used (snap s n) p) := by
  intro ht
  obtain ⟨R,hr⟩ := enclosed (p::xs)
  obtain ⟨T,hT⟩ := far h R
  obtain ⟨n,hn,⟨hc,hs⟩,hh⟩ := ht T
  obtain ⟨q,hq,hf⟩ := hT n hn
  have hu : q ∉ p::xs := fun hg => hf (hr q hg)
  have he := List.nodup_cons.mpr ⟨hu,List.nodup_cons.mpr ⟨hp,hd⟩⟩
  have hm : ∀ r ∈ q::p::xs, Used (snap s n) r := by
    intro r hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact hq
    rcases List.mem_cons.mp hg with rfl|hg
    · exact hh
    · exact hs r hg
  have hg := extent hc he hm
  rw [List.length_cons,List.length_cons] at hg
  omega

theorem finite_gap {P : Nat → Prop} (h : ¬Frequent P) : Isolated P := by
  intro D
  apply Classical.byContradiction
  intro he
  apply h
  intro N
  apply Classical.byContradiction
  intro hg
  exact he ⟨N,fun n _ hn _ hs _ => False.elim (hg ⟨n,hn,hs⟩)⟩

theorem profile (h : ¬Moves s) (hd : xs.Nodup) (hs : EventuallyStandard (literal xs)) :
    Isolated (Holds s xs) := by
  by_cases ht : Frequent (Holds s xs)
  · let c : Patch s (xs.length+1) :=
      ⟨Holds s xs,xs,ht,fun _ hh => hh.1,hd,fun _ hh => hh.2,
        fun _ hp => full h hd hp⟩
    have he : EventuallyStandard c.core := hs
    obtain ⟨a,d,x,ha⟩ := EventuallyStandard.enters c.finite he
    exact isolate (deep (ray_of_entry c ha (Nat.le_refl _) h) h)
  · exact finite_gap ht

theorem floor (h : ¬Moves s) (hf : Floor k)
    (hd : xs.Nodup) (hl : xs.length<k) : Isolated (Holds s xs) :=
  profile h hd (hf.below (fun _ hp => of_decide_eq_true hp) hl)

end LangtonsAnt.Bilateral.Active.Spacing
