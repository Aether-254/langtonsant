import FoldVariation

/-!
# Forgetting the preparation after a bounded number of columns

If all artificial excursions really return by B, none reaches the
column D = floor((B+2)/4). A D-edge patch therefore expresses its
last signature entirely in terms of the terminal walk, costing at
most D·B ant steps when each edge delay is at most B.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def depth (B : Nat) := (B+2)/4

def allowance (B : Nat) := ((B-2)*depth B)/4

variable {B n q : Nat} {l r : List Int} {d y : Int} {b : Board}

theorem Ready.forget (h : Ready B (launch b y) l) (hn : depth B≤n) :
    past B (n:Int) (launch b y) l=[] := by
  induction l generalizing b y with
  | nil => rfl
  | cons z l ih =>
    rw [Ready] at h
    obtain ⟨hw,hr⟩ := h
    have hh (j : Nat) (_ : 0≤j) (hj : j<duration B (launch b y)) :
        (run (launch b y) j).pos.1<(n:Int) := by
      have := peak_cost rfl rfl hw hj
      unfold depth at hn
      omega
    rw [past,visits_still (Nat.zero_le _) hh,visits,List.nil_append,ih hr]

theorem Settled.forget (h : Settled B l) (hn : depth B≤n) : prior B l (n:Int)=[] :=
  Ready.forget h hn

theorem Patch.heights (h : Patch B n l r d q) (hs : Settled B l)
    (hn : depth B≤n) (hp : 0<n) :
    (eastEntries (n:Int) (seed B l) q).map (row (seed B l))=heights (d,r) := by
  obtain ⟨hx,hd⟩ := seed_pose B r
  have hi (j : Nat) (hj : j<1) : 0≤(run (seed B r) j).pos.1 := by
    rw [show j=0 by omega,run_zero,hx];omega
  have hh := h.extend hi 0 (by decide)
  have ho := (seed_pose B l).1
  rw [Int.zero_add,hs.forget hn,List.nil_append,
    visits_entries,stamp_off (by omega),List.nil_append,
    visits_zero hd hx (by decide) hi] at hh
  have he : prior B r 0 ++ [(seed B r).pos.2]=0::r := past_zero h.fuel _ _ _
  rw [he] at hh
  exact hh

theorem Patch.expense (h : Patch B n l r d q) (hs : Settled B l)
    (hn : depth B≤n) (hp : 0<n) :
    EvenAt 0 r ∧ 2*n+4*expense 0 r≤q := by
  obtain ⟨hx,hd⟩ := seed_pose B l
  obtain ⟨he,hh⟩ := ledger_cost hx hd (h.heights hs hn hp)
  exact ⟨he,by omega⟩

theorem elapsed_le (B : Nat) (l : List Int) (n : Nat) : elapsed B l n≤B*n := by
  induction n with
  | zero => rw [elapsed,Nat.mul_zero];omega
  | succ n ih =>
    have hh : delay B (climb B l n)≤B := by
      by_cases h : 0<delay B (climb B l n)
      · exact (delay_window h).1
      omega
    rw [elapsed,Nat.mul_succ]
    omega

theorem live_segment_cost (h : ∀ j, j≤depth B → live B (climb B l j)=true)
    (hb : 2≤B) : EvenAt 0 (climb B l (depth B)) ∧
    expense 0 (climb B l (depth B))≤allowance B := by
  have hd : 0<depth B := by rw [depth];omega
  have hs : Settled B l := (live_iff.mp (h 0 (Nat.zero_le _))).1
  obtain ⟨he,hh⟩ := ((live_chain h).patch hd).expense hs (Nat.le_refl _) hd
  have hu := elapsed_le B l (depth B)
  have hv : B*depth B=(B-2)*depth B+2*depth B := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hb]
  rw [allowance]
  exact ⟨he,by omega⟩

#print axioms Settled.forget
#print axioms Patch.heights
#print axioms Patch.expense
#print axioms live_segment_cost

end LangtonsAnt.FreshPieces.Fold
