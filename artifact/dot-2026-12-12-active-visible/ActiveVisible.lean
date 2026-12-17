import ActiveWindow

/-!
# Read agreement on a half-open prefix

A prefix records departures from times 0 through M−1. The poses
and board outside the subsequent path need not agree.
-/
namespace LangtonsAnt.Bilateral.Active.Visible
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Descent Window

variable {s r u : State} {p q : Point} {xs ys : List Point}
  {i j n m b k l H L M N : Nat}

def Prefix (s r : State) (M : Nat) := ∀ i, i<M → readColor s i=readColor r i

theorem Prefix.of_eq (h : readColor s=readColor r) (M : Nat) : Prefix s r M :=
  fun i _ => congrFun h i

theorem Prefix.symm (h : Prefix s r M) : Prefix r s M := fun i hi => (h i hi).symm

theorem Prefix.trans (h : Prefix s r M) (g : Prefix r u M) : Prefix s u M :=
  fun i hi => (h i hi).trans (g i hi)

theorem Prefix.cut (h : Prefix s r M) (hl : N≤M) : Prefix s r N :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hl)

theorem Prefix.after (h : Prefix s r M) (hl : j+N≤M) :
    Prefix (run s j) (run r j) N := by
  intro i hi
  rw [read_after,read_after]
  exact h _ (by omega)

theorem Prefix.rotate (h : Prefix s r M) : Prefix (north s) (north r) M := by
  intro i hi
  simp only [north,normalize_readColor]
  exact h i hi

theorem Prefix.tapes (h : Prefix s r M) : Focus.tape M s=Focus.tape M r := by
  unfold Focus.tape
  exact List.map_inj_left.mpr (fun i hi => h i (List.mem_range.mp hi))

theorem Prefix.from_tapes (h : Focus.tape M s=Focus.tape M r) : Prefix s r M :=
  fun i hi => List.map_inj_left.mp h i (List.mem_range.mpr hi)

end LangtonsAnt.Bilateral.Active.Visible

/-!
# Black at the snapshot, queried by the deadline

The color used here is the snapshot color even if the site is
visited several times. At its first query this is precisely the
color read by the ant.
-/
namespace LangtonsAnt.Bilateral.Active.Visible
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Descent Window

variable {s r u : State} {p q : Point} {xs ys : List Point}
  {i j n m b k l H L M N : Nat}

def Seen (s : State) (M : Nat) (p : Point) :=
  p ∈ visits s M ∧ s.board p=true

theorem Seen.used (h : Seen s M p) : Used s p := by
  obtain ⟨i,_,hi⟩ := visit_iff.mp h.1
  exact ⟨⟨i,hi⟩,h.2⟩

theorem Seen.extend (h : Seen s N p) (hl : N≤M) : Seen s M p := by
  obtain ⟨i,hi,hp⟩ := visit_iff.mp h.1
  exact ⟨visit_iff.mpr ⟨i,Nat.lt_of_lt_of_le hi hl,hp⟩,h.2⟩

theorem Seen.place (h : Seen s M p) :
    ∃ q, Seen (north s) M q ∧ absolute s q=p := by
  obtain ⟨i,hi,hp⟩ := visit_iff.mp h.1
  rw [at_step s i] at hp
  refine ⟨(run (north s) i).pos,⟨visit_iff.mpr ⟨i,hi,rfl⟩,?_⟩,hp⟩
  apply And.right ((active s _).mpr ?_)
  rw [hp]
  exact h.used

theorem Seen.move (h : Seen s M p) (hp : s.pos=r.pos) (hd : s.dir=r.dir)
    (he : Prefix s r M) : Seen r M p := by
  have pos (i : Nat) (hi : i≤M) := (prefix_pose hp hd he i hi).1
  obtain ⟨i,hi,hp₀⟩ := visit_iff.mp h.1
  obtain ⟨k,hk,hf⟩ := exists_first_nat (fun j => (run s j).pos=p) ⟨i,hp₀⟩
  have hk' : k<M := by
    by_cases e : i<k
    · exact False.elim (hf i e hp₀)
    · omega
  have hx : p ∉ visits s k := by
    intro hv
    obtain ⟨j,hj,hg⟩ := visit_iff.mp hv
    exact hf j hj hg
  have hy : p ∉ visits r k := by
    intro hv
    obtain ⟨j,hj,hg⟩ := visit_iff.mp hv
    exact hf j hj ((pos j (by omega)).trans hg)
  have hq : (run r k).pos=p := (pos k (by omega)).symm.trans hk
  have hb := he k hk'
  rw [readColor,readColor,hk,hq,unchanged hx,unchanged hy] at hb
  exact ⟨visit_iff.mpr ⟨k,hk',hq⟩,hb.symm.trans h.2⟩

end LangtonsAnt.Bilateral.Active.Visible

/-!
# An executable duplicate-free count

No choice of a witness list is needed to evaluate the predicate.
The order of the returned list is irrelevant to the count.
-/
namespace LangtonsAnt.Bilateral.Active.Visible
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Descent Window

variable {s r u : State} {p q : Point} {xs ys : List Point}
  {i j n m b k l H L M N : Nat}

def distinct : List Point → List Point
  | [] => []
  | p::l => if p ∈ l then distinct l else p::distinct l

theorem mem_distinct (xs : List Point) (p : Point) :
    p ∈ distinct xs ↔ p ∈ xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [distinct,List.mem_cons]
    split
    · rename_i hq
      rw [ih]
      exact ⟨Or.inr,fun h => h.elim (fun he => he.symm ▸ hq) id⟩
    · rw [List.mem_cons,ih]

theorem distinct_clean (xs : List Point) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons q xs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i hq
      exact List.nodup_cons.mpr ⟨fun he => hq ((mem_distinct _ _).mp he),ih⟩

def dots (s : State) (M : Nat) := distinct ((visits s M).filter s.board)

def FitsCap (s : State) (k M : Nat) := (dots s M).length≤k

def watch (s : State) (k M : Nat) := decide ((dots s M).length≤k)

theorem watch_iff : watch s k M=true ↔ FitsCap s k M := decide_eq_true_iff

theorem dots_clean (s : State) (M : Nat) : (dots s M).Nodup := distinct_clean _

theorem dots_iff : p ∈ dots s M ↔ Seen s M p := by
  rw [dots,mem_distinct,List.mem_filter]
  rfl

theorem fits_iff :
    FitsCap s k M ↔ ∃ xs : List Point, xs.length≤k ∧ ∀ p, Seen s M p → p ∈ xs := by
  constructor
  · exact fun h => ⟨_,h,fun _ => dots_iff.mpr⟩
  · rintro ⟨xs,hx,hh⟩
    have hs : dots s M ⊆ xs := fun p hp => hh p (dots_iff.mp hp)
    exact Nat.le_trans ((dots_clean _ _).length_le_of_subset hs) hx

theorem FitsCap.cut (h : FitsCap s k M) (hl : N≤M) : FitsCap s k N := by
  obtain ⟨xs,hx,hs⟩ := fits_iff.mp h
  exact fits_iff.mpr ⟨xs,hx,fun p hp => hs p (hp.extend hl)⟩

theorem of_cap (h : Cap s k) (M : Nat) : FitsCap s k M := by
  obtain ⟨xs,hx,hs⟩ := h
  exact fits_iff.mpr ⟨xs,hx,fun p hp => hs p hp.used⟩

theorem FitsCap.complete (h : FitsCap s k M) (hs : Soon s M) : Cap s k :=
  ⟨dots s M,h,fun p hp => dots_iff.mpr ⟨hs p hp,hp.2⟩⟩

end LangtonsAnt.Bilateral.Active.Visible

/-!
# Truncate the starting board to the black sites seen by the deadline

The truncated state has the original pose, is finite and retains
no unused black sites. Equality concerns the first M reads, not
the complete future.
-/
namespace LangtonsAnt.Bilateral.Active.Visible
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Descent Window

variable {s r u : State} {p q : Point} {xs ys : List Point}
  {i j n m b k l H L M N : Nat}

def crop (s : State) (M : Nat) : State := replace s (dots s M)

theorem crop_ink : (crop s M).board p=true ↔ Seen s M p :=
  (replace_ink _ _ _).trans dots_iff

theorem avoid (hp : s.pos=r.pos) (hd : s.dir=r.dir)
    (hb : ∀ p ∈ visits s M, s.board p=r.board p) : Prefix s r M := by
  have h (i : Nat) (hi : i<M) : delta s r (run s i).pos=false := by
    rw [delta,hb _ (visit_iff.mpr ⟨i,hi,rfl⟩)]
    cases r.board (run s i).pos <;> rfl
  have he := masked hp.symm hd.symm
  intro j hj
  unfold readColor
  rw [show run r j=perturb (delta s r) (run s j) from
    (congrArg (fun a => run a j) he).trans
      (run_perturb_avoids _ _ j (fun i hi => h i (by omega)))]
  change _=((run s j).board (run s j).pos ^^ delta s r (run s j).pos)
  rw [h j hj,Bool.xor_false]

theorem replay (s : State) (M : Nat) : Prefix s (crop s M) M := by
  apply avoid (s:=s) (r:=crop s M) rfl rfl
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [crop_ink,Seen,and_iff_right hp]

theorem crop_stock (s : State) (M : Nat) : Stock (crop s M) (dots s M) := by
  refine ⟨dots_clean _ _,?_⟩
  intro p
  rw [dots_iff]
  constructor
  · exact fun h => (h.move (r:=crop s M) rfl rfl (replay s M)).used
  · exact fun h => crop_ink.mp h.2

theorem crop_soon (s : State) (M : Nat) : Soon (crop s M) M := by
  intro p hp
  exact ((crop_ink.mp hp.2).move (r:=crop s M) rfl rfl (replay s M)).1

theorem crop_finite (s : State) (M : Nat) : FiniteSupport (crop s M).board :=
  FiniteState.finiteSupport ⟨dots s M,s.pos,s.dir⟩

theorem crop_cap (h : FitsCap s k M) : Cap (crop s M) k :=
  ⟨dots s M,h,fun p => ((crop_stock s M).mem p).mpr⟩

end LangtonsAnt.Bilateral.Active.Visible

/-!
# A finite-word characterization valid at every pose

If another state follows the same read word, every seen site is
seen there too, in normalized coordinates. A finite-cap witness
need not have the same absolute pose.
-/
namespace LangtonsAnt.Bilateral.Active.Visible
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Descent Window

variable {s r u : State} {p q : Point} {xs ys : List Point}
  {i j n m b k l H L M N : Nat}

theorem Prefix.visible (he : Prefix s r M) (hc : Cap r k) : FitsCap s k M := by
  obtain ⟨xs,hl,hx⟩ := hc.rotate
  refine fits_iff.mpr ⟨xs.map (absolute s),by rwa [List.length_map],?_⟩
  intro p hp
  obtain ⟨q,hq,hv⟩ := hp.place
  have ha := (north_zero s).1.trans (north_zero r).1.symm
  have hd := (north_zero s).2.trans (north_zero r).2.symm
  exact List.mem_map.mpr ⟨q,hx q (hq.move ha hd he.rotate).used,hv⟩

theorem realization :
    FitsCap s k M ↔ ∃ r, FiniteSupport r.board ∧ Cap r k ∧ Soon r M ∧ Prefix s r M :=
  ⟨fun h => ⟨crop s M,crop_finite _ _,crop_cap h,crop_soon _ _,replay s M⟩,
    fun ⟨_,_,hc,_,he⟩ => he.visible hc⟩

theorem Prefix.fits (he : Prefix s r M) (k : Nat) :
    FitsCap s k M ↔ FitsCap r k M :=
  ⟨fun h => (he.symm.trans (replay s M)).visible (crop_cap h),
    fun h => (he.trans (replay r M)).visible (crop_cap h)⟩

theorem Prefix.count (he : Prefix s r M) :
    (dots s M).length=(dots r M).length :=
  Nat.le_antisymm ((he.fits _).mpr (Nat.le_refl _)) ((he.fits _).mp (Nat.le_refl _))

theorem Prefix.cropped (he : Prefix s r M) :
    readColor (crop s M)=readColor (crop r M) := by
  have h := ((replay s M).symm.trans he).trans (replay r M)
  have ha := (north_zero (crop s M)).1.trans (north_zero (crop r M)).1.symm
  have hd := (north_zero (crop s M)).2.trans (north_zero (crop r M)).2.symm
  have hs := (crop_soon s M).north
  have hr := (crop_soon r M).north
  funext j
  apply same_reads (supplied hs.tight) _ j
  intro p
  exact ⟨prefix_active ha hd h.rotate hs,prefix_active ha.symm hd.symm h.symm.rotate hr⟩

end LangtonsAnt.Bilateral.Active.Visible

/-!
# The exact finite minimum and equality case

A competing realization can use any pose, and its cost is its
whole future-active set. Meeting the exact minimum forces the
entire future read tape of the cropped state.
-/
namespace LangtonsAnt.Bilateral.Active.Visible
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Descent Window

variable {s r u : State} {p q : Point} {xs ys : List Point}
  {i j n m b k l H L M N : Nat}

theorem tight_soon (he : Prefix s r M) (hc : Cap r (dots s M).length) : Soon r M := by
  rw [he.count] at hc
  intro p hp
  by_cases hm : p ∈ dots r M
  · exact (dots_iff.mp hm).1
  have hlist : ∀ q ∈ p::dots r M, Used r q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hh
    · exact hp
    · exact (dots_iff.mp hh).used
  have hh := Compact.extent hc (List.nodup_cons.mpr ⟨hm,dots_clean r M⟩) hlist
  rw [List.length_cons] at hh
  omega

theorem tight_tape (he : Prefix s r M) (hc : Cap r (dots s M).length) :
    readColor r=readColor (crop s M) := by
  have hs := tight_soon he hc
  have h := he.symm.trans (replay s M)
  have ha := (north_zero r).1.trans (north_zero (crop s M)).1.symm
  have hd := (north_zero r).2.trans (north_zero (crop s M)).2.symm
  have hr := hs.north
  have hu := (crop_soon s M).north
  funext j
  apply same_reads (supplied hr.tight) _ j
  intro p
  exact ⟨prefix_active ha hd h.rotate hr,prefix_active ha.symm hd.symm h.symm.rotate hu⟩

theorem sharp (he : Prefix s r M) :
    Cap r (dots s M).length ↔ readColor r=readColor (crop s M) :=
  ⟨tight_tape he,fun h => cap_tape h.symm (crop_cap (Nat.le_refl _))⟩

end LangtonsAnt.Bilateral.Active.Visible
