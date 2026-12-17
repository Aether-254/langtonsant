import ActiveVisible
import ActiveGrowth

/-!
# Visible and complete costs on adjacent windows

At most j sites can be charged to the first j departures. All
other early marks seen before M are still black at lag j.
For complete costs, running the ant j steps can add at most j
active sites.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

theorem spent (s : State) (H : Nat) : FitsCap s H H := by
  refine fits_iff.mpr ⟨visits s H,?_,fun _ hp => hp.1⟩
  rw [visits,List.length_map,List.length_range]
  exact Nat.le_refl _

theorem earlier (hc : FitsCap (run s j) k (M-j)) : FitsCap s (j+k) M := by
  obtain ⟨l,hl,hx⟩ := fits_iff.mp hc
  refine fits_iff.mpr ⟨visits s j ++ l,?_,?_⟩
  · rw [List.length_append,visits,List.length_map,List.length_range]
    omega
  intro p hp
  apply List.mem_append.mpr
  by_cases ht : p ∈ visits s j
  · exact Or.inl ht
  obtain ⟨i,hi,he⟩ := visit_iff.mp hp.1
  have hj : j≤i := Nat.le_of_not_gt fun h => ht (visit_iff.mpr ⟨i,h,he⟩)
  right
  apply hx
  exact ⟨visit_iff.mpr ⟨i-j,by omega,by rwa [← run_add,Nat.add_sub_of_le hj]⟩,
    (unchanged ht).trans hp.2⟩

theorem later (hc : Cap s k) (j : Nat) : Cap (run s j) (k+j) := by
  induction j with
  | zero => exact hc
  | succ j ih => exact Growth.forward ih

theorem enlarge_cap (hc : Cap s k) (hl : k≤l) : Cap s l := by
  obtain ⟨xs,hx,hs⟩ := hc
  exact ⟨xs,Nat.le_trans hx hl,hs⟩

end LangtonsAnt.Bilateral.Active.Deadline

/-!
# A bounded horizon for each finite family of candidate branches

At each branch we may use a different template r and a different
local deadline N. The upper bound M is common to every realization
and includes H as well as that local deadline.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

def Accord (s : State) (H M : Nat) :=
  ∃ r N, H+N≤M ∧ Tracks r H N ∧ Prefix s r (H+N)

theorem Accord.extend (h : Accord s H N) (hl : N≤M) : Accord s H M := by
  obtain ⟨r,i,hi,ht,hp⟩ := h
  exact ⟨r,i,Nat.le_trans hi hl,ht,hp⟩

def Family (k H M : Nat) (xs : List Point) :=
  ∀ s, Fits s k xs → Accord s H M

theorem Family.extend (h : Family k H N xs) (hl : N≤M) : Family k H M xs :=
  fun s hs => (h s hs).extend hl

theorem join (ys : List Point)
    (h : ∀ p ∈ ys, p ∉ xs → ∃ M, Family k H M (p::xs)) :
    ∃ M, ∀ p ∈ ys, p ∉ xs → Family k H M (p::xs) := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons p ys ih =>
    obtain ⟨N,hn⟩ := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq))
    by_cases hp : p ∈ xs
    · refine ⟨N,?_⟩
      intro q hq hf
      rcases List.mem_cons.mp hq with rfl|hq
      · exact False.elim (hf hp)
      · exact hn _ hq hf
    · obtain ⟨M,hm⟩ := h p List.mem_cons_self hp
      refine ⟨N+M,?_⟩
      intro q hq hf
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hm.extend (by omega)
      · exact (hn _ hq hf).extend (by omega)

end LangtonsAnt.Bilateral.Active.Deadline

/-!
# A first disagreement strictly before the deadline grows the mask

The extra entry is proved fresh by Window.fork and is already
active on the input. Hence chains of such disagreements are
bounded by the starting cap.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

theorem tree (k H d : Nat) (xs : List Point) (hd : xs.Nodup)
    (hg : k+1<xs.length+d) : ∃ M, Family k H M xs := by
  induction d generalizing xs with
  | zero =>
    refine ⟨0,?_⟩
    intro s hs
    have hl := Compact.extent hs.2.2.1 hd hs.2.2.2
    omega
  | succ d ih =>
    have hy : Supply (leaf xs) :=
      Supply.of_finite (FiniteState.finiteSupport ⟨xs,(0,0),.north⟩)
    obtain ⟨N,hN⟩ := tracks hy H
    obtain ⟨M,hM⟩ := join (k:=k) (H:=H) (xs:=xs) (visits (leaf xs) (H+N))
      (fun q _ hq => ih (q::xs) (List.nodup_cons.mpr ⟨hq,hd⟩)
        (by rw [List.length_cons];omega))
    refine ⟨H+N+M,?_⟩
    intro s hs
    rcases Window.fork hs with he|⟨t,ht,hq,hf⟩
    · exact ⟨leaf xs,N,by omega,hN,Prefix.of_eq he _⟩
    by_cases hl : t<H+N
    · exact (hM _ (visit_iff.mpr ⟨t,hl,rfl⟩) hq s hf).extend (by omega)
    · exact ⟨leaf xs,N,by omega,hN,fun i hi => (ht.reads i (by omega)).symm⟩

theorem uniform_tree (k H : Nat) : ∃ M, H≤M ∧ Family k H M [] := by
  obtain ⟨N,h⟩ := tree k H (k+2) [] List.nodup_nil (by simp)
  exact ⟨N+H,by omega,h.extend (by omega)⟩

theorem match_crop (h : Family k H M []) (hc : FitsCap s k M) :
    Accord s H M := by
  let a := north (crop s M)
  have hfit : Fits a k [] :=
    ⟨(north_zero _).1,(north_zero _).2,Growth.up (crop_cap hc).rotate,by simp⟩
  obtain ⟨r,N,hn,ht,he⟩ := h a hfit
  have hr : readColor (crop s M)=readColor a := by
    funext i
    simp only [a,north,normalize_readColor]
  exact ⟨r,N,hn,ht,((replay s M).cut hn).trans ((Prefix.of_eq hr _).trans he)⟩

end LangtonsAnt.Bilateral.Active.Deadline

/-!
# The template can be chosen as a crop of this very input

Agreement on H+N reads and the template's active deadline at
lag zero imply equality of its whole tape with that of the crop.
The same tape then serves every j < H, not just lag zero.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

def Covers (s r : State) (H M : Nat) :=
  ∀ j, j<H → ∀ k, FitsCap (run s j) k (M-j) → low r k j

def Profile (s : State) (H M t : Nat) :=
  H≤t ∧ t≤M ∧ FitsCap s (3*H) t ∧ Covers s (crop s t) H M

theorem assemble (h : Accord s H M) (hh : 0<H) (hc : FitsCap s (3*H) M) :
    ∃ t, Profile s H M t := by
  obtain ⟨r,N,hn,ht,he⟩ := h
  have hs : Soon r (H+N) := Window.extend (ht 0 hh) (by omega)
  have hf : FitsCap r (dots s (H+N)).length (H+N) :=
    (he.fits _).mp (Nat.le_refl _)
  have hr := tight_tape he (hf.complete hs)
  refine ⟨H+N,by omega,hn,hc.cut hn,?_⟩
  intro j hj k hv
  have hx := ((he.after (by omega : j+N≤H+N)).fits k).mp (hv.cut (by omega))
  have hy := hx.complete (ht j hj)
  apply cap_tape (s:=run r j) _ hy
  funext i
  rw [read_after,read_after,hr]

theorem many (h : ¬FitsCap s (3*H) M) (hm : H≤M) : Profile s H M H := by
  have hl := spent s H
  have hb : FitsCap s (3*H) H := Nat.le_trans hl (by omega)
  refine ⟨Nat.le_refl _,hm,hb,?_⟩
  intro j hj k hv
  have ht := earlier hv
  have he : 3*H<j+k := by
    unfold FitsCap at h ht
    omega
  exact enlarge_cap (later (crop_cap hl) j) (by omega)

theorem empty (s : State) : Profile s 0 0 0 := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,spent s 0,?_⟩
  intro j hj
  omega

end LangtonsAnt.Bilateral.Active.Deadline

/-!
# One uniform deadline, with no cap supplied in advance

At an expensive starting point the crop at H itself costs at
most H+j at lag j. If the visible cost at 0 exceeds 3H, this
is already cheaper than everything being compared.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

def Common (H M : Nat) := H≤M ∧ ∀ s, ∃ t, Profile s H M t

theorem common (H : Nat) : ∃ M, Common H M := by
  by_cases hh : 0<H
  · obtain ⟨M,hm,hf⟩ := uniform_tree (3*H) H
    refine ⟨M,hm,?_⟩
    intro s
    by_cases hc : FitsCap s (3*H) M
    · exact assemble (match_crop hf hc) hh hc
    · exact ⟨H,many hc hm⟩
  · have he : H=0 := by omega
    subst H
    exact ⟨0,Nat.le_refl _,fun s => ⟨0,empty s⟩⟩

theorem Profile.prefix_eq (h : Profile s H M t) : Prefix s (crop s t) H :=
  (replay _ _).cut h.1

theorem Profile.lag (h : Profile s H M t) (hj : j<H)
    (hc : FitsCap (run s j) k M) : low (crop s t) k j :=
  h.2.2.2 j hj k (hc.cut (Nat.sub_le M j))

theorem Profile.exact (h : Profile s H M t) (hj : j<H) :
    ∃ xs, Stock (run (crop s t) j) xs ∧
      xs.length≤(dots (run s j) (M-j)).length := by
  have hc := h.2.2.2 j hj _ (Nat.le_refl _)
  obtain ⟨xs,hx⟩ := Cap.supply hc
  exact ⟨xs,hx,Compact.extent hc hx.clean (fun p => (hx.mem p).mp)⟩

theorem Common.extend (h : Common H M) (hn : M≤N) : Common H N := by
  refine ⟨Nat.le_trans h.1 hn,?_⟩
  intro s
  obtain ⟨t,ht,hm,hc,hf⟩ := h.2 s
  exact ⟨t,ht,Nat.le_trans hm hn,hc,fun j hj k hv => hf j hj k (hv.cut (by omega))⟩

end LangtonsAnt.Bilateral.Active.Deadline

/-!
# An explicit finite representative for the whole profile

Only initially black cells at lags strictly below t are retained.
Their first H reads and H+1 poses agree with the source. At every
one of the H departures, the complete future-active stock of this
same representative is no larger than the visible stock compared.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

theorem finite_shadow (H : Nat) :
    ∃ M, H≤M ∧ ∀ s, ∃ t, H≤t ∧ t≤M ∧
      (dots s t).length≤3*H ∧ Stock (crop s t) (dots s t) ∧
      FiniteSupport (crop s t).board ∧
      Prefix s (crop s t) H ∧
      (∀ j, j≤H → (run s j).pos=(run (crop s t) j).pos ∧
        (run s j).dir=(run (crop s t) j).dir) ∧
      (∀ j, j<H → ∃ xs, Stock (run (crop s t) j) xs ∧
        xs.length≤(dots (run s j) (M-j)).length) := by
  obtain ⟨M,h⟩ := common H
  refine ⟨M,h.1,?_⟩
  intro s
  obtain ⟨t,ht⟩ := h.2 s
  exact ⟨t,ht.1,ht.2.1,ht.2.2.1,crop_stock _ _,crop_finite _ _,ht.prefix_eq,
    prefix_pose (s:=s) (r:=crop s t) rfl rfl ht.prefix_eq,fun _ hj => ht.exact hj⟩

end LangtonsAnt.Bilateral.Active.Deadline

/-!
# Transfer arbitrary sampled lags and whole windows

A fixed lookahead M at each lag is at least as long as the
remaining lookahead M−j used for the simultaneous profile.
-/
namespace LangtonsAnt.Bilateral.Active.Deadline
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible

variable {s r u : State} {p q : Point} {xs ys : List Point} {es : List Nat}
  {a b d i j k l m n t H L N M R : Nat}

def Observed (s : State) (k M j : Nat) := FitsCap (run s j) k M

theorem Profile.sample (hp : Profile (run s b) H M t)
    (he : Sampled (Observed s k M) b H es) :
    ∃ ys, Sampled (low (crop (run s b) t) k) 0 H ys ∧ ys.length=es.length := by
  apply Density.rebase he
  intro j hj hc
  apply hp.lag hj
  rw [← run_add]
  exact hc

theorem Common.transfer (h : Common H M) (s : State) (b : Nat) :
    ∃ r, FiniteSupport r.board ∧ Cap r (3*H) ∧ Prefix (run s b) r H ∧
      (∀ j, j<H → ∀ k, Observed s k M (b+j) → low r k j) ∧
      (∀ k es, Sampled (Observed s k M) b H es →
        ∃ ys, Sampled (low r k) 0 H ys ∧ ys.length=es.length) := by
  obtain ⟨t,ht⟩ := h.2 (run s b)
  refine ⟨crop (run s b) t,crop_finite _ _,crop_cap ht.2.2.1,ht.prefix_eq,?_,
    fun _ _ he => ht.sample he⟩
  intro j hj k hv
  apply ht.lag hj
  rw [← run_add]
  exact hv

end LangtonsAnt.Bilateral.Active.Deadline
