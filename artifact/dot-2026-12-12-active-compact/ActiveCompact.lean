import ActiveFocus

/-!
# A finite limit of normalized active bitmaps

At a selected time erase all inactive black sites, move the origin
to the ant and turn the heading north. Keep only a maximal persistent
subset along a cofinal subsequence. Membership is about future use
from each snapshot, not future use from the limit itself.
-/
namespace LangtonsAnt.Bilateral.Active.Compact
open Trim Debit Focus Onset Onset.Cost

variable {s r : State} {p q : Point} {i j n k t m R N : Nat} {xs ys : List Point}

def Cap (s : State) (k : Nat) := ∃ xs : List Point, xs.length≤k ∧ ∀ p, Used s p → p ∈ xs

def snap (s : State) (n : Nat) := north (run s n)

theorem Cap.supply (h : Cap s k) : Supply s := by
  obtain ⟨_,_,hc⟩ := h
  exact Supply.of_cover hc

theorem Cap.rotate (h : Cap s k) : Cap (north s) k := by
  obtain ⟨xs,hl,hb⟩ := h
  let undo := fun q => rotatePoint (inverseRotation s.dir) (subPoint q s.pos)
  refine ⟨xs.map undo,by rwa [List.length_map],?_⟩
  intro p hp
  exact List.mem_map.mpr ⟨absolute s p,hb _ ((active s p).mp hp),
    by simp only [undo,absolute,world,subPoint_addPoint,rotatePoint_inverse]⟩

theorem Cap.unrotate (h : Cap (north s) k) : Cap s k := by
  obtain ⟨xs,hx,hf⟩ := h
  refine ⟨xs.map (absolute s),by rwa [List.length_map],?_⟩
  intro q hq
  obtain ⟨p,hp⟩ := world_full s.dir s.pos q
  refine List.mem_map.mpr ⟨p,hf p ((active s p).mpr ?_),hp⟩
  rw [absolute,hp]
  exact hq

theorem capped (h : Has s k) : Cap s k := by
  obtain ⟨xs,hx,hl⟩ := h
  exact ⟨xs,Nat.le_of_eq hl,fun p => (hx.mem p).mpr⟩

def Frequent (P : Nat → Prop) := ∀ N, ∃ n, N≤n ∧ P n

structure Patch (s : State) (k : Nat) where
  sel : Nat → Prop
  marks : List Point
  often : Frequent sel
  small : ∀ n, sel n → Cap (snap s n) k
  clean : marks.Nodup
  marked : ∀ n, sel n → ∀ p ∈ marks, Used (snap s n) p
  full : ∀ p, p ∉ marks → ¬Frequent (fun n => sel n ∧ Used (snap s n) p)

theorem extent (h : Cap s k) (hd : xs.Nodup)
    (hx : ∀ p ∈ xs, Used s p) : xs.length≤k := by
  obtain ⟨ys,hl,hc⟩ := h
  have hs : xs ⊆ ys := fun p hp => hc p (hx p hp)
  exact Nat.le_trans (hd.length_le_of_subset hs) hl

theorem enlarge (d : Nat) (P : Nat → Prop) (hp : Frequent P)
    (hs : ∀ n, P n → Cap (snap s n) k)
    (xs : List Point) (hd : xs.Nodup)
    (hb : ∀ n, P n → ∀ p ∈ xs, Used (snap s n) p)
    (hm : k < xs.length+d) : Nonempty (Patch s k) := by
  induction d generalizing P xs with
  | zero =>
    obtain ⟨n,_,hn⟩ := hp 0
    have := extent (hs n hn) hd (hb n hn)
    omega
  | succ d ih =>
    by_cases h : ∃ q, q ∉ xs ∧ Frequent (fun n => P n ∧ Used (snap s n) q)
    · obtain ⟨q,hq,ht⟩ := h
      refine ih _ ht (fun n hn => hs n hn.1) (q::xs)
        (List.nodup_cons.mpr ⟨hq,hd⟩) ?_ (by rw [List.length_cons];omega)
      intro n hn r hr
      rcases List.mem_cons.mp hr with rfl | he
      · exact hn.2
      · exact hb n hn.1 r he
    · exact ⟨⟨P,xs,hp,hs,hd,hb,fun q hn ht => h ⟨q,hn,ht⟩⟩⟩

theorem patch (h : Often (fun r => Cap r k) s) : Nonempty (Patch s k) :=
  enlarge (k+1) (fun n => Cap (run s n) k) h (fun _ hn => hn.rotate)
    [] List.nodup_nil (by simp) (by simp)

theorem enclosed (xs : List Point) : ∃ R, ∀ p ∈ xs, Near (0,0) p R := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨R+p.1.natAbs+p.2.natAbs,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | he
    · simp only [Near]
      omega
    · have := hR q he
      unfold Near at this ⊢
      omega

theorem far (h : ¬Moves s) (R : Nat) : ∃ T, ∀ n, T≤n →
    ∃ p, Used (snap s n) p ∧ ¬Near (0,0) p R := by
  obtain ⟨T,ht⟩ := distant h R
  refine ⟨T,?_⟩
  intro n hn
  obtain ⟨q,hq,he⟩ := ht n hn
  let r := run s n
  obtain ⟨p,hp⟩ := world_full r.dir r.pos q
  have hz : world r.dir r.pos (0,0)=r.pos := by
    rw [← (north_zero r).1]
    exact congrArg State.pos (placed r)
  refine ⟨p,(active r p).mpr ?_,?_⟩
  · rw [absolute,hp]
    exact hq
  · intro hh
    have hh' := ((world_iso r.dir r.pos).near _ _ _).mpr hh
    rw [hz,hp] at hh'
    exact he hh'

namespace Patch

variable (c : Patch s k)

def core : State := (FiniteState.mk c.marks (0,0) .north).toState

theorem ink (p : Point) : c.core.board p=true ↔ p ∈ c.marks := decide_eq_true_iff

theorem finite : FiniteSupport c.core.board :=
  ⟨c.marks,fun p => (c.ink p).mp⟩

theorem drop (h : ¬Moves s) : c.marks.length<k := by
  obtain ⟨R,hr⟩ := enclosed c.marks
  obtain ⟨T,ht⟩ := far h R
  obtain ⟨n,hn,hs⟩ := c.often T
  obtain ⟨p,hp,he⟩ := ht n hn
  have hu : p ∉ c.marks := fun hm => he (hr p hm)
  have hd : (p::c.marks).Nodup := List.nodup_cons.mpr ⟨hu,c.clean⟩
  have hh : ∀ q ∈ p::c.marks, Used (snap s n) q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact hp
    · exact c.marked n hs q hm
  have := extent (c.small n hs) hd hh
  rw [List.length_cons] at this
  exact this

theorem settles (xs : List Point) : ∃ T, ∀ n, T≤n → c.sel n → ∀ p ∈ xs,
    Used (snap s n) p ↔ p ∈ c.marks := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨T,ht⟩ := ih
    have he : ∃ U, ∀ n, U≤n → c.sel n → Used (snap s n) p → p ∈ c.marks := by
      by_cases hp : p ∈ c.marks
      · exact ⟨0,fun _ _ _ _ => hp⟩
      apply Classical.byContradiction
      intro hh
      apply c.full p hp
      intro U
      apply Classical.byContradiction
      intro hg
      exact hh ⟨U,fun n hn hs hu => False.elim (hg ⟨n,hn,hs,hu⟩)⟩
    obtain ⟨U,hu⟩ := he
    refine ⟨T+U,?_⟩
    intro n hn hs q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact ⟨hu n (by omega) hs,c.marked n hs _⟩
    · exact ht n (by omega) hs q hm

theorem escape (R : Nat) : ∃ T, ∀ n, T≤n → c.sel n → ∀ p, Used (snap s n) p →
    p ∉ c.marks → ¬Near (0,0) p R := by
  obtain ⟨T,ht⟩ := c.settles (Cost.square (0,0) R)
  exact ⟨T,fun n hn hs p hp he hr =>
    he ((ht n hn hs p ((square_mem _ _ _).mpr hr)).mp hp)⟩

end Patch
end LangtonsAnt.Bilateral.Active.Compact

/-!
# Prefix continuity and a finite first discrepancy

After erasing unused black sites, the current bitmap differs from
the core only by additions. Each extra site is forward-active. Thus
if there is any extra site, some first discrepancy is inevitable,
irrespective of whether the core is known to become standard.
-/
namespace LangtonsAnt.Bilateral.Active.Compact
open Trim Debit Focus Onset Onset.Cost

variable {s r : State} {p q : Point} {i j n k t m R N : Nat} {xs ys : List Point}

theorem snap_read (s : State) (n j : Nat) :
    readColor (snap s n) j=readColor s (n+j) := by
  rw [snap,north,normalize_readColor,read_after]

/-- Compare in the common north-facing frame. At t the poses still
agree, and the headings on the following step are opposite. -/
structure Break (r u : State) (t : Nat) : Prop where
  pose : ∀ j, j≤t → (run r j).pos=(run u j).pos ∧ (run r j).dir=(run u j).dir
  reads : ∀ j, j<t → readColor r j=readColor u j
  fresh : (run r t).pos ∉ visits r t
  other : (run u t).pos ∉ visits u t
  white : readColor r t=false
  black : readColor u t=true
  turn : (run u (t+1)).dir=opposite (run r (t+1)).dir

namespace Patch

variable (c : Patch s k)

noncomputable def extra (n : Nat) (p : Point) : Bool :=
  if p ∈ c.marks then false else flag (snap s n) p

theorem extra_iff (n : Nat) (p : Point) :
    c.extra n p=true ↔ Used (snap s n) p ∧ p ∉ c.marks := by
  by_cases he : p ∈ c.marks <;> simp [extra,he,flag_iff]

theorem erased (hn : c.sel n) :
    Path (snap s n) (perturb (c.extra n) c.core) := by
  apply path_iff.mpr
  refine ⟨(north_zero (run s n)).1,(north_zero (run s n)).2,?_⟩
  intro p hp
  change (snap s n).board p=(c.core.board p ^^ c.extra n p)
  by_cases he : p ∈ c.marks
  · rw [(c.marked n hn p he).2,(c.ink p).mpr he]
    simp [extra,he]
  · have hw : c.core.board p=false := by
      cases h : c.core.board p
      · rfl
      · exact False.elim (he ((c.ink p).mp h))
    rw [hw,Bool.false_xor]
    apply Bool.eq_iff_iff.mpr
    rw [c.extra_iff]
    exact ⟨fun hb => ⟨⟨hp,hb⟩,he⟩,fun hh => hh.1.2⟩

theorem touch (hn : c.sel n) (hx : ∃ p, c.extra n p=true) :
    ∃ t, FirstContact (c.extra n) c.core t := by
  rcases firstContact_or_never (c.extra n) c.core with ht|ht
  · exact ht
  obtain ⟨p,hp⟩ := hx
  obtain ⟨j,hj⟩ := ((c.extra_iff n p).mp hp).1.1
  have he := ((c.erased hn j).1.trans (perturb_avoids_forever ht j).1).symm.trans hj
  have hh := ht j
  rw [he,hp] at hh
  contradiction

theorem split_at (hn : c.sel n) (hc : FirstContact (c.extra n) c.core t) :
    Break c.core (snap s n) t := by
  have hr := c.erased hn
  have hread := firstContact_reads hc
  have hd (j : Nat) (hj : j<t) : readColor c.core j=readColor (snap s n) j :=
    ((hr.read j).trans (hread.2 j hj)).symm
  have hp := prefix_pose (s:=c.core) (r:=snap s n) (N:=t)
    (north_zero (run s n)).1.symm (north_zero (run s n)).2.symm hd
  have hf : (run c.core t).pos ∉ visits c.core t := by
    intro he
    obtain ⟨j,hj,hg⟩ := visit_iff.mp he
    have hh := hc.2 j hj
    rw [hg,hc.1] at hh
    contradiction
  have hw : readColor c.core t=false := by
    rw [readColor,unchanged hf]
    cases hb : c.core.board (run c.core t).pos
    · rfl
    · exact False.elim (((c.extra_iff n _).mp hc.1).2 ((c.ink _).mp hb))
  refine ⟨hp,hd,hf,?_,hw,?_,(hr _).2.trans (firstContact_opposite_direction hc)⟩
  · intro he
    obtain ⟨j,hj,hg⟩ := visit_iff.mp he
    exact hf (visit_iff.mpr ⟨j,hj,(hp j (by omega)).1.trans
      (hg.trans (hp t (Nat.le_refl _)).1.symm)⟩)
  · rw [hr.read,hread.1,hw] <;> rfl

theorem avoids (N : Nat) : ∃ T, ∀ n, T≤n → c.sel n →
    ∀ j, j<N → c.extra n (run c.core j).pos=false := by
  obtain ⟨T,ht⟩ := c.settles (visits c.core N)
  refine ⟨T,?_⟩
  intro n hn hs j hj
  cases he : c.extra n (run c.core j).pos
  · rfl
  · obtain ⟨ha,hb⟩ := (c.extra_iff n _).mp he
    exact False.elim (hb ((ht n hn hs _ (visit_iff.mpr ⟨j,hj,rfl⟩)).mp ha))

/-- Each requested prefix depends only on finitely many queries. -/
theorem continuity (N : Nat) : ∃ T, ∀ n, T≤n → c.sel n →
    ∀ j, j<N → readColor s (n+j)=readColor c.core j := by
  obtain ⟨T,ht⟩ := c.avoids N
  refine ⟨T,?_⟩
  intro n hn hs j hj
  rw [← snap_read,(c.erased hs).read,readColor,readColor,
    run_perturb_avoids _ _ j (fun i hi => ht n hn hs i (by omega))]
  change ((run c.core j).board (run c.core j).pos ^^ c.extra n (run c.core j).pos)=_
  rw [ht n hn hs j hj,Bool.xor_false]

theorem present (h : ¬Moves s) : ∃ T, ∀ n, T≤n → ∃ p, c.extra n p=true := by
  obtain ⟨R,hr⟩ := enclosed c.marks
  obtain ⟨T,ht⟩ := far h R
  refine ⟨T,?_⟩
  intro n hn
  obtain ⟨p,hp,he⟩ := ht n hn
  exact ⟨p,(c.extra_iff n p).mpr ⟨hp,fun hm => he (hr p hm)⟩⟩

/-- Along the *same* cofinal subsequence, the index and the distance
of the first discrepancy both tend to infinity. -/
theorem breaks (h : ¬Moves s) (N R : Nat) : ∃ T, ∀ n, T≤n → c.sel n →
    ∃ t, N≤t ∧ FirstContact (c.extra n) c.core t ∧ Break c.core (snap s n) t ∧
      ¬Near (0,0) (run c.core t).pos R := by
  obtain ⟨U,hu⟩ := c.present h
  obtain ⟨V,hv⟩ := c.avoids N
  obtain ⟨W,hw⟩ := c.escape R
  refine ⟨U+V+W,?_⟩
  intro n hn hs
  obtain ⟨t,hc⟩ := c.touch hs (hu n (by omega))
  obtain ⟨ha,hb⟩ := (c.extra_iff n _).mp hc.1
  refine ⟨t,?_,hc,c.split_at hs hc,hw n (by omega) hs _ ha hb⟩
  apply Nat.le_of_not_gt
  intro he
  have hh := hv n (by omega) hs t he
  rw [hc.1] at hh
  contradiction

end Patch
end LangtonsAnt.Bilateral.Active.Compact

/-!
# What an active floor gives, and what it does not give

A strict drop in stock places the core below the failure threshold.
This forces arbitrarily long finite standard words in the source,
each terminating in a white-to-black mismatch. It does not force
the actual source to equal the standard word from any single time.
-/
namespace LangtonsAnt.Bilateral.Active.Compact
open Trim Debit Focus Onset Onset.Cost

variable {s r : State} {p q : Point} {i j n k t m R N : Nat} {xs ys : List Point}

def Fragments (s : State) := ∀ L H : Nat,
  ∃ b d, L≤b ∧ H≤d ∧ (∀ j, j<d → readColor s (b+j)=standardColor j) ∧
    standardColor d=false ∧ readColor s (b+d)=true

namespace Patch

variable (c : Patch s k)

theorem smaller (h : ¬Moves s) (hf : Floor k) : EventuallyStandard c.core :=
  hf.below (fun p => (c.ink p).mp) (c.drop h)

theorem fragments_from {a : Nat} {v : Point} (h : ¬Moves s)
    (ha : StandardHighwayFrom c.core a v) (H : Nat) :
    ∃ T, ∀ n, T≤n → c.sel n →
      ∃ d, H≤d ∧ FirstContact (c.extra n) c.core (a+d) ∧
        (∀ j, j<d → readColor s (n+a+j)=standardColor j) ∧
          standardColor d=false ∧ readColor s (n+a+d)=true := by
  obtain ⟨T,ht⟩ := c.breaks h (a+H) 0
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨t,hh,hc,hb,_⟩ := ht n hn hs
  obtain ⟨d,rfl⟩ : ∃ d, t=a+d := ⟨t-a,by omega⟩
  refine ⟨d,by omega,hc,?_,(ha.2 d).symm.trans hb.white,?_⟩
  · intro j hj
    rw [Nat.add_assoc,← snap_read,← hb.reads _ (show a+j<a+d by omega),ha.2]
  · rw [Nat.add_assoc,← snap_read,hb.black]

theorem fragments (h : ¬Moves s) (hs : EventuallyStandard c.core) :
    Fragments s := by
  obtain ⟨a,_,_,ha⟩ := hs
  intro L H
  obtain ⟨T,ht⟩ := c.fragments_from h ha H
  obtain ⟨n,hn,hp⟩ := c.often (T+L)
  obtain ⟨d,hd,_,he,hw,hb⟩ := ht n (by omega) hp
  exact ⟨n+a,d,by omega,hd,he,hw,hb⟩

end Patch

theorem compact (h : ¬Moves s) (hm : Often (fun r => Cap r k) s) :
    ∃ c : Patch s k, c.marks.length<k ∧ FiniteSupport c.core.board ∧
      (∀ L N, ∃ n, L≤n ∧ c.sel n ∧ ∀ j, j<N → readColor s (n+j)=readColor c.core j) ∧
      (∀ N R, ∃ T, ∀ n, T≤n → c.sel n →
        ∃ t, N≤t ∧ FirstContact (c.extra n) c.core t ∧ Break c.core (snap s n) t ∧
          ¬Near (0,0) (run c.core t).pos R) := by
  obtain ⟨c⟩ := patch hm
  refine ⟨c,c.drop h,c.finite,?_,c.breaks h⟩
  intro L N
  obtain ⟨T,ht⟩ := c.continuity N
  obtain ⟨n,hn,hs⟩ := c.often (T+L)
  exact ⟨n,by omega,hs,ht n (by omega) hs⟩

theorem standard_fragments (h : ¬Moves s) (hm : Often (fun r => Cap r k) s)
    (hf : Floor k) : Fragments s := by
  obtain ⟨c⟩ := patch hm
  exact c.fragments h (c.smaller h hf)

theorem fork (h : ¬Moves s) (hm : Often (fun r => Cap r k) s) :
    Fragments s ∨ ∃ r xs, Bad r ∧ Stock r xs ∧ xs.length<k := by
  obtain ⟨c⟩ := patch hm
  by_cases he : EventuallyStandard c.core
  · exact Or.inl (c.fragments h he)
  obtain ⟨xs,hx⟩ := exists_stock c.finite
  exact Or.inr ⟨_,_,⟨c.finite,he⟩,hx,
    Nat.lt_of_le_of_lt (hx.le (fun p hp => (c.ink p).mp hp.2)) (c.drop h)⟩

theorem avoid (h : ¬Moves s) (hf : Floor k) (ha : ¬Fragments s) :
    ∃ T, ∀ n, T≤n → ¬Cap (run s n) k := by
  apply Classical.byContradiction
  intro he
  apply ha
  refine standard_fragments h ?_ hf
  intro T
  apply Classical.byContradiction
  intro hg
  exact he ⟨T,fun n hn hc => hg ⟨n,hn,hc⟩⟩

end LangtonsAnt.Bilateral.Active.Compact
