import ActiveSweep
import ActiveAlign

/-!
# Alignment on the actual, nontranslating source

At each selected snapshot the pose is normalized separately. Within
that moving system the protected entry, the return template, and the
limiting comparison are the same.
-/
namespace LangtonsAnt.Bilateral.Active.Descent
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Align

variable {s r u : State} {p q x v : Point} {d f : Direction}
  {a b i j k l m n t K P : Nat} {c : Patch s k}

def restart (n a b : Nat) := n+(a+phase49Time b+epoch b)

structure Selected (c : Patch s k) (a : Nat) (d : Direction) (x : Point)
    (n b : Nat) : Prop where
  launch : Launch c a d x n b
  large : 26≤b
  protectedEntry : AgreesBelow 0 (history c.core a d x) highwaySeed.toState
  clear : ∀ j, j<epoch b →
    Mirror.old (history c.core a d x) (run (Mirror.ref b) j).pos=false

theorem select (hr : Ray c a d x) (B : Nat) : ∃ T, ∀ n, T≤n → c.sel n →
    ∃ b, B≤b ∧ Selected c a d x n b := by
  obtain ⟨T,ht⟩ := many hr (B+26) 0
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨b,hb,hg,_⟩ := ht n hn hs
  exact ⟨b,by omega,hg,by omega,hr.1,
    fun j hj => Mirror.cold _ (Corridor.safe (by omega : 26≤b) hj)⟩

theorem frame (s : State) (n j : Nat) :
    (run s (n+j)).pos=absolute (run s n) (run (snap s n) j).pos ∧
    (run s (n+j)).dir=rotateDir (run s n).dir (run (snap s n) j).dir := by
  have he := pose_run (run s n).dir (run s n).pos (snap s n) j
  rw [snap,placed] at he
  rw [run_add s n]
  exact ⟨at_step _ _,congrArg State.dir he⟩

theorem Selected.placed (h : Selected c a d x n b) (j : Nat) :
    (run s (restart n a b+j)).pos=absolute (run s n)
      (world d x (run (sample (history c.core a d x) b) j).pos) ∧
    (run s (restart n a b+j)).dir=rotateDir (run s n).dir
      (rotateDir d (run (sample (history c.core a d x) b) j).dir) := by
  have he : restart n a b+j=n+(a+phase49Time b+(epoch b+j)) := by unfold restart;omega
  have hf := frame s n (a+phase49Time b+(epoch b+j))
  rw [(h.launch.pose _).1,(h.launch.pose _).2] at hf
  rw [he,sample,← run_add]
  exact hf

theorem Selected.initial (h : Selected c a d x n b) :
    (run s (restart n a b)).pos=absolute (run s n) (world d x (35,-41)) ∧
    (run s (restart n a b)).dir=rotateDir (run s n).dir (rotateDir d .south) := by
  have hf := h.placed 0
  have he := Align.pose h.protectedEntry h.large
  simpa only [Nat.add_zero,run_zero,he.1,he.2] using hf

theorem Selected.word (h : Selected c a d x n b) (j : Nat) :
    readColor s (restart n a b+j)=readColor (sample (history c.core a d x) b) j := by
  have he : restart n a b+j=n+(a+phase49Time b+(epoch b+j)) := by unfold restart;omega
  rw [he,← snap_read s n,h.launch.read,sample,read_after]

theorem repeated (hi : i<j)
    (h : ∀ n, readColor s (i+n)=readColor s (j+n)) : Moves s := by
  have hh : Oblique.Clock.Reads s i (j-i) := by
    intro m hm
    have he := (h (m-i)).symm
    rwa [show i+(m-i)=m by omega,show j+(m-i)=m+(j-i) by omega] at he
  obtain ⟨v,hv⟩ := hh.highway
  exact ⟨i,j-i,v,by omega,hv.drift_ne_zero (by omega),hv⟩

theorem cutoff (h : ¬Moves s) (c : Patch s k) (a : Nat) (d : Direction) (x : Point) :
    ∃ T, ∀ n b, T≤n → Selected c a d x n b →
      ¬Path (sample (history c.core a d x) b) (limit (history c.core a d x)) := by
  let F := fun b => Path (sample (history c.core a d x) b) (limit (history c.core a d x))
  by_cases he : ∃ n b, Selected c a d x n b ∧ F b
  · obtain ⟨i,j,hi,hj⟩ := he
    refine ⟨restart i a j+1,?_⟩
    intro n b hn hs hb
    have hl : restart i a j<restart n a b := by unfold restart at hn ⊢;omega
    apply h
    apply repeated hl
    intro m
    rw [hi.word,hs.word]
    exact (Trim.Path.read hj m).trans (hb.read m).symm
  · exact ⟨0,fun _ _ _ hs hb => he ⟨_,_,hs,hb⟩⟩

end LangtonsAnt.Bilateral.Active.Descent

/-!
# A first discrepancy below the moving weight threshold

The two colors here are unequal. Unlike the two old-side interceptions,
the order of the two colors is not prescribed.
-/
namespace LangtonsAnt.Bilateral.Active.Descent
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Align

variable {s r u : State} {p q x v : Point} {d f : Direction}
  {a b i j k l m n t K P : Nat} {c : Patch s k}

def delta (r s : State) (p : Point) := r.board p ^^ s.board p

theorem masked (hp : s.pos=r.pos) (hd : s.dir=r.dir) :
    s=perturb (delta r s) r := by
  have hb : s.board=(perturb (delta r s) r).board := by
    funext p
    change s.board p=(r.board p ^^ (r.board p ^^ s.board p))
    cases r.board p <;> cases s.board p <;> rfl
  have ext (a b : State) (he : a.board=b.board) (hf : a.pos=b.pos) (hg : a.dir=b.dir) :
      a=b := by
    cases a
    cases b
    simp only at he hf hg
    subst he;subst hf;subst hg
    rfl
  exact ext _ _ hb hp hd

structure Fault (u : State) (b j : Nat) : Prop where
  first : FirstContact (delta (limit u) (sample u b)) (limit u) j
  poses : ∀ i, i≤j → (run (sample u b) i).pos=(run (limit u) i).pos ∧
    (run (sample u b) i).dir=(run (limit u) i).dir
  reads : ∀ i, i<j → readColor (sample u b) i=readColor (limit u) i
  flip : readColor (sample u b) j = !(readColor (limit u) j)
  turn : (run (sample u b) (j+1)).dir=opposite (run (limit u) (j+1)).dir
  low : weight (run (limit u) j).pos < z b
  late : 4*b<j+8

theorem fault (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤b)
    (h : ¬Path (sample u b) (limit u)) : ∃ j, Fault u b j := by
  have hs := agrees ha hk
  have he := masked hs.pos hs.dir
  rcases firstContact_or_never (delta (limit u) (sample u b)) (limit u) with hit|miss
  · obtain ⟨j,hc⟩ := hit
    have hh := firstContact_reads hc
    have hr : ∀ i, i<j → readColor (sample u b) i=readColor (limit u) i := by
      intro i hi
      rw [he]
      exact hh.2 i hi
    have hn : ¬Above b (run (limit u) j).pos := by
      intro hx
      have hb := hc.1
      unfold delta at hb
      rw [hs.board _ hx] at hb
      cases hh' : (limit u).board (run (limit u) j).pos <;> rw [hh'] at hb <;> contradiction
    refine ⟨j,hc,prefix_pose hs.pos hs.dir hr,hr,?_,?_,Int.lt_of_not_ge hn,
      Nat.lt_of_not_ge (fun hl => hn (within _ hl))⟩
    · rw [he]
      exact hh.1
    · rw [he]
      exact firstContact_opposite_direction hc
  · apply False.elim
    apply h
    intro i
    rw [he]
    have hh := perturb_avoids_forever miss i
    exact ⟨hh.1,hh.2.1⟩

theorem Fault.fresh (h : Fault u b j) :
    FirstVisitAt (sample u b) j ∧ FirstVisitAt (limit u) j := by
  have hh : FirstVisitAt (limit u) j := by
    intro i hi he
    have hg := h.first.2 i hi
    rw [he,h.first.1] at hg
    contradiction
  refine ⟨?_,hh⟩
  intro i hi he
  rw [(h.poses i (by omega)).1,(h.poses j (by omega)).1] at he
  exact hh i hi he

theorem observed (h : Selected c a d x n b) (g : Fault (history c.core a d x) b j) :
    (∀ i, i<j → readColor s (restart n a b+i)=readColor (limit (history c.core a d x)) i) ∧
    readColor s (restart n a b+j) = !(readColor (limit (history c.core a d x)) j) ∧
    (run s (restart n a b+j)).pos=absolute (run s n)
      (world d x (run (limit (history c.core a d x)) j).pos) := by
  refine ⟨fun i hi => (h.word i).trans (g.reads i hi),(h.word j).trans g.flip,?_⟩
  rw [(h.placed j).1,(g.poses j (Nat.le_refl _)).1]

end LangtonsAnt.Bilateral.Active.Descent

/-!
# The one-escape branch forces descent arbitrarily late

Nonnegative-weight translating tails are impossible even if they are
not the 104-step standard. Nothing here asserts that the limiting orbit
is translating.
-/
namespace LangtonsAnt.Bilateral.Active.Descent
open Trim Debit Focus Compact Exception Sweep Onset Onset.Cost
open Align

variable {s r u : State} {p q x v : Point} {d f : Direction}
  {a b i j k l m n t K P : Nat} {c : Patch s k}

def Falls (c : Patch s k) (a : Nat) (d : Direction) (x : Point) :=
  Ray c a d x ∧ ∀ B : Nat, ∃ T, ∀ n, T≤n → c.sel n →
    ∃ b j, B≤b ∧ Selected c a d x n b ∧ Fault (history c.core a d x) b j

theorem forced (h : ¬Moves s) (hr : Ray c a d x) : Falls c a d x := by
  obtain ⟨T,ht⟩ := cutoff h c a d x
  refine ⟨hr,?_⟩
  intro B
  obtain ⟨M,hm⟩ := select hr B
  refine ⟨T+M,?_⟩
  intro n hn hs
  obtain ⟨b,hb,hg⟩ := hm n (by omega) hs
  obtain ⟨j,hj⟩ := fault hg.protectedEntry hg.large (ht n b (by omega) hg)
  exact ⟨b,j,hb,hg,hj⟩

theorem Falls.below (h : Falls c a d x) (Z : Int) (M : Nat) :
    ∃ j, M≤j ∧ weight (run (limit (history c.core a d x)) j).pos<Z := by
  obtain ⟨T,ht⟩ := h.2 (M+26+(-Z).toNat)
  obtain ⟨n,hn,hs⟩ := c.often T
  obtain ⟨b,j,hb,_,hf⟩ := ht n hn hs
  have hl := hf.late
  have hw := hf.low
  unfold z at hw
  exact ⟨j,by omega,by omega⟩

theorem Falls.unbounded (h : Falls c a d x) :
    ¬Held (limit (history c.core a d x)) := by
  rintro ⟨Z,hz⟩
  obtain ⟨j,_,hj⟩ := h.below Z 0
  exact (Int.not_lt.mpr (hz j)) hj

theorem Falls.negative (h : Falls c a d x) (hp : 0<P)
    (hh : HighwayFrom (limit (history c.core a d x)) t P v) : weight v<0 :=
  Int.lt_of_not_ge (fun hv => h.unbounded (confined hh hp hv))

theorem alternative (h : ¬Moves s) (hm : Often (fun r => Cap r k) s) (hf : Floor k) :
    ∃ c : Patch s k, EventuallyStandard c.core ∧
      (c.marks.length+2≤k ∨
        (c.marks.length+1=k ∧ ∃ a d x, Deep c a d x ∧ Falls c a d x)) := by
  obtain ⟨c,hs,hg⟩ := Exception.cofinal h hm hf
  refine ⟨c,hs,?_⟩
  rcases hg with hl|⟨hl,a,d,x,hr⟩
  · exact Or.inl hl
  · exact Or.inr ⟨hl,a,d,x,deep hr h,forced h hr⟩

end LangtonsAnt.Bilateral.Active.Descent
