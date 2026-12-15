import LaunchMask
import OnsetCases

/-!
# What the board must contain on both sides of a first launch

Write t+1 for the first translating pose, U for the first canonical
phase, and i=t+104−U for the corresponding guide index immediately
before launch. At t the ant is at a last-visit point. Flipping its
bit and reversing its heading makes the standard word start there.
The corrected board at t is the actual board at t+1.
-/
namespace LangtonsAnt.Onset.Cost

def Near (p q : Point) (r : Nat) : Prop :=
  p.1-r ≤ q.1 ∧ q.1 ≤ p.1+r ∧ p.2-r ≤ q.2 ∧ q.2 ≤ p.2+r

instance (p q : Point) (r : Nat) : Decidable (Near p q r) := by unfold Near;infer_instance

def Within (l : List Point) (p : Point) (m r : Nat) : Prop :=
  l.length≤m ∧ ∀ q ∈ l, Near p q r

def Fits (s : State) (m r : Nat) :=
  ∃ l : List Point, Within l s.pos m r ∧ ∀ p, s.board p=true → p ∈ l

structure Isometry (f : Point → Point) : Prop where
  injects : Injects f
  near : ∀ p q r, Near (f p) (f q) r ↔ Near p q r

def chart (s : State) (U : Nat) (v p : Point) :=
  subPoint (addPoint (run s U).pos (rotatePoint (run s U).dir p)) v

variable {s : State} {U t : Nat} {v : Point}

theorem chart_iso (s : State) (U : Nat) (v : Point) :
    Isometry (chart s U v) := by
  constructor
  · intro p q h
    unfold chart at h
    generalize (run s U).dir = d at h
    cases d <;> simp only [addPoint,subPoint,rotatePoint,Prod.mk.injEq] at h <;>
      apply Prod.ext <;> omega
  · intro p q r
    unfold chart
    cases (run s U).dir <;> simp only [Near,addPoint,subPoint,rotatePoint] <;> omega

theorem fit_lower {p : Point} {m r : Nat} {l : List Point} {f : Point → Point}
    (hf : Isometry f) (hp : s.pos=f p) (hd : l.Nodup)
    (hb : ∀ q ∈ l, s.board (f q)=true) (h : Fits s m r) : Within l p m r := by
  obtain ⟨a,⟨hl,hr⟩,ha⟩ := h
  have hn : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne he => ne (hf.injects he)) hd
  have hs : l.map f ⊆ a := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact ha _ (hb q hq)
  have := hn.length_le_of_subset hs
  rw [List.length_map] at this
  rw [hp] at hr
  exact ⟨by omega,fun q hq => (hf.near p q r).mp (hr _ (ha _ (hb q hq)))⟩

theorem kink_last {r : State} (h : Last r 0) (n : Nat) :
    (run (kink r) n).pos=(run r n).pos ∧
    (0<n → readColor (kink r) n=readColor r n) := by
  cases n with
  | zero => exact ⟨rfl,by omega⟩
  | succ n =>
    have ha : AgreesExcept r.pos (run (kink r) (n+1)) (run r (n+1)) := by
      rw [show n+1=1+n by omega,run_add,run_add]
      apply (kink_step r).run
      intro j _
      change (run (run r 1) j).pos ≠ r.pos
      rw [← run_add]
      exact h _ (by omega)
    refine ⟨ha.pos,fun _ => ?_⟩
    unfold readColor
    rw [ha.pos]
    exact ha.board _ (h _ (by omega))

theorem position (hp : Physical s (t+1)) (hc : Canonical s U)
    (hs : StandardHighwayFrom s U v) (j : Nat) :
    (run s (t+j)).pos=chart s U v (run guide (t+104-U+j)).pos := by
  have a := image (canonical_here hp hs) (t+j) (by omega)
  have := gap hp hc
  rw [show t+j+104=U+(t+104-U+j) by omega,path hs] at a
  apply Prod.ext <;> simp only [chart,addPoint,subPoint,Prod.mk.injEq] at a ⊢ <;> omega

theorem recode (hp : Physical s (t+1)) (hc : Canonical s U)
    (hs : StandardHighwayFrom s U v) (k : Nat) :
    (run (kink (run s t)) k).pos =
      chart s U v (run (run guide (t+104-U)) k).pos ∧
    readColor (kink (run s t)) k=readColor (run guide (t+104-U)) k := by
  have hg := gap hp hc
  have hw := canonical_here hp hs
  have hl : Last (run s t) 0 := by
    intro j hj
    rw [← run_add,← run_add]
    exact last_actual hp hw (by decide) _ (by omega)
  obtain ⟨hx,hr⟩ := kink_last hl k
  have he : t+k+104=U+(t+104-U+k) := by omega
  constructor
  · rw [hx,← run_add,← run_add]
    exact position hp hc hs k
  · rw [read_after guide,guide_reads,← hs.2,← he]
    by_cases hk : 0<k
    · rw [hr hk,read_after,hw.reads_periodic (by omega)]
    rw [show k=0 by omega,Nat.add_zero]
    have hi : readColor s (t+104) ≠ readColor s t := by
      intro h
      have := hp.2 t 104 (by decide) v (prior_heading hw h)
      omega
    change flip (run s t).board (run s t).pos (run s t).pos=_
    rw [flip_same]
    change (!readColor s t)=_
    cases a : readColor s t <;> cases b : readColor s (t+104) <;>
      first | rfl | exact (hi (b.trans a.symm)).elim

theorem active_agreement (hp : Physical s (t+1)) (hc : Canonical s U)
    (hs : StandardHighwayFrom s U v) {p : Point} (ha : Active (t+104-U) p) :
    (run s (t+1)).board (chart s U v p)=(run guide (t+104-U)).board p := by
  obtain ⟨j,hj⟩ := ha
  rw [run_add] at hj
  change (kink (run s t)).board (chart s U v p)=_
  apply reflect_bit (chart_iso s U v).injects (fun k => (recode hp hc hs k).1) p j
  rw [← hj,← (recode hp hc hs j).1]
  exact (recode hp hc hs j).2

theorem before_agreement (hp : Physical s (t+1)) (hc : Canonical s U)
    (hs : StandardHighwayFrom s U v) {p : Point} (ha : Active (t+104-U) p) :
    (run s t).board (chart s U v p)=(kink (run guide (t+104-U))).board p := by
  have a := active_agreement hp hc hs ha
  change flip (run s t).board (run s t).pos (chart s U v p)=_ at a
  have hx : (run s t).pos=chart s U v (run guide (t+104-U)).pos := position hp hc hs 0
  rw [hx] at a
  by_cases e : p=(run guide (t+104-U)).pos
  · subst p
    rw [flip_same] at a
    simp only [kink,flip_same,← a,Bool.not_not]
  · rw [flip_other _ (fun he => e ((chart_iso s U v).injects he))] at a
    exact a.trans (flip_other _ e).symm

end LangtonsAnt.Onset.Cost
