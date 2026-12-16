import ActiveSparse

/-!
# A singleton first contact after an arbitrary highway entrance

EntryAt puts the reference state into the archived seed frame.
One extra active mark at least 18 periods later must recover unless
the contact phase is 49. The phase is counted from the *core's*
entrance time, not from the source's chosen snapshot.
-/
namespace LangtonsAnt.Bilateral.Active.Exception
open Trim Debit Focus Compact Sparse Onset Onset.Cost

variable {s r : State} {p q x : Point} {d : Direction}
  {a i j n k t m R N : Nat} {xs ys : List Point} {mask : Board}

theorem locate (ha : EntryAt r a d x) (j : Nat) :
    (run r (a+j)).pos=world d x (run highwaySeed.toState j).pos := by
  have hb : AgreesBelow 0 (normalize d x (run r a)) highwaySeed.toState := ha
  have he := highwaySeed_certificate.matches_forever hb j
  rw [run_add,← pose_normalize d x (run r a),pose_run]
  exact congrArg (world d x) he.pos

theorem fresh (ha : EntryAt r a d x) (hc : FirstContact mask r (a+n)) :
    FirstVisitAt highwaySeed.toState n := by
  intro i hi he
  have hh := hc.2 (a+i) (by omega)
  rw [locate ha i,he,← locate ha n,hc.1] at hh
  contradiction

theorem restore (ha : EntryAt r a d x) (hm : 18≤m) (hi : i<104) (he : i≠49)
    (hc : FirstContact (fun q => decide (q=p)) r (a+(104*m+i))) :
    EventuallyStandard (perturb (fun q => decide (q=p)) r) := by
  have hf := (seed_firstVisit_iff (by omega : 2≤m) hi).mp (fresh ha hc)
  have hb : AgreesBelow 0 (normalize d x (run r a)) highwaySeed.toState := ha
  have hg := fresh_phase_recovers_late hf he hm hb
  have hp : (run r (a+(104*m+i))).pos=p := of_decide_eq_true hc.1
  apply EventuallyStandard.of_run (n:=a+(104*m+i))
  rw [firstContact_state hc,← flipCell_eq_perturb,← hp,run_add,
    ← pose_normalize d x (run r a),pose_run,flipCell_pose]
  exact hg.pose _ _

theorem only_phase (ha : EntryAt r a d x) (ht : a+1872≤t)
    (hc : FirstContact (fun q => decide (q=p)) r t)
    (hn : ¬EventuallyStandard (perturb (fun q => decide (q=p)) r)) :
    ∃ m, 18≤m ∧ t=a+(104*m+49) := by
  let m := (t-a)/104
  let i := (t-a)%104
  have hm : 18≤m := by unfold m;omega
  have hi : i<104 := by unfold i;omega
  have hh : t=a+(104*m+i) := by unfold m i;omega
  have he : i=49 := by
    apply Classical.byContradiction
    intro hg
    rw [hh] at hc
    exact hn (restore ha hm hi hg hc)
  rw [he] at hh
  exact ⟨m,hm,hh⟩

theorem singleton_mask (hc : FirstContact mask r t)
    (hu : ∀ p q, mask p=true → mask q=true → p=q) :
    mask=(fun q => decide (q=(run r t).pos)) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  exact ⟨fun he => hu _ _ he hc.1,fun he => he.symm ▸ hc.1⟩

theorem unique_extra (c : Patch s k) (h : k≤c.marks.length+1)
    (hn : c.sel n) (p q : Point) (hp : c.extra n p=true) (hq : c.extra n q=true) :
    p=q := by
  obtain ⟨ap,bp⟩ := (c.extra_iff n p).mp hp
  obtain ⟨aq,bq⟩ := (c.extra_iff n q).mp hq
  apply Classical.byContradiction
  intro he
  have hd : (p::q::c.marks).Nodup :=
    List.nodup_cons.mpr ⟨by simp [he,bp],List.nodup_cons.mpr ⟨bq,c.clean⟩⟩
  have hs : ∀ x ∈ p::q::c.marks, Used (snap s n) x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hh
    · exact ap
    rcases List.mem_cons.mp hh with rfl|hm
    · exact aq
    · exact c.marked n hn x hm
  have hx := extent (c.small n hn) hd hs
  rw [List.length_cons,List.length_cons] at hx
  omega

theorem never (c : Patch s k) (h : ¬Moves s) (hn : c.sel n) :
    ¬EventuallyStandard (perturb (c.extra n) c.core) := by
  intro he
  exact h (moves_of_standard (pull (c.erased hn) he).of_run)

end LangtonsAnt.Bilateral.Active.Exception

/-!
# Geometry when only one active mark escapes
-/
namespace LangtonsAnt.Bilateral.Active.Exception
open Trim Debit Focus Compact Sparse Onset Onset.Cost

variable {s r : State} {p q x : Point} {d : Direction}
  {a i j n k t m R N : Nat} {xs ys : List Point} {mask : Board}

def point (d : Direction) (x : Point) (m : Nat) :=
  world d x ((cyclePos 49).1 - 2*(m : Int),(cyclePos 49).2 - 2*(m : Int))

theorem fixed (c : Patch s k) (ha : EntryAt c.core a d x) (hm : k≤c.marks.length+1)
    (hn : c.sel n) (ht : a+1872≤t) (hc : FirstContact (c.extra n) c.core t)
    (h : ¬Moves s) :
    ∃ m, 18≤m ∧ t=a+(104*m+49) ∧
      c.extra n=(fun p => decide (p=point d x m)) := by
  have he := singleton_mask hc (unique_extra c hm hn)
  have hb := never c h hn
  rw [he] at hc hb
  obtain ⟨m,hh,hg⟩ := only_phase ha ht hc hb
  refine ⟨m,hh,hg,?_⟩
  rw [hg,locate ha,seed_pos_decomp m 49 (by decide)] at he
  exact he

/-- The ray and the reference entrance are common to the entire
selection. Neither the delay nor the extra site's coordinates have
to be constant as n varies. -/
def Ray (c : Patch s k) (a : Nat) (d : Direction) (x : Point) :=
  EntryAt c.core a d x ∧ ∀ B R : Nat, ∃ T, ∀ n, T≤n → c.sel n →
    ∃ m, 18≤m ∧ B≤m ∧
      c.extra n=(fun p => decide (p=point d x m)) ∧
      FirstContact (c.extra n) c.core (a+(104*m+49)) ∧
      Break c.core (snap s n) (a+(104*m+49)) ∧ ¬Near (0,0) (point d x m) R

theorem ray_of_entry (c : Patch s k) (ha : EntryAt c.core a d x)
    (hm : k≤c.marks.length+1) (h : ¬Moves s) : Ray c a d x := by
  refine ⟨ha,?_⟩
  intro B R
  obtain ⟨T,ht⟩ := c.breaks h (a+1872+104*B) R
  refine ⟨T,?_⟩
  intro n hn hs
  obtain ⟨t,hb,hc,hg,hf⟩ := ht n hn hs
  obtain ⟨m,hx,rfl,he⟩ := fixed c ha hm hs (by omega : a+1872≤t) hc h
  rw [locate ha,seed_pos_decomp m 49 (by decide)] at hf
  exact ⟨m,hx,by omega,he,hc,hg,hf⟩

theorem dichotomy (c : Patch s k) (h : ¬Moves s) (hf : Floor k) :
    c.marks.length+2≤k ∨
      (c.marks.length+1=k ∧ ∃ a d x, Ray c a d x) := by
  by_cases he : c.marks.length+2≤k
  · exact Or.inl he
  have hh := c.drop h
  obtain ⟨a,d,x,ha⟩ := EventuallyStandard.enters c.finite (c.smaller h hf)
  exact Or.inr ⟨by omega,a,d,x,ray_of_entry c ha (by omega) h⟩

theorem cofinal (h : ¬Moves s) (hm : Often (fun r => Cap r k) s) (hf : Floor k) :
    ∃ c : Patch s k, EventuallyStandard c.core ∧
    (c.marks.length+2≤k ∨
      (c.marks.length+1=k ∧ ∃ a d x, Ray c a d x)) := by
  obtain ⟨c⟩ := patch hm
  exact ⟨c,c.smaller h hf,dichotomy c h hf⟩

end LangtonsAnt.Bilateral.Active.Exception
