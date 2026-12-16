import ActiveMirror
import FuseExtremal

/-!
# What a standard immediate translator would have to spend

"Active" means black at the initial time and scanned at least once,
including a possible initial read at the head. Fuse prices the full
list of black sites; deleting every unused black site first lets us
apply that theorem to the active list itself.
-/
namespace LangtonsAnt.Bilateral.Active.Singleton
open Trim Debit Focus Compact Sparse Onset Onset.Cost

variable {s r : State} {p q v : Point} {xs : List Point}
  {i j k n l m t P : Nat}

theorem standard_floor (ht : Translates s 0) (he : EventuallyStandard s)
    (hc : Cap s m) : 11≤m := by
  obtain ⟨P,v,hP,_,hh⟩ := ht
  obtain ⟨xs,hx⟩ := hc.supply
  have hl := extent hc hx.clean (fun p => (hx.mem p).mp)
  let f : FiniteState := ⟨xs,s.pos,s.dir⟩
  have hy : Path s f.toState := hx.path
  have hs := hy.eventual.mp he
  obtain ⟨T,w,_,hw⟩ := he
  have ht' := (hy.law 0 104 w).mp (cancel_tail hP hh hw.1)
  have hr : Pigment.Fuse.Periodic f.toState := fun j => ht'.reads_periodic (Nat.zero_le j)
  obtain ⟨i,hi⟩ := Pigment.Fuse.immediate hr hs
  exact Nat.le_trans (Pigment.Fuse.Signal.eleven (f:=f) hi) hl

theorem stock_world (h : Stock (north s) xs) :
    Stock s (xs.map (absolute s)) ∧ (xs.map (absolute s)).length=xs.length := by
  refine ⟨⟨?_,?_⟩,List.length_map _⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.clean
    intro p q hne he
    exact hne ((world_iso s.dir s.pos).injects he)
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (active s q).mp ((h.mem q).mp hq)
  · intro hp
    obtain ⟨q,hq⟩ := world_full s.dir s.pos p
    have he : absolute s q=p := hq
    rw [← he] at hp
    exact List.mem_map.mpr ⟨q,(h.mem q).mpr ((active s q).mpr hp),he⟩

def vector (s : State) (v : Point) := rotatePoint (inverseRotation s.dir) v

theorem normalized (hh : HighwayFrom s 0 P v) :
    HighwayFrom (north s) 0 P (vector s v) := by
  intro i hi
  obtain ⟨hp,hd⟩ := hh i hi
  change (run s (i+P)).pos=addPoint (run s i).pos v at hp
  rw [north,normalize_run,normalize_run]
  refine ⟨?_,?_⟩
  · change rotatePoint (inverseRotation s.dir)
      (addPoint (negPoint s.pos) (run s (i+P)).pos) =
        addPoint (rotatePoint (inverseRotation s.dir)
          (addPoint (negPoint s.pos) (run s i).pos)) (vector s v)
    rw [hp,← addPoint_assoc,rotatePoint_add] <;> rfl
  · exact congrArg (rotateDir (inverseRotation s.dir)) hd

theorem needed (ht : Translates s 0) : ¬Cap s 0 := by
  intro hc
  have hu : Cap s 1 := by
    obtain ⟨xs,hx,hb⟩ := hc
    exact ⟨xs,by omega,hb⟩
  have he : ¬EventuallyStandard s := fun h => by have := standard_floor ht h hc;omega
  obtain ⟨p,hp,_⟩ := Sparse.model he hu
  have hl := extent hc.rotate hp.clean (fun q => (hp.mem q).mp)
  simp at hl

theorem pale (ht : Translates s 0) (hc : Cap s 1) : s.board s.pos=false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨xs,hx⟩ := hc.supply
  have hl := extent hc hx.clean (fun p => (hx.mem p).mp)
  have hm := hx.head.mpr hb
  obtain ⟨P,v,hP,hv,hh⟩ := ht
  have ha : Translates (step s) 0 := ⟨P,v,hP,hv,suffix hh (Nat.zero_le 1)⟩
  apply needed ha
  apply capped
  refine ⟨_,hx.outflow hb,?_⟩
  rw [List.length_erase_of_mem hm]
  omega

end LangtonsAnt.Bilateral.Active.Singleton

/-!
# A singleton carried across one translating period

Both endpoint marks must actually be queried in the first block,
even without erasing any unused ink. Among the last departures in
that block from sites needed again, exactly one reads white.
-/
namespace LangtonsAnt.Bilateral.Active.Singleton
open Trim Debit Focus Compact Sparse Onset Onset.Cost

variable {s r : State} {p q v : Point} {xs : List Point}
  {i j k n l m t P : Nat}

def LastIn (s : State) (P j : Nat) :=
  j<P ∧ ∀ i, j<i → i<P → (run s i).pos≠(run s j).pos

def Carries (s : State) (P j : Nat) :=
  LastIn s P j ∧ readColor s j=false ∧ Scanned (run s P) (run s j).pos

theorem advance (h : HighwayFrom s 0 P v) (hp : Stock s [p]) :
    Stock (run s P) [addPoint p v] := by
  refine ⟨by simp,?_⟩
  intro q
  let r := subPoint q v
  have he : addPoint r v=q := by apply Prod.ext <;> simp [addPoint,r,subPoint]
  rw [← he,moves h,← hp.mem,List.mem_singleton,List.mem_singleton]
  constructor
  · intro hh
    apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at hh ⊢ <;> omega
  · intro hh
    rw [hh]

theorem both (hP : 0<P) (h : HighwayFrom s 0 P v) (hp : Stock s [p]) :
    p ∈ visits s P ∧ addPoint p v ∈ visits s P := by
  have hq := advance h hp
  have ha := (hp.mem p).mp (List.mem_singleton.mpr rfl)
  have hb := (hq.mem _).mp (List.mem_singleton.mpr rfl)
  have hn : addPoint p v≠p := by
    intro he
    apply h.drift_ne_zero hP
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    apply Prod.ext <;> simp only [addPoint] at hx hy ⊢ <;> omega
  constructor
  · apply Classical.byContradiction
    intro he
    obtain ⟨j,hj⟩ := ha.1
    have hg : P≤j := Nat.le_of_not_gt (fun hl => he (visit_iff.mpr ⟨j,hl,hj⟩))
    have hs : Scanned (run s P) p := ⟨j-P,by rwa [← run_add,Nat.add_sub_of_le hg]⟩
    exact hn (List.mem_singleton.mp
      ((hq.mem _).mpr ⟨hs,(unchanged he).trans ha.2⟩)).symm
  · apply Classical.byContradiction
    intro he
    obtain ⟨j,hj⟩ := hb.1
    have hs : Scanned s (addPoint p v) := ⟨P+j,by rwa [run_add]⟩
    exact hn (List.mem_singleton.mp
      ((hp.mem _).mpr ⟨hs,(unchanged he).symm.trans hb.2⟩))

theorem lastIn (hp : p ∈ visits s P) :
    ∃ j, LastIn s P j ∧ (run s j).pos=p := by
  obtain ⟨i,hi,he⟩ := visit_iff.mp hp
  let F := fun n => ∃ j, j<P ∧ (run s j).pos=p ∧ P-j=n
  obtain ⟨n,⟨j,hj,hq,hx⟩,hm⟩ := exists_first_nat F ⟨P-i,i,hi,he,rfl⟩
  refine ⟨j,⟨hj,?_⟩,hq⟩
  intro k hk hl hh
  exact hm (P-k) (by omega) ⟨k,hl,hh.trans hq,rfl⟩

theorem LastIn.ink (h : LastIn s P j) :
    (run s P).board (run s j).pos= !(readColor s j) := by
  have he := h.1
  have hh : (run s (j+1)).board (run s j).pos= !(readColor s j) :=
    flip_same _ _
  rw [show P=j+1+(P-(j+1)) by omega,run_add s (j+1)]
  refine (board_unchanged_of_avoids _ _ _ ?_).trans hh
  intro k hk
  rw [← run_add]
  exact h.2 _ (by omega) (by omega)

theorem carries_iff (h : HighwayFrom s 0 P v) (hp : Stock s [p]) (j : Nat) :
    Carries s P j ↔ LastIn s P j ∧ (run s j).pos=addPoint p v := by
  have hu := (advance h hp).mem (run s j).pos
  rw [List.mem_singleton,Used] at hu
  constructor
  · rintro ⟨hj,hw,hs⟩
    exact ⟨hj,hu.mpr ⟨hs,by rw [hj.ink,hw] <;> rfl⟩⟩
  · rintro ⟨hj,hq⟩
    obtain ⟨hs,hb⟩ := hu.mp hq
    rw [hj.ink] at hb
    exact ⟨hj,by simpa using hb,hs⟩

theorem unique (hP : 0<P) (h : HighwayFrom s 0 P v) (hp : Stock s [p]) :
    ∃ j, Carries s P j ∧ (run s j).pos=addPoint p v ∧ ∀ l, Carries s P l → l=j := by
  obtain ⟨j,hj,he⟩ := lastIn (both hP h hp).2
  refine ⟨j,(carries_iff h hp _).mpr ⟨hj,he⟩,he,?_⟩
  intro l hl
  obtain ⟨hh,hq⟩ := (carries_iff h hp _).mp hl
  have h₀ : ¬j<l := fun hlt => hj.2 _ hlt hh.1 (hq.trans he.symm)
  have h₁ : ¬l<j := fun hlt => hh.2 _ hlt hj.1 (he.trans hq.symm)
  omega

end LangtonsAnt.Bilateral.Active.Singleton

/-!
# Reusable early conditions for a literal singleton translator

No early singleton table is being asserted here. The only singleton
capture theorem used is the verified late result behind Sparse.early.
-/
namespace LangtonsAnt.Bilateral.Active.Singleton
open Trim Debit Focus Compact Sparse Onset Onset.Cost

variable {s r : State} {p q v : Point} {xs : List Point}
  {i j k n l m t P : Nat}

structure Screen (p : Point) (P : Nat) (v : Point) (t : Nat) : Prop where
  positive : 0<P
  drift : v≠(0,0)
  nonstandard : ¬EventuallyStandard (singleBlack p)
  stock : Stock (singleBlack p) [p]
  off : p≠(0,0)
  late : 0<t
  inside : t<P
  early : t<13952
  blank : FirstContact (fun q => decide (q=p)) LangtonsAnt.blank t
  cut : Break LangtonsAnt.blank (singleBlack p) t
  site : (run (singleBlack p) t).pos=p
  next : (run (singleBlack p) (t+P)).pos=addPoint p v
  window : p ∈ visits (singleBlack p) P ∧ addPoint p v ∈ visits (singleBlack p) P
  carry : ∃ j, Carries (singleBlack p) P j ∧ (run (singleBlack p) j).pos=addPoint p v ∧
    ∀ l, Carries (singleBlack p) P l → l=j

theorem literal_cap (p : Point) : Cap (singleBlack p) 1 :=
  ⟨[p],Nat.le_refl _,fun _ h => List.mem_singleton.mpr (of_decide_eq_true h.2)⟩

theorem screen (hp : 0<P) (h : HighwayFrom (singleBlack p) 0 P v)
    (hx : Stock (singleBlack p) [p]) (he : t<13952)
    (ht : FirstContact (fun q => decide (q=p)) blank t) : Screen p P v t := by
  have hg : Translates (singleBlack p) 0 := ⟨P,v,hp,h.drift_ne_zero hp,h⟩
  have hc : Break blank (singleBlack p) t := by
    rw [singleBlack_eq_perturb]
    exact Mirror.cross ht rfl
  have hs : (run (singleBlack p) t).pos=p :=
    (hc.pose _ (Nat.le_refl _)).1.symm.trans (of_decide_eq_true ht.1)
  have hw := both hp h hx
  have ha := pale hg (literal_cap p)
  refine ⟨hp,h.drift_ne_zero hp,?_,hx,?_,?_,?_,he,ht,hc,hs,?_,hw,unique hp h hx⟩
  · intro hh
    have := standard_floor hg hh (literal_cap p)
    omega
  · intro ho
    subst p
    simp [singleBlack] at ha
  · apply Nat.pos_of_ne_zero
    intro hz
    subst t
    exact Bool.noConfusion (hc.black.symm.trans ha)
  · obtain ⟨j,hj,hq⟩ := visit_iff.mp hw.1
    exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt (fun hl =>
      hc.other (visit_iff.mpr ⟨j,hl,hq.trans hs.symm⟩))) hj
  · rw [(h t (Nat.zero_le _)).1,hs] <;> rfl

theorem required (hp : 0<P) (h : HighwayFrom s 0 P v) (hc : Cap s 1) :
    ¬EventuallyStandard s ∧ s.board s.pos=false ∧
    ∃ p t, Stock s [absolute s p] ∧ Path (north s) (singleBlack p) ∧
      HighwayFrom (singleBlack p) 0 P (vector s v) ∧ Screen p P (vector s v) t := by
  have hg : Translates s 0 := ⟨P,v,hp,h.drift_ne_zero hp,h⟩
  have hn : ¬EventuallyStandard s := fun he => by have := standard_floor hg he hc;omega
  obtain ⟨p,hx,hy,t,he,ht⟩ := early hn hc
  have hh := (hy.law _ _ _).mp (normalized h)
  have hz : Stock (singleBlack p) [p] :=
    ⟨hx.clean,fun q => (hx.mem q).trans (used_path hy q)⟩
  exact ⟨hn,pale hg hc,p,t,(stock_world hx).1,hy,hh,screen hp hh hz he ht⟩

theorem literal (hp : 0<P) (h : HighwayFrom (singleBlack p) 0 P v) :
    ∃ t, Screen p P v t ∧ ∀ j, Screen p P v j → j=t := by
  obtain ⟨_,_,q,t,hq,_,_,hg⟩ := required hp h (literal_cap p)
  have he : absolute (singleBlack p) q=p :=
    of_decide_eq_true ((hq.mem _).mp (List.mem_singleton.mpr rfl)).2
  simp only [absolute,world,singleBlack,rotatePoint,zero_addPoint] at he
  subst q
  exact ⟨t,hg,fun _ hx => hx.blank.unique hg.blank⟩

end LangtonsAnt.Bilateral.Active.Singleton
