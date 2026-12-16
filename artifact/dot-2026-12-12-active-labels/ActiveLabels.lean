import ActiveCadence

/-!
# Counting finite exceptional labels before immediate translation

Labels are entire infinite tapes, not finite-prefix equivalence
classes. A repetition forces translation from the earlier timestamp.
-/
namespace LangtonsAnt.Bilateral.Active.Labels
open Trim Debit Focus Compact Onset Onset.Cost
open Cadence Roster Surplus

variable {s r : State} {p q v : Point} {xs : List Point} {rs : List State}
  {b d i j l n t k T H P : Nat} {E : Nat → Prop} {es : List Nat}

def Before (s : State) (i : Nat) := ¬Translates (run s i) 0

def Named (s : State) (rs : List State) (i : Nat) :=
  Before s i ∧ readColor (run s i) ∈ rs.map readColor

theorem repeated (h : i<j) (he : readColor (run s i)=readColor (run s j)) :
    Translates (run s i) 0 := by
  have hr : Oblique.Clock.Reads (run s i) 0 (j-i) := by
    intro l _
    have hh := congrFun he l
    rw [read_after,read_after] at hh
    rw [read_after,read_after,show i+(l+(j-i))=j+l by omega,hh]
  obtain ⟨v,hv⟩ := hr.highway
  exact ⟨j-i,v,by omega,hv.drift_ne_zero (by omega),hv⟩

theorem distinct (hd : es.Nodup) (hb : ∀ i ∈ es, Before s i) :
    (es.map (fun i => readColor (run s i))).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hd
  intro i j hi hj hne he
  by_cases h : i<j
  · exact hb _ hi (repeated h he)
  · exact hb _ hj (repeated (by omega) he.symm)

theorem named (hd : es.Nodup) (hb : ∀ i ∈ es, Named s rs i) :
    es.length≤rs.length := by
  have hs : (es.map (fun i => readColor (run s i))) ⊆ rs.map readColor := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (hb i hi).2
  have hh := distinct hd (s:=s) (fun i hi => (hb i hi).1)
  simpa only [List.length_map] using hh.length_le_of_subset hs

theorem split_labels (h : Sampled E b n es) {F : Nat → Prop}
    (hc : ∀ i, E i → Named s rs i ∨ F i) :
    ∃ ys, Sampled F b n ys ∧ es.length≤rs.length+ys.length := by
  classical
  let f := fun i => decide (Named s rs i)
  have he : (es.filter f).length≤rs.length := by
    apply named (s:=s) (es:=es.filter f) (h.1.filter _)
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  refine ⟨es.filter (fun i => ¬ f i),⟨h.1.filter _,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    obtain ⟨hb,hn,hg⟩ := h.2 i hm
    have hh : ¬Named s rs i := by simpa [f] using hf
    exact ⟨hb,hn,(hc i hg).resolve_left hh⟩
  · have hl := List.length_eq_countP_add_countP f (l:=es)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at hl
    omega

end LangtonsAnt.Bilateral.Active.Labels

/-!
# A physical countdown, without any translational hypothesis

Long low times have one active site, first queried at t≥T.
If another such time occurs before t, the *same* site still
counts. A gap exactly t would give a black current head.
-/
namespace LangtonsAnt.Bilateral.Active.Labels
open Trim Debit Focus Compact Onset Onset.Cost
open Cadence Roster Surplus

variable {s r : State} {p q v : Point} {xs : List Point} {rs : List State}
  {b d i j l n t k T H P : Nat} {E : Nat → Prop} {es : List Nat}

def Long (T : Nat) (s : State) := ∃ p t, T≤t ∧ Countdown s p t

theorem Long.white (h : Long T s) (ht : 0<T) : s.board s.pos=false := by
  obtain ⟨p,t,hg,hp⟩ := h
  apply Bool.eq_false_iff.mpr
  intro hb
  have he := List.mem_singleton.mp (hp.one.head.mpr hb)
  exact hp.touch.2 0 (by omega) he

theorem Long.gap (hh : Test T) (h : Long T s) (hd : 0<d) (h' : Long T (run s d)) :
    T+1≤d := by
  apply Nat.le_of_not_gt
  intro hn
  have hl : d≤T := by omega
  obtain ⟨p,t,ht,hp⟩ := h
  have hw := h'.white hh.positive
  obtain ⟨q,j,hj,hq⟩ := h'
  have hn' : d≠t := by
    intro he
    subst d
    have hb := (hp.one.mem p).mp (List.mem_singleton.mpr rfl)
    have hf := board_unchanged_of_avoids s p t hp.touch.2
    rw [hp.touch.1,hf,hb.2] at hw
    contradiction
  obtain ⟨_,he⟩ := same_site hp (by omega : d<t) hq
  obtain ⟨i,hi,hm⟩ := hh.marker d hd hl
  apply hm
  exact (hq.blank i (by omega)).symm.trans
    ((read_after s d i).trans (hp.blank _ (by omega)))

theorem Long.spacing (hh : Test T) (h : Long T (run s i)) (hi : i<j)
    (h' : Long T (run s j)) : i+(T+1)≤j := by
  have he : Long T (run (run s i) (j-i)) := by
    rwa [← run_add,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have := Long.gap hh h (by omega : 0<j-i) he
  omega

theorem tape (h : Path (north s) r) : readColor s=readColor r := by
  funext j
  have hh : readColor (north s) j=readColor s j := normalize_readColor _ _ _ _
  exact hh.symm.trans (h.read j)

theorem count (hx : Stock (north s) [p]) (hy : Path (north s) (singleBlack p)) :
    ∃ t, FirstContact (fun q => decide (q=p)) blank t ∧ Countdown s (absolute s p) t := by
  rcases firstContact_or_never (fun q => decide (q=p)) blank with ht | ht
  · obtain ⟨t,hh⟩ := ht
    have hc : Break blank (singleBlack p) t := by
      rw [singleBlack_eq_perturb]
      exact Mirror.cross hh rfl
    have hs : (run (singleBlack p) t).pos=p :=
      (hc.pose _ (Nat.le_refl _)).1.symm.trans (of_decide_eq_true hh.1)
    refine ⟨t,hh,⟨(Singleton.stock_world hx).1,⟨?_,?_⟩,?_⟩⟩
    · rw [at_step s t,(hy t).1,hs]
    · intro i hi he
      rw [at_step s i,(hy i).1] at he
      have he' := (world_iso s.dir s.pos).injects he
      exact hc.other (visit_iff.mpr ⟨i,hi,he'.trans hs.symm⟩)
    · intro i hi
      exact (congrFun (tape hy) i).trans (hc.reads i hi).symm
  · have hp := ((hx.mem p).mp (List.mem_singleton.mpr rfl)).1
    obtain ⟨j,hj⟩ := (scans hy p).mp hp
    rw [singleBlack_eq_perturb,(perturb_avoids_forever ht j).1] at hj
    have hn : (run blank j).pos≠p := of_decide_eq_false (ht j)
    exact False.elim (hn hj)

end LangtonsAnt.Bilateral.Active.Labels

/-!
# Explicit exceptional roster

Label zero is the entirely blank tape. The next T labels correspond
to the coordinates at blank indices 0,...,T−1. Repetitions in the
roster are harmless; if needed one can remove them.
-/
namespace LangtonsAnt.Bilateral.Active.Labels
open Trim Debit Focus Compact Onset Onset.Cost
open Cadence Roster Surplus

variable {s r : State} {p q v : Point} {xs : List Point} {rs : List State}
  {b d i j l n t k T H P : Nat} {E : Nat → Prop} {es : List Nat}

def book (T : Nat) : List State :=
  blank::(List.range T).map (fun j => singleBlack (run blank j).pos)

theorem length (T : Nat) : (book T).length=T+1 := by
  simp [book]

theorem singleton (h : Stock (north s) [p]) :
    Path (north s) (singleBlack p) := by
  have he : replace (north s) [p]=singleBlack p := by
    simp [replace,FiniteState.toState,singleBlack,(north_zero s).1,(north_zero s).2]
  rw [← he]
  exact h.path

def Pending (T : Nat) (s : State) :=
  ∃ p t, T≤t ∧ FirstContact (fun q => decide (q=p)) blank t ∧
    Path (north s) (singleBlack p) ∧ Countdown s (absolute s p) t

theorem Pending.long (h : Pending T s) : Long T s := by
  obtain ⟨p,t,hg,_,_,hp⟩ := h
  exact ⟨_,t,hg,hp⟩

theorem timed (T : Nat) (ht : Before s i) (hc : low s 1 i) :
    Named s (book T) i ∨ Pending T (run s i) := by
  obtain ⟨xs,hx⟩ := (Cap.rotate hc).supply
  have hl := extent (Cap.rotate hc) hx.clean (fun p => (hx.mem p).mp)
  cases xs with
  | nil =>
    have he : replace (north (run s i)) []=blank := by
      simp [replace,FiniteState.toState,blank,(north_zero _).1,(north_zero _).2]
    have hp := hx.path
    rw [he] at hp
    exact Or.inl ⟨ht,List.mem_map.mpr ⟨blank,List.mem_cons_self,(tape hp).symm⟩⟩
  | cons p l =>
    rw [List.length_cons] at hl
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have hy := singleton hx
    obtain ⟨j,hj,hk⟩ := count hx hy
    by_cases hg : j<T
    · have hq : (run blank j).pos=p := of_decide_eq_true hj.1
      have hm : singleBlack p ∈ book T :=
        List.mem_cons.mpr (Or.inr (List.mem_map.mpr
          ⟨j,List.mem_range.mpr hg,congrArg singleBlack hq⟩))
      exact Or.inl ⟨ht,List.mem_map.mpr ⟨_,hm,(tape hy).symm⟩⟩
    · exact Or.inr ⟨p,j,Nat.le_of_not_gt hg,hj,hy,hk⟩

theorem roster (hh : Cleared T) (hc : low s 1 i) :
    Named s (book T) i ∨ Long T (run s i) := by
  by_cases ht : Before s i
  · exact (timed T ht hc).imp_right Pending.long
  · have hm : Translates (run s i) 0 := Classical.byContradiction ht
    exact Or.inr (waiting hh hm hc)

theorem exceptions (hh : Cleared T) (h : Sampled (low s 1) b n es) :
    ∃ ys, Sampled (fun i => Long T (run s i)) b n ys ∧ es.length≤(T+1)+ys.length := by
  obtain ⟨ys,hy,hg⟩ := split_labels h (fun _ => roster hh)
  exact ⟨ys,hy,by rwa [length] at hg⟩

end LangtonsAnt.Bilateral.Active.Labels

/-!
# Uniform finite-interval rate even on arbitrary transients

All additive terms are independent of the source. The empty interval
is treated separately from the inclusive-gap quotient.
-/
namespace LangtonsAnt.Bilateral.Active.Labels
open Trim Debit Focus Compact Onset Onset.Cost
open Cadence Roster Surplus

variable {s r : State} {p q v : Point} {xs : List Point} {rs : List State}
  {b d i j l n t k T H P : Nat} {E : Nat → Prop} {es : List Nat}

theorem quotient (hh : Test T) (h : Sampled (fun i => Long T (run s i)) b n es) :
    es.length≤(n-1)/(T+1)+1 := by
  let tag := fun i => (i-b)/(T+1)
  have strict (i j : Nat) (hi : i ∈ es) (hj : j ∈ es) (hlt : i<j) :
      tag i<tag j := by
    obtain ⟨hb,_,hp⟩ := h.2 _ hi
    obtain ⟨_,_,hq⟩ := h.2 _ hj
    have hg := Long.spacing hh hp hlt hq
    have hx := Nat.div_le_div_right (c:=T+1) (by omega : i-b+(T+1)≤j-b)
    rw [Nat.add_div_right _ (Nat.succ_pos T)] at hx
    exact hx
  have hu : (es.map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ h.1
    intro i j hi hj hne he
    by_cases hlt : i<j
    · exact Nat.ne_of_lt (strict i j hi hj hlt) he
    · exact Nat.ne_of_lt (strict j i hj hi (by omega)) he.symm
  have hs : es.map tag ⊆ List.range ((n-1)/(T+1)+1) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,hn,_⟩ := h.2 i hi
    exact List.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (c:=T+1) (by omega : i-b≤n-1)))
  simpa only [List.length_map,List.length_range] using hu.length_le_of_subset hs

theorem bound (hh : Test T) (h : Sampled (low s 1) b n es) :
    es.length≤(T+1)+((n-1)/(T+1)+1) ∧
    (T+1)*es.length≤n+((T+1)*(T+1)+T) := by
  obtain ⟨ys,hy,hl⟩ := exceptions hh.cleared h
  have he := quotient hh hy
  have hm : es.length≤(T+1)+((n-1)/(T+1)+1) := by omega
  refine ⟨hm,?_⟩
  by_cases hz : n=0
  · have hx := h.size
    rw [show es.length=0 by omega,Nat.mul_zero]
    exact Nat.zero_le _
  have hu := Nat.mul_le_mul_left (T+1) hm
  rw [Nat.mul_add (T+1) (T+1),Nat.mul_add (T+1) ((n-1)/(T+1)),Nat.mul_one] at hu
  have hv := Nat.mul_div_le (n-1) (T+1)
  omega

end LangtonsAnt.Bilateral.Active.Labels
