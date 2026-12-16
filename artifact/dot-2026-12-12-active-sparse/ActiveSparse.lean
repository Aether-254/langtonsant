import ActiveCompact
import Phase49Blank

/-!
# A single future-active mark

Only the original late one-cell theorem is needed. No claim about
solving any of the early singleton instances is used.
-/
namespace LangtonsAnt.Bilateral.Active.Sparse
open Trim Debit Focus Compact Onset Onset.Cost

variable {s r : State} {p q : Point} {i j n k t m R N : Nat} {xs ys : List Point}

theorem moves_of_standard (hs : EventuallyStandard s) : Moves s := by
  obtain ⟨a,v,_,ha⟩ := hs
  exact ⟨a,104,v,by decide,ha.1.drift_ne_zero (by decide),ha.1⟩

theorem pull (h : Path (north s) r) (he : EventuallyStandard r) :
    EventuallyStandard s := by
  have hh := (h.eventual.mpr he).pose s.dir s.pos
  rwa [placed] at hh

theorem model (h : ¬EventuallyStandard s) (hc : Cap s 1) :
    ∃ p, Stock (north s) [p] ∧ Path (north s) (singleBlack p) := by
  obtain ⟨xs,hx⟩ := hc.rotate.supply
  obtain ⟨ys,hl,hy⟩ := hc.rotate
  have hh : xs.length≤1 := Nat.le_trans (hx.le hy) hl
  cases xs with
  | nil =>
    have he : replace (north s) []=blank := by
      simp [replace,FiniteState.toState,blank,(north_zero s).1,(north_zero s).2]
    have hp := hx.path
    rw [he] at hp
    exact False.elim (h (pull hp ⟨12080,(-2,-2),diagonal_rotated_southwest .north,
      blank_standard⟩))
  | cons p l =>
    rw [List.length_cons] at hh
    have en : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have he : replace (north s) [p]=singleBlack p := by
      simp [replace,FiniteState.toState,singleBlack,(north_zero s).1,(north_zero s).2]
    exact ⟨p,hx,by rw [← he];exact hx.path⟩

theorem early (h : ¬EventuallyStandard s) (hc : Cap s 1) :
    ∃ p, Stock (north s) [p] ∧ Path (north s) (singleBlack p) ∧
      ∃ t, t<13952 ∧ FirstContact (fun q => decide (q=p)) blank t := by
  obtain ⟨p,hp,he⟩ := model h hc
  refine ⟨p,hp,he,?_⟩
  rcases firstContact_or_never (fun q => decide (q=p)) blank with ht|ht
  · obtain ⟨t,hh⟩ := ht
    refine ⟨t,?_,hh⟩
    exact Nat.lt_of_not_ge (fun hl => h (pull he (singleBlack_late_all hh hl)))
  · apply False.elim
    apply h
    apply pull he
    rw [singleBlack_eq_perturb]
    exact ⟨12080,(-2,-2),diagonal_rotated_southwest .north,
      perturb_standard_of_avoids blank_standard ht⟩

theorem immediate (h : ¬EventuallyStandard s) (hc : Cap s 1) : Soon (north s) 13952 := by
  obtain ⟨p,hp,he,t,ht,hh⟩ := early h hc
  intro q hq
  have hqp : q=p := by simpa only [List.mem_singleton] using (hp.mem q).mpr hq
  subst q
  refine visit_iff.mpr ⟨t,ht,(he t).1.trans ?_⟩
  rw [singleBlack_eq_perturb,firstContact_state hh]
  exact of_decide_eq_true hh.1

theorem cap_one (h : ¬Moves s) : ∃ T, ∀ n, T≤n → ¬Cap (run s n) 1 := by
  apply Classical.byContradiction
  intro hn
  have hs : Often (fun r => Cap r 1) s := by
    intro T
    apply Classical.byContradiction
    intro he
    exact hn ⟨T,fun n ht hc => he ⟨n,ht,hc⟩⟩
  obtain ⟨c⟩ := patch hs
  have hm := List.length_eq_zero_iff.mp (show c.marks.length=0 by have := c.drop h;omega)
  obtain ⟨T,ht⟩ := c.settles (visits c.core 13952)
  obtain ⟨n,hn',hc⟩ := c.often T
  have he : ¬EventuallyStandard (run s n) :=
    fun he => h (moves_of_standard he.of_run)
  have hc' : Cap (run s n) 1 := Cap.unrotate (c.small n hc)
  obtain ⟨p,hp,_,t,hh,ha⟩ := early he hc'
  have hb : c.core=blank := by simp [Patch.core,hm,FiniteState.toState,blank]
  have hv : p ∈ visits c.core 13952 := by
    rw [hb]
    exact visit_iff.mpr ⟨t,hh,of_decide_eq_true ha.1⟩
  have hx := (ht n hn' hc p hv).mp ((hp.mem p).mp (by simp))
  simp [hm] at hx

end LangtonsAnt.Bilateral.Active.Sparse

/-!
# A finite exception count from early blank visits

A bound on the list covering the early *positions* of the blank
path suffices. No early case recovery is needed to use this result.
-/
namespace LangtonsAnt.Bilateral.Active.Sparse
open Trim Debit Focus Compact Onset Onset.Cost

variable {s r : State} {p q : Point} {i j n k t m R N : Nat} {xs ys : List Point}

theorem repeat_tag (hi : Path (snap s i) r) (hj : Path (snap s j) r)
    (hlt : i<j) : Translates s i := by
  have hr : Oblique.Clock.Reads s i (j-i) := by
    intro n hn
    have he := (hj.read (n-i)).trans (hi.read (n-i)).symm
    rwa [snap_read,snap_read,show i+(n-i)=n by omega,
      show j+(n-i)=n+(j-i) by omega] at he
  obtain ⟨v,hv⟩ := hr.highway
  exact ⟨j-i,v,by omega,hv.drift_ne_zero (by omega),hv⟩

theorem room (h : ¬EventuallyStandard s)
    (cover : ∀ j, j<13952 → (run blank j).pos ∈ xs)
    (l : List Nat) (hd : l.Nodup)
    (hc : ∀ n ∈ l, Cap (run s n) 1) (hb : ∀ n ∈ l, ¬Translates s n) :
    l.length≤xs.length := by
  classical
  let Touch := fun n p => p ∈ xs ∧ Path (snap s n) (singleBlack p)
  have ex (n : Nat) (hn : n ∈ l) : ∃ p, Touch n p := by
    have he : ¬EventuallyStandard (run s n) := fun hh => h hh.of_run
    obtain ⟨p,_,ha,t,ht,hh⟩ := early he (hc n hn)
    have hh' : (run blank t).pos=p := of_decide_eq_true hh.1
    exact ⟨p,hh' ▸ cover t ht,ha⟩
  let f := fun n => if hn : n ∈ l then Classical.choose (ex n hn) else (0,0)
  have hf (n : Nat) (hn : n ∈ l) : Touch n (f n) := by
    dsimp only [f]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (ex n hn)
  have hu : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hd
    intro i j hi hj hne he
    have h₀ := (hf i hi).2
    have h₁ := (hf j hj).2
    rw [he] at h₀
    by_cases hlt : i<j
    · exact hb i hi (repeat_tag h₀ h₁ hlt)
    · exact hb j hj (repeat_tag h₁ h₀ (by omega))
  have hsub : l.map f ⊆ xs := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact (hf i hi).1
  simpa only [List.length_map] using hu.length_le_of_subset hsub

theorem limit (h : ¬Moves s) (l : List Nat) (hd : l.Nodup)
    (hc : ∀ n ∈ l, Cap (run s n) 1) : l.length≤13952 := by
  have he : ¬EventuallyStandard s := fun hh => h (moves_of_standard hh)
  have hf := room he (xs:=visits blank 13952)
    (fun j hj => visit_iff.mpr ⟨j,hj,rfl⟩) l hd hc (fun i _ hi => h ⟨i,hi⟩)
  rwa [visits,List.length_map,List.length_range] at hf

theorem trigger (h : Many (fun r => Cap r 1) s 13952) : Moves s := by
  apply Classical.byContradiction
  intro he
  obtain ⟨l,hd,hc,hl⟩ := h
  exact Nat.not_lt_of_le (limit he l hd hc) hl

theorem two (h : ¬Cap s 1) : ∃ p q, p≠q ∧ Used s p ∧ Used s q := by
  apply Classical.byContradiction
  intro hn
  apply h
  by_cases he : ∃ p, Used s p
  · obtain ⟨p,hp⟩ := he
    refine ⟨[p],Nat.le_refl _,?_⟩
    intro q hq
    have heq : q=p := Classical.byContradiction (fun hu => hn ⟨q,p,hu,hq,hp⟩)
    exact List.mem_singleton.mpr heq
  · exact ⟨[],by decide,fun q hq => False.elim (he ⟨q,hq⟩)⟩

theorem late_pair (h : ¬Moves s) : ∃ T, ∀ n, T≤n →
    ∃ p q, p≠q ∧ Used (run s n) p ∧ Used (run s n) q := by
  obtain ⟨T,ht⟩ := cap_one h
  exact ⟨T,fun n hn => two (ht n hn)⟩

end LangtonsAnt.Bilateral.Active.Sparse
