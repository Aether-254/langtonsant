import BoardTraceDensity
import BoardTraceInduced

/-!
# Compact cores of low-black snapshots

If a finite seed has arbitrarily late snapshots covered by k black
positions, the displacement estimate first bounds the head at those
times. Select a constant pose and a maximal fixed collection of marks.
Along a cofinal subsequence the complete board then agrees on every
fixed finite set with that core. No compactness theorem is needed.
-/
namespace LangtonsAnt.LowBlack
open BoardTrace

def Few (s : State) (k : Nat) : Prop :=
  ∃ xs : List Point, xs.length ≤ k ∧ ∀ p, s.board p = true → p ∈ xs

def Cofinal (P : Nat → Prop) : Prop := ∀ T, ∃ n ≥ T, P n

theorem Cofinal.finite {α : Type} {P : Nat → Prop} (h : Cofinal P)
    (f : Nat → α) (xs : List α) (hm : ∀ n, P n → f n ∈ xs) :
    ∃ a, Cofinal (fun n => P n ∧ f n = a) := by
  induction xs generalizing P with
  | nil =>
    obtain ⟨n,_,hn⟩ := h 0
    exact (List.not_mem_nil (hm n hn)).elim
  | cons a xs ih =>
    by_cases ha : Cofinal (fun n => P n ∧ f n = a)
    · exact ⟨a,ha⟩
    simp only [Cofinal,Classical.not_forall,not_exists,not_and] at ha
    obtain ⟨U,hU⟩ := ha
    have h' : Cofinal (fun n => P n ∧ U ≤ n) := by
      intro T
      obtain ⟨n,hn,hp⟩ := h (T+U)
      exact ⟨n,by omega,hp,by omega⟩
    obtain ⟨b,hb⟩ := ih h' (fun n hn => (List.mem_cons.mp (hm n hn.1)).resolve_left
      (hU n hn.2 hn.1))
    refine ⟨b,fun T => ?_⟩
    obtain ⟨n,hn,⟨hp,_⟩,he⟩ := hb T
    exact ⟨n,hn,hp,he⟩

def square (R : Nat) : List Point :=
  let coords := (List.range (2*R+1)).map fun i : Nat => (i:Int)-R
  coords.flatMap fun x => coords.map fun y => (x,y)

theorem mem_square {p : Point} {R : Nat} (hx : p.1.natAbs ≤ R) (hy : p.2.natAbs ≤ R) :
    p ∈ square R := by
  refine List.mem_flatMap.mpr ⟨p.1,List.mem_map.mpr ⟨(p.1+R).toNat,
    List.mem_range.mpr (by omega),by omega⟩,?_⟩
  exact List.mem_map.mpr ⟨p.2,List.mem_map.mpr ⟨(p.2+R).toNat,
    List.mem_range.mpr (by omega),by omega⟩,rfl⟩

theorem radius_list (xs : List Point) :
    ∃ R : Nat, ∀ p ∈ xs, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨R+p.1.natAbs+p.2.natAbs,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | he
    · omega
    · have := hR q he;omega

variable {s : State} {k : Nat}

theorem bounded_heads (hf : FiniteSupport s.board) (k : Nat) :
    ∃ R : Nat, ∀ n, Few (run s n) k → (run s n).pos ∈ square R := by
  obtain ⟨xs,hx⟩ := hf
  let R := (middle s).1.natAbs+(middle s).2.natAbs+xs.length+k+1
  refine ⟨R,fun n hn => ?_⟩
  obtain ⟨ys,hy,hc⟩ := hn
  have h1 := black_displacement false s n hx hc
  have h2 := black_displacement true s n hx hc
  simp only [coord,Bool.false_eq_true,ite_false,ite_true] at h1 h2
  have hx' : (middle (run s n)).1.natAbs ≤ (middle s).1.natAbs+xs.length+k := by omega
  have hy' : (middle (run s n)).2.natAbs ≤ (middle s).2.natAbs+xs.length+k := by omega
  apply mem_square
  · dsimp only [R]
    cases hd : (run s n).dir <;> simp only [middle,hd,move] at hx' ⊢ <;> omega
  · dsimp only [R]
    cases hd : (run s n).dir <;> simp only [middle,hd,move] at hy' ⊢ <;> omega

structure Cluster (s : State) (k : Nat) where
  sel : Nat → Prop
  pos : Point
  dir : Direction
  marks : List Point
  often : Cofinal sel
  small : ∀ n, sel n → Few (run s n) k
  pose : ∀ n, sel n → (run s n).pos = pos ∧ (run s n).dir = dir
  unique : marks.Nodup
  marked : ∀ n, sel n → ∀ p ∈ marks, (run s n).board p = true
  full : ∀ p, p ∉ marks → ¬ Cofinal (fun n => sel n ∧ (run s n).board p = true)

private theorem enlarge (p : Point) (d : Direction)
    (m : Nat) (P : Nat → Prop) (hp : Cofinal P)
    (hs : ∀ n, P n → Few (run s n) k)
    (hq : ∀ n, P n → (run s n).pos = p ∧ (run s n).dir = d)
    (xs : List Point) (hd : xs.Nodup) (hb : ∀ n, P n → ∀ q ∈ xs, (run s n).board q = true)
    (hm : k < xs.length+m) : Nonempty (Cluster s k) := by
  induction m generalizing P xs with
  | zero =>
    obtain ⟨n,_,hn⟩ := hp 0
    obtain ⟨ys,hy,hc⟩ := hs n hn
    have hsub : xs ⊆ ys := fun q h => hc q (hb n hn q h)
    have := hd.length_le_of_subset hsub
    omega
  | succ m ih =>
    by_cases h : ∃ q, q ∉ xs ∧ Cofinal (fun n => P n ∧ (run s n).board q = true)
    · obtain ⟨q,hq',ht⟩ := h
      refine ih _ ht (fun n hn => hs n hn.1) (fun n hn => hq n hn.1)
        (q::xs) (List.nodup_cons.mpr ⟨hq',hd⟩) ?_ (by rw [List.length_cons];omega)
      intro n hn r hr
      rcases List.mem_cons.mp hr with rfl | he
      · exact hn.2
      · exact hb n hn.1 r he
    · exact ⟨⟨P,p,d,xs,hp,hs,hq,hd,hb,fun q hn ht => h ⟨q,hn,ht⟩⟩⟩

theorem cluster_exists (hf : FiniteSupport s.board)
    (h : Cofinal (fun n => Few (run s n) k)) : Nonempty (Cluster s k) := by
  obtain ⟨R,hR⟩ := bounded_heads hf k
  obtain ⟨p,hp⟩ := h.finite (fun n => (run s n).pos) _ hR
  obtain ⟨d,hd⟩ := hp.finite (fun n => (run s n).dir) [.north,.east,.south,.west]
    (by intro n _;cases (run s n).dir <;> simp)
  exact enlarge p d (k+1) _ hd (fun _ hn => hn.1.1) (fun _ hn => ⟨hn.1.2,hn.2⟩)
    [] List.nodup_nil (by simp) (by simp)

namespace Cluster

def core (c : Cluster s k) : State :=
  ⟨fun p => decide (p ∈ c.marks),c.pos,c.dir⟩

theorem size (c : Cluster s k) {n : Nat} (hn : c.sel n) {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p ∈ xs, (run s n).board p = true) : xs.length ≤ k := by
  obtain ⟨ys,hy,hc⟩ := c.small n hn
  exact Nat.le_trans (hd.length_le_of_subset (show xs ⊆ ys from fun q hq => hc q (hb q hq))) hy

theorem stabilizes (c : Cluster s k) (xs : List Point) :
    ∃ U : Nat, ∀ n ≥ U, c.sel n → ∀ p ∈ xs, (run s n).board p = c.core.board p := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨T,hT⟩ := ih
    have hv : ∃ V, ∀ n ≥ V, c.sel n → (run s n).board p = c.core.board p := by
      by_cases he : p ∈ c.marks
      · exact ⟨0,fun n _ hn => by simp [core,he,c.marked n hn p he]⟩
      · have h := c.full p he
        simp only [Cofinal,Classical.not_forall,not_exists,not_and] at h
        obtain ⟨U,hU⟩ := h
        exact ⟨U,fun n h hn => by simp [core,he,Bool.eq_false_iff.mpr (hU n h hn)]⟩
    obtain ⟨V,hV⟩ := hv
    refine ⟨T+V,fun n hn hs q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hm
    · exact hV n (by omega) hs
    · exact hT n (by omega) hs q hm

theorem eventually_different (c : Cluster s k) :
    ∃ U : Nat, ∀ n ≥ U, (run s n).board ≠ c.core.board := by
  by_cases h : ∃ t, (run s t).board = c.core.board
  · obtain ⟨t,ht⟩ := h
    exact ⟨t+1,fun n hn he => by have := board_injective s (he.trans ht.symm);omega⟩
  · exact ⟨0,fun n _ he => h ⟨n,he⟩⟩

theorem extra (c : Cluster s k) {n : Nat} (hn : c.sel n) {p : Point}
    (he : (run s n).board p ≠ c.core.board p) :
    (run s n).board p = true ∧ p ∉ c.marks := by
  by_cases hm : p ∈ c.marks
  · exact (he (by simp [core,hm,c.marked n hn p hm])).elim
  · refine ⟨?_,hm⟩
    cases hb : (run s n).board p <;> simp_all [core]

end Cluster
end LangtonsAnt.LowBlack
