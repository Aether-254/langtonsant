import ActiveLabels
import ActiveDescent

/-!
# Monitor all active marks during a fixed finite window

A finite template has a finite common deadline for observing each
active site at every lag below L. This deadline is existential, not
a claim that unobserved marks can be detected as such by a program.
-/
namespace LangtonsAnt.Bilateral.Active.Window
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Descent

variable {s r : State} {p q : Point} {xs ys : List Point} {rs ls : List State}
  {b d i j l n t k L N M W : Nat} {E : Nat → Prop} {es : List Nat}

def Tracks (s : State) (L N : Nat) := ∀ j, j<L → Soon (run s j) N

theorem extend (h : Soon s N) (hm : N≤M) : Soon s M := by
  intro p hp
  obtain ⟨i,hi,he⟩ := visit_iff.mp (h p hp)
  exact visit_iff.mpr ⟨i,by omega,he⟩

theorem tracks (hs : Supply s) (L : Nat) : ∃ N, Tracks s L N := by
  induction L with
  | zero => exact ⟨0,fun _ hj => False.elim (by omega)⟩
  | succ L ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := deadline (hs.later L)
    refine ⟨M+N,?_⟩
    intro j hj
    by_cases he : j=L
    · subst j
      exact extend hN (by omega)
    · exact extend (hM j (by omega)) (by omega)

theorem later_active (h : Break r s t) (hj : j≤t) :
    Used (run s j) (run s t).pos := by
  refine ⟨⟨t-j,by rw [← run_add,Nat.add_sub_of_le hj]⟩,?_⟩
  have hx : (run s t).pos ∉ visits s j := by
    intro hp
    obtain ⟨i,hi,he⟩ := visit_iff.mp hp
    exact h.other (visit_iff.mpr ⟨i,by omega,he⟩)
  exact (unchanged hx).trans ((unchanged h.other).symm.trans h.black)

theorem absent (h : Break r s t) (hn : j+N≤t) (hr : Soon (run r j) N) :
    ¬ Used (run r j) (run s t).pos := by
  intro hp
  obtain ⟨i,hi,he⟩ := visit_iff.mp (hr _ hp)
  rw [← run_add,← (h.pose t (Nat.le_refl _)).1] at he
  exact h.fresh (visit_iff.mpr ⟨j+i,by omega,he⟩)

theorem transfer (h : Break r s t) (hn : j+N≤t) (hr : Soon (run r j) N)
    (hp : Used (run r j) p) : Used (run s j) p := by
  obtain ⟨ha,hd⟩ := h.pose j (by omega)
  apply prefix_active ha hd _ hr hp
  intro i hi
  rw [read_after,read_after]
  exact h.reads _ (by omega)

def Shadows (s r : State) (k L : Nat) :=
  ∀ j, j<L → low s (k+1) j → low r k j

theorem shadow (h : Break r s t) (hr : Tracks r L N) (ht : L+N≤t) :
    Shadows s r k L := by
  intro j hj hc
  have hu := hr j hj
  obtain ⟨xs,hx⟩ := supplied hu.tight
  let q := (run s t).pos
  have hn : q ∉ xs := fun hq => absent h (by omega : j+N≤t) hu ((hx.mem q).mp hq)
  have hm : ∀ p ∈ q::xs, Used (run s j) p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|he
    · exact later_active h (by omega)
    · exact transfer h (by omega : j+N≤t) hu ((hx.mem _).mp he)
  have hl := extent hc (List.nodup_cons.mpr ⟨hn,hx.clean⟩) hm
  rw [List.length_cons] at hl
  exact ⟨xs,by omega,fun p => (hx.mem p).mpr⟩

end LangtonsAnt.Bilateral.Active.Window

/-!
# Each early disagreement adds a genuinely new active site

Only the normalized active set is retained in a template. Initial
black sites never queried on the actual path may be arbitrary.
-/
namespace LangtonsAnt.Bilateral.Active.Window
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Descent

variable {s r : State} {p q : Point} {xs ys : List Point} {rs ls : List State}
  {b d i j l n t k L N M W : Nat} {E : Nat → Prop} {es : List Nat}

def leaf (xs : List Point) := (FiniteState.mk xs (0,0) .north).toState

def Fits (s : State) (k : Nat) (xs : List Point) :=
  s.pos=(0,0) ∧ s.dir=.north ∧ Cap s (k+1) ∧ (∀ p ∈ xs, Used s p)

theorem fork (h : Fits s k xs) :
    readColor s=readColor (leaf xs) ∨
      ∃ t, Break (leaf xs) s t ∧ (run (leaf xs) t).pos ∉ xs ∧
        Fits s k ((run (leaf xs) t).pos::xs) := by
  have he := masked (s:=s) (r:=leaf xs) h.1 h.2.1
  rcases firstContact_or_never (delta (leaf xs) s) (leaf xs) with hx|hx
  · obtain ⟨t,ht⟩ := hx
    let p := (run (leaf xs) t).pos
    have hb : (leaf xs).board p=true ↔ p ∈ xs := decide_eq_true_iff
    have hn : p ∉ xs := by
      intro hp
      have hd : delta (leaf xs) s p=true := ht.1
      rw [delta,hb.mpr hp,(h.2.2.2 p hp).2] at hd
      contradiction
    have hw : (leaf xs).board p=false := Bool.eq_false_iff.mpr (fun ht => hn (hb.mp ht))
    have hm := Mirror.cross ht hw
    rw [← he] at hm
    refine Or.inr ⟨t,hm,hn,h.1,h.2.1,h.2.2.1,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hx
    · rw [(hm.pose t (Nat.le_refl _)).1]
      exact later_active (j:=0) hm (Nat.zero_le _)
    · exact h.2.2.2 _ hx
  · have hp : Path s (leaf xs) := by
      intro j
      rw [he]
      have hh := perturb_avoids_forever hx j
      exact ⟨hh.1,hh.2.1⟩
    exact Or.inl (funext hp.read)

def Served (s : State) (k L : Nat) (rs : List State) :=
  readColor s ∈ rs.map readColor ∨ ∃ r, Shadows s r k L

theorem Served.mono (h : Served s k L rs) (hx : rs ⊆ ls) : Served s k L ls := by
  rcases h with he|he
  · obtain ⟨r,hr,hr'⟩ := List.mem_map.mp he
    exact Or.inl (List.mem_map.mpr ⟨r,hx hr,hr'⟩)
  · exact Or.inr he

theorem bundle (ys : List Point)
    (h : ∀ p ∈ ys, p ∉ xs → ∃ rs, ∀ s, Fits s k (p::xs) → Served s k L rs) :
    ∃ rs, ∀ p ∈ ys, p ∉ xs → ∀ s, Fits s k (p::xs) → Served s k L rs := by
  induction ys with
  | nil => exact ⟨[],by simp⟩
  | cons p ys ih =>
    obtain ⟨ls,hl⟩ := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq))
    by_cases hp : p ∈ xs
    · refine ⟨ls,?_⟩
      intro q hq hn
      rcases List.mem_cons.mp hq with rfl|hq
      · exact False.elim (hn hp)
      · exact hl _ hq hn
    · obtain ⟨rs,hr⟩ := h p List.mem_cons_self hp
      refine ⟨rs++ls,?_⟩
      intro q hq hn s hs
      rcases List.mem_cons.mp hq with rfl|hq
      · exact (hr s hs).mono (List.subset_append_left _ _)
      · exact (hl _ hq hn s hs).mono (List.subset_append_right _ _)

end LangtonsAnt.Bilateral.Active.Window

/-!
# A finite roster or one-cap descent, for any normalized snapshot

At a node the first disagreement before the deadline adds a new
mark to the mask. An exact match is retained as an exceptional tape,
not treated as an escape.
-/
namespace LangtonsAnt.Bilateral.Active.Window
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Descent

variable {s r : State} {p q : Point} {xs ys : List Point} {rs ls : List State}
  {b d i j l n t k L N M W : Nat} {E : Nat → Prop} {es : List Nat}

theorem tree (k L d : Nat) (xs : List Point) (hd : xs.Nodup)
    (hg : k+1<xs.length+d) :
    ∃ rs, ∀ s, Fits s k xs → Served s k L rs := by
  induction d generalizing xs with
  | zero =>
    refine ⟨[],?_⟩
    intro s hs
    have hl := extent hs.2.2.1 hd hs.2.2.2
    omega
  | succ d ih =>
    have hy : Supply (leaf xs) :=
      Supply.of_finite (FiniteState.finiteSupport ⟨xs,(0,0),.north⟩)
    obtain ⟨N,hN⟩ := tracks hy L
    obtain ⟨rs,hr⟩ := bundle (k:=k) (L:=L) (xs:=xs) (visits (leaf xs) (L+N))
      (fun q _ hq => ih (q::xs) (List.nodup_cons.mpr ⟨hq,hd⟩)
        (by rw [List.length_cons];omega))
    refine ⟨leaf xs::rs,?_⟩
    intro s hs
    rcases fork hs with he|⟨t,ht,hq,hf⟩
    · exact Or.inl (List.mem_map.mpr ⟨_,List.mem_cons_self,he.symm⟩)
    by_cases hl : t<L+N
    · exact (hr _ (visit_iff.mpr ⟨t,hl,rfl⟩) hq s hf).mono (List.subset_cons_self _ _)
    · exact Or.inr ⟨leaf xs,shadow ht hN (Nat.le_of_not_gt hl)⟩

theorem cap_path (h : Path s r) (hc : Cap s k) : Cap r k := by
  obtain ⟨xs,hl,hx⟩ := hc
  exact ⟨xs,hl,fun p hp => hx p ((used_path h p).mpr hp)⟩

theorem cap_tape (h : readColor s=readColor r) (hc : Cap s k) : Cap r k := by
  have hp := (north_zero s).1.trans (north_zero r).1.symm
  have hd := (north_zero s).2.trans (north_zero r).2.symm
  have hr : ∀ n, readColor (north s) n=readColor (north r) n := by
    intro n
    simp only [north,normalize_readColor]
    exact congrFun h n
  have hy : Path (north s) (north r) :=
    fun n => prefix_pose (N:=n) hp hd (fun i _ => hr i) n (Nat.le_refl _)
  exact Cap.unrotate (cap_path hy hc.rotate)

def Pre (s : State) (k i : Nat) := Before s i ∧ low s k i

def Keeps (s : State) (k L i : Nat) :=
  ∃ r, ∀ j, j<L → low s (k+1) (i+j) → low r k j

theorem alternatives (k L : Nat) :
    ∃ rs, ∀ s i, Pre s (k+1) i → Named s rs i ∨ Keeps s k L i := by
  obtain ⟨rs,hr⟩ := tree k L (k+2) [] List.nodup_nil (by simp)
  refine ⟨rs,?_⟩
  rintro s i ⟨hb,hc⟩
  have hx : Fits (snap s i) k [] :=
    ⟨(north_zero _).1,(north_zero _).2,Cap.rotate hc,by simp⟩
  rcases hr _ hx with he|⟨r,h⟩
  · left
    refine ⟨hb,?_⟩
    have ht : readColor (run s i)=readColor (snap s i) := by
      funext j
      rw [read_after,snap_read]
    rwa [ht]
  · right
    refine ⟨r,?_⟩
    intro j hj hm
    apply h j hj
    apply cap_tape (s:=run s (i+j)) _ hm
    funext l
    rw [read_after,read_after,snap_read,Nat.add_assoc]

end LangtonsAnt.Bilateral.Active.Window

/-!
# Counting one block, including empty and truncated blocks

For a nonempty block use the earliest sampled time, not the left
boundary. Its entire remaining block fits in the next L positions.
-/
namespace LangtonsAnt.Bilateral.Active.Window
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Descent

variable {s r : State} {p q : Point} {xs ys : List Point} {rs ls : List State}
  {b d i j l n t k L N M W : Nat} {E : Nat → Prop} {es : List Nat}

def Price (k L W : Nat) :=
  ∀ r es, Sampled (low r k) 0 L es → es.length≤W

def Ordinary (s : State) (k L i : Nat) := low s (k+1) i ∧ Keeps s k L i

theorem local_bound (hw : Price k L W) (h : Sampled (Ordinary s k L) b n es)
    (hn : n≤L) : es.length≤W := by
  cases es with
  | nil => exact Nat.zero_le _
  | cons a es =>
    obtain ⟨i,hi,hm⟩ := exists_first_nat (fun i => i ∈ a::es) ⟨a,List.mem_cons_self⟩
    obtain ⟨hb,_,_,r,hr⟩ := h.2 _ hi
    have hs : Sampled (low s (k+1)) i L (a::es) := by
      refine ⟨h.1,?_⟩
      intro j hj
      obtain ⟨_,hj',hh,_⟩ := h.2 j hj
      have hx : i≤j := Nat.le_of_not_gt (fun he => hm j he hj)
      exact ⟨hx,by omega,hh⟩
    obtain ⟨ys,hy,he⟩ := Density.rebase hs hr
    rw [← he]
    exact hw r ys hy

theorem blocks (hw : Price k L W) (d : Nat)
    (h : Sampled (Ordinary s k L) b n es) (hn : n≤L*d) :
    es.length≤W*d := by
  induction d generalizing b n es with
  | zero =>
    simp only [Nat.mul_zero] at hn ⊢
    exact Nat.le_trans h.size hn
  | succ d ih =>
    rw [Nat.mul_succ] at hn ⊢
    by_cases he : n≤L
    · have := local_bound hw h he
      omega
    obtain ⟨ys,zs,hy,hz,hg⟩ := split_sample h (by omega : L≤n)
    have h₀ := local_bound hw hy (Nat.le_refl _)
    have h₁ := ih hz (by omega)
    omega

def windows (n L : Nat) := if n=0 then 0 else (n-1)/L+1

theorem span (n : Nat) (hl : 0<L) :
    n≤L*windows n L ∧ L*windows n L≤n+(L-1) := by
  unfold windows
  split
  · subst n
    simp
  · have hx := Nat.lt_mul_div_succ (n-1) hl
    have hy := Nat.mul_div_le (n-1) L
    rw [Nat.mul_succ] at hx ⊢
    omega

end LangtonsAnt.Bilateral.Active.Window

/-!
# One exceptional constant for all sources, starts and lengths

For a fixed k,L the finite roster is chosen before W or the
sampled trajectory. It may count duplicate labels.
-/
namespace LangtonsAnt.Bilateral.Active.Window
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Labels Descent

variable {s r : State} {p q : Point} {xs ys : List Point} {rs ls : List State}
  {b d i j l n t k L N M W : Nat} {E : Nat → Prop} {es : List Nat}

def Envelope (k L C : Nat) :=
  ∀ W, Price k L W → ∀ s b n es, Sampled (Pre s (k+1)) b n es →
    es.length≤C+W*windows n L

theorem envelope (k : Nat) (hl : 0<L) : ∃ C, Envelope k L C := by
  obtain ⟨rs,hr⟩ := alternatives k L
  refine ⟨rs.length,?_⟩
  intro W hw s b n es hh
  have hx : ∀ i, Pre s (k+1) i → Named s rs i ∨ Ordinary s k L i := by
    intro i hi
    exact (hr s i hi).imp_right (fun hg => ⟨hi.2,hg⟩)
  obtain ⟨ys,hy,he⟩ := split_labels hh hx
  have ht := blocks hw _ hy (span n hl).1
  omega

theorem affine (k : Nat) (hl : 0<L) :
    ∃ C : Nat, ∀ W, Price k L W → ∀ s b n es,
      Sampled (Pre s (k+1)) b n es →
      L*es.length≤W*n+(L*C+W*(L-1)) := by
  obtain ⟨C,hC⟩ := envelope k hl
  refine ⟨C,?_⟩
  intro W hw s b n es hh
  have hx := Nat.mul_le_mul_left L (hC W hw s b n es hh)
  rw [Nat.mul_add,Nat.mul_left_comm L W] at hx
  have hy := Nat.mul_le_mul_left W (span n hl).2
  rw [Nat.mul_add] at hy
  omega

end LangtonsAnt.Bilateral.Active.Window
