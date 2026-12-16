import ActiveRoster

/-!
# Positive upper Banach density gives arbitrarily long dense starts

The ratio (R+1)/H is fixed. Samples are arbitrary duplicate-free
lists inside half-open windows, as in ActiveRoster.
-/
namespace LangtonsAnt.Bilateral.Active.Surplus
open Trim Debit Focus Compact Roster Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {R H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

def Excess (P : Nat → Prop) (H R : Nat) :=
  ∀ C : Nat, ∃ b n es, Sampled P b n es ∧ (R+1)*n+C<H*es.length

def Good (P : Nat → Prop) (H R b N : Nat) :=
  ∀ l, 0<l → l≤N → ∃ es, Sampled P b l es ∧ (R+1)*l≤H*es.length

theorem Good.starts (h : Good P H R b N) (hN : 0<N) : P b := by
  obtain ⟨es,he,hl⟩ := h 1 (by decide) hN
  cases es with
  | nil => simp at hl
  | cons i es =>
    obtain ⟨hb,hj,hp⟩ := he.2 i (by simp)
    rwa [show b=i by omega]

theorem Good.truncate (h : Good P H R b N) (hm : m≤N) : Good P H R b m :=
  fun l hl hn => h l hl (Nat.le_trans hn hm)

theorem Good.present (h : ∀ N, Good P H R 0 N) : ¬ZeroDensity P := by
  intro hz
  obtain ⟨L,hh⟩ := hz (H+1)
  obtain ⟨es,he,hg⟩ := h (L+1) (L+1) (Nat.succ_pos _) (Nat.le_refl _)
  have hx := hh _ _ _ (Nat.le_succ _) he
  rw [Nat.succ_mul] at hx
  have hy := Nat.mul_le_mul_right (L+1) (Nat.succ_pos R)
  rw [Nat.one_mul] at hy
  have hl : L+1≤H*es.length := Nat.le_trans hy hg
  by_cases h₀ : es.length=0
  · rw [h₀,Nat.mul_zero] at hl
    omega
  · omega

theorem split_sample (h : Sampled P b n events) (hl : l≤n) :
    ∃ left right, Sampled P b l left ∧ Sampled P (b+l) (n-l) right ∧
      events.length=left.length+right.length := by
  let f := fun i => decide (i<b+l)
  refine ⟨events.filter f,events.filter (fun i => ¬f i),⟨h.1.filter _,?_⟩,
    ⟨h.1.filter _,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    obtain ⟨hb,_,hp⟩ := h.2 i hm
    exact ⟨hb,of_decide_eq_true hf,hp⟩
  · intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    obtain ⟨_,hn,hp⟩ := h.2 i hm
    have hx : ¬i<b+l := by simpa [f] using hf
    exact ⟨by omega,by omega,hp⟩
  · rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    exact List.length_eq_countP_add_countP f

end LangtonsAnt.Bilateral.Active.Surplus

/-!
# Find the start by deleting unprofitable prefixes

The reserve H·((T−b)+N) pays first for moving to time T, then
ensures at least N positions remain whenever a prefix is tested.
-/
namespace LangtonsAnt.Bilateral.Active.Surplus
open Trim Debit Focus Compact Roster Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {R H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

theorem remove (h : Sampled P b n events)
    (hh : (R+1)*n+H*(T-b+N)<H*events.length) :
    ∃ i, T≤i ∧ Good P H R i N := by
  induction n using Nat.strongRecOn generalizing b events with
  | ind n ih =>
    have hn : T-b+N<n := by
      apply Nat.lt_of_not_ge
      intro he
      have hx := Nat.mul_le_mul_left H (Nat.le_trans h.size he)
      have hy := Nat.zero_le ((R+1)*n)
      omega
    by_cases he : b<T
    · obtain ⟨left,right,hl,hr,hx⟩ := split_sample h (by omega : 1≤n)
      have hm := Nat.mul_le_mul_left H hl.size
      rw [Nat.mul_one] at hm
      have hb : T-b+N=T-(b+1)+N+1 := by omega
      rw [hb,Nat.mul_add H _ 1,Nat.mul_one,hx,Nat.mul_add H left.length right.length] at hh
      have hh' := Nat.mul_le_mul_left (R+1) (Nat.sub_le n 1)
      exact ih _ (by omega : n-1<n) hr (by omega)
    · by_cases hg : Good P H R b N
      · exact ⟨b,by omega,hg⟩
      · have missing : ∃ l, 0<l ∧ l≤N ∧
            ¬∃ es, Sampled P b l es ∧ (R+1)*l≤H*es.length := by
          apply Classical.byContradiction
          intro ho
          apply hg
          intro l hl hm
          exact Classical.byContradiction (fun hf => ho ⟨l,hl,hm,hf⟩)
        obtain ⟨l,hl,hm,hf⟩ := missing
        obtain ⟨left,right,h₀,h₁,h₂⟩ := split_sample h (by omega : l≤n)
        have ha : H*left.length<(R+1)*l := Nat.lt_of_not_ge (fun hh => hf ⟨left,h₀,hh⟩)
        have hb : T-b+N=T-(b+l)+N := by omega
        rw [hb,h₂,Nat.mul_add H left.length] at hh
        have hg' : (R+1)*l+(R+1)*(n-l)=(R+1)*n := by
          rw [← Nat.mul_add,Nat.add_sub_of_le (by omega : l≤n)]
        exact ih _ (by omega : n-l<n) h₁ (by omega)

theorem rich (h : Excess P H R) (T N : Nat) : ∃ i, T≤i ∧ Good P H R i N := by
  obtain ⟨b,n,es,he,hx⟩ := h (H*(T+N))
  have hm := Nat.mul_le_mul_left H (by omega : T-b+N≤T+N)
  exact remove he (by omega)

theorem excess (h : ¬ZeroDensity P) : ∃ H, Excess P H 0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply Rare.zero
  intro H
  apply Classical.byContradiction
  intro he
  apply hn
  refine ⟨H,?_⟩
  intro C
  apply Classical.byContradiction
  intro hf
  apply he
  refine ⟨C,?_⟩
  intro b n es hg
  apply Nat.le_of_not_gt
  intro hh
  exact hf ⟨b,n,es,hg,by simpa only [Nat.zero_add,Nat.one_mul] using hh⟩

theorem ascending (h : Excess P H R) :
    ∃ f : Nat → Nat, ∀ n : Nat, n≤f n ∧ Good P H R (f n) (n+1) := by
  have he (n : Nat) := rich h n (n+1)
  exact ⟨fun n => Classical.choose (he n),fun n => Classical.choose_spec (he n)⟩

theorem escape (f : Nat → Nat) (N : Nat) : ∃ T, ∀ n, T≤f n → N≤n := by
  induction N with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨T,ht⟩ := ih
    refine ⟨T+f n+1,?_⟩
    intro m hm
    have := ht m (by omega)
    exact Nat.lt_of_le_of_ne this (by intro he;rw [he] at hm;omega)

end LangtonsAnt.Bilateral.Active.Surplus

/-!
# Keep the growing prefix constraints during compactification

Selection is by actual source times, not an abstract sequence of
independent states. The small strengthened compactness lemma records
that no selected times are added outside a prescribed cofinal set.
-/
namespace LangtonsAnt.Bilateral.Active.Surplus
open Trim Debit Focus Compact Roster Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {R H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

def low (s : State) (k n : Nat) := Cap (run s n) k

theorem refine_patch (d : Nat) (P : Nat → Prop) (hp : Frequent P)
    (hs : ∀ n, P n → Cap (snap s n) k)
    (xs : List Point) (hd : xs.Nodup)
    (hb : ∀ n, P n → ∀ p ∈ xs, Used (snap s n) p)
    (hm : k < xs.length+d) :
    ∃ c : Patch s k, ∀ n, c.sel n → P n := by
  induction d generalizing P xs with
  | zero =>
    obtain ⟨n,_,hn⟩ := hp 0
    have := extent (hs n hn) hd (hb n hn)
    omega
  | succ d ih =>
    by_cases h : ∃ q, q ∉ xs ∧ Frequent (fun n => P n ∧ Used (snap s n) q)
    · obtain ⟨q,hq,ht⟩ := h
      have hx : ∀ n, P n ∧ Used (snap s n) q → ∀ p ∈ q::xs, Used (snap s n) p := by
        intro n hn p hp
        rcases List.mem_cons.mp hp with rfl|he
        · exact hn.2
        · exact hb n hn.1 p he
      obtain ⟨c,hc⟩ := ih _ ht (fun n hn => hs n hn.1) (q::xs)
        (List.nodup_cons.mpr ⟨hq,hd⟩) hx (by rw [List.length_cons];omega)
      exact ⟨c,fun n hn => (hc n hn).1⟩
    · exact ⟨⟨P,xs,hp,hs,hd,hb,fun q hn ht => h ⟨q,hn,ht⟩⟩,fun _ hn => hn⟩

def Dense (c : Patch s k) (H R : Nat) :=
  ∀ N, ∃ T, ∀ n, T≤n → c.sel n → Good (low s k) H R n N

theorem select (h : Excess (low s k) H R) : ∃ c : Patch s k, Dense c H R := by
  obtain ⟨f,hf⟩ := ascending h
  let P := fun n => ∃ j, n=f j
  have hp : Frequent P := fun j => ⟨f j,(hf j).1,j,rfl⟩
  have hs : ∀ n, P n → Cap (snap s n) k := by
    rintro _ ⟨j,rfl⟩
    have ha : Cap (run s (f j)) k := (hf j).2.starts (Nat.succ_pos _)
    exact ha.rotate
  obtain ⟨c,hc⟩ := refine_patch (k+1) _ hp hs [] List.nodup_nil (by simp) (by simp)
  refine ⟨c,?_⟩
  intro N
  obtain ⟨T,ht⟩ := escape f N
  refine ⟨T,?_⟩
  intro n hn hg
  obtain ⟨j,rfl⟩ := hc _ hg
  exact (hf j).2.truncate (Nat.le_trans (ht j hn) (Nat.le_succ _))

theorem choose (h : ¬ZeroDensity (low s k)) : ∃ (c : Patch s k) (H : Nat), Dense c H 0 := by
  obtain ⟨H,hh⟩ := excess h
  obtain ⟨c,hc⟩ := select hh
  exact ⟨c,H,hc⟩

end LangtonsAnt.Bilateral.Active.Surplus

/-!
# A lower bound on active counts throughout the selected future

At fixed lag j, normalize again afresh. All currently active marks
of the limiting core at j are witnessed by one finite read prefix.
For late selected snapshots, the same normalized marks are active
at lag j there, plus at least one site outside their entire square.
There is no need to identify the far site between different lags.
-/
namespace LangtonsAnt.Bilateral.Active.Density
open Trim Debit Focus Compact Roster Surplus Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

theorem later_stock (c : Patch s k) (j : Nat) : Supply (snap c.core j) := by
  obtain ⟨ys,hy⟩ := (Supply.of_finite c.finite).later j
  have hc : Cap (run c.core j) ys.length := capped ⟨ys,hy,rfl⟩
  exact hc.rotate.supply

theorem witness (c : Patch s k) (j : Nat) :
    ∃ T, ∀ n, T≤n → c.sel n →
      ∀ p, Used (snap c.core j) p → Used (snap s (n+j)) p := by
  obtain ⟨N,hN⟩ := deadline (later_stock c j)
  obtain ⟨T,hT⟩ := c.continuity (j+N)
  refine ⟨T,?_⟩
  intro n hn hs
  have hp : (snap c.core j).pos=(snap s (n+j)).pos :=
    (north_zero _).1.trans (north_zero _).1.symm
  have hd : (snap c.core j).dir=(snap s (n+j)).dir :=
    (north_zero _).2.trans (north_zero _).2.symm
  have hh : ∀ i, i<N → readColor (snap c.core j) i=readColor (snap s (n+j)) i := by
    intro i hi
    rw [snap_read,snap_read,Nat.add_assoc]
    exact (hT n hn hs _ (by omega)).symm
  exact fun p => prefix_active (p:=p) hp hd hh hN

theorem plus (c : Patch s k) (h : ¬Moves s) (j : Nat) (hx : Stock (snap c.core j) xs) :
    ∃ T, ∀ n, T≤n → c.sel n →
      ∃ q, q ∉ xs ∧ ∀ p ∈ q::xs, Used (snap s (n+j)) p := by
  obtain ⟨R,hR⟩ := enclosed xs
  obtain ⟨T,hT⟩ := witness c j
  obtain ⟨U,hU⟩ := far h R
  refine ⟨T+U,?_⟩
  intro n hn hs
  obtain ⟨q,hq,hh⟩ := hU (n+j) (by omega)
  refine ⟨q,fun he => hh (hR _ he),?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|he
  · exact hq
  · exact hT n (by omega) hs p ((hx.mem p).mp he)

theorem one_less (c : Patch s k) (h : ¬Moves s) (j m : Nat) :
    ∃ T, ∀ n, T≤n → c.sel n → low s (m+1) (n+j) → low c.core m j := by
  obtain ⟨xs,hx⟩ := later_stock c j
  obtain ⟨T,hT⟩ := plus c h j hx
  refine ⟨T,?_⟩
  intro n hn hs hg
  obtain ⟨q,hq,hh⟩ := hT n hn hs
  have hc : Cap (snap s (n+j)) (m+1) := Cap.rotate hg
  have hl := extent hc (List.nodup_cons.mpr ⟨hq,hx.clean⟩) hh
  rw [List.length_cons] at hl
  apply Cap.unrotate
  exact ⟨xs,by omega,fun p => (hx.mem p).mpr⟩

theorem uniform (c : Patch s k) (h : ¬Moves s) (N m : Nat) :
    ∃ T, ∀ n, T≤n → c.sel n →
      ∀ j, j<N → low s (m+1) (n+j) → low c.core m j := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ _ hj => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := one_less c h N m
    refine ⟨T+U,?_⟩
    intro n hn hs j hj
    by_cases he : j=N
    · subst j
      exact hU n (by omega) hs
    · exact hT n (by omega) hs j (by omega)

end LangtonsAnt.Bilateral.Active.Density

/-!
# Project arbitrarily long dense prefixes to one literal finite board
-/
namespace LangtonsAnt.Bilateral.Active.Density
open Trim Debit Focus Compact Roster Surplus Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {R H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

theorem rebase (he : Sampled P b l events)
    (h : ∀ j, j<l → P (b+j) → Q j) :
    ∃ xs, Sampled Q 0 l xs ∧ xs.length=events.length := by
  refine ⟨events.map (fun i => i-b),⟨?_,?_⟩,List.length_map _⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ he.1
    intro i j hi hj hne heq
    have h₀ := (he.2 _ hi).1
    have h₁ := (he.2 _ hj).1
    change i-b=j-b at heq
    exact hne (by omega)
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hb,hn,hp⟩ := he.2 _ hu
    exact ⟨Nat.zero_le _,by omega,h (u-b) (by omega) (by rwa [Nat.add_sub_of_le hb])⟩

theorem projects (h : ¬Moves s) {c : Patch s (m+1)} (hc : Dense c H R) :
    ∀ N, Good (low c.core m) H R 0 N := by
  intro N
  obtain ⟨T,hT⟩ := hc N
  obtain ⟨U,hU⟩ := uniform c h N m
  obtain ⟨n,hn,hs⟩ := c.often (T+U)
  intro l hl hm
  obtain ⟨es,he,hh⟩ := hT n (by omega) hs l hl hm
  have ht : ∀ j, j<l → low s (m+1) (n+j) → low c.core m j :=
    fun j hj => hU n (by omega) hs j (by omega)
  obtain ⟨ys,hy,hz⟩ := rebase he ht
  exact ⟨ys,hy,by rwa [hz]⟩

theorem drops (h : ¬Moves s) (hp : ¬ZeroDensity (low s (m+1))) :
    ∃ (c : Patch s (m+1)) (H : Nat), c.marks.length≤m ∧ FiniteSupport c.core.board ∧
      Dense c H 0 ∧ (∀ N, Good (low c.core m) H 0 0 N) ∧ ¬ZeroDensity (low c.core m) := by
  obtain ⟨c,H,hc⟩ := Surplus.choose hp
  have hh := projects h hc
  exact ⟨c,H,Nat.le_of_lt_succ (c.drop h),c.finite,hc,hh,Good.present hh⟩

end LangtonsAnt.Bilateral.Active.Density

/-!
# Descend until an immediate translation is forced

Every descent uses a fixed finite lower cap on the new literal
source. At the last step take a low snapshot on a translating tail,
normalize the pose, and delete all never-used ink. The conclusion
does not identify this translation with the standard one.
-/
namespace LangtonsAnt.Bilateral.Active.Density
open Trim Debit Focus Compact Roster Surplus Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

open Oblique.Clock

def Example (k : Nat) :=
  ∃ (r : State) (xs : List Point), r.pos=(0,0) ∧ r.dir=.north ∧
    FiniteSupport r.board ∧ Saturated r ∧ Stock r xs ∧ xs.length≤k ∧ Translates r 0

theorem Example.weaken (h : Example k) (hm : k≤m) : Example m := by
  obtain ⟨r,xs,hp,hd,hf,hs,hx,hl,ht⟩ := h
  exact ⟨r,xs,hp,hd,hf,hs,hx,Nat.le_trans hl hm,ht⟩

theorem realize (h : Moves s) (hp : ¬ZeroDensity (low s k)) : Example k := by
  have ho : Frequent (low s k) :=
    Classical.byContradiction (fun hh => hp (isolated (Spacing.finite_gap hh)).zero)
  obtain ⟨t,P,v,hP,_,hh⟩ := h
  obtain ⟨n,hn,hc⟩ := ho t
  have hg : Cap (snap s n) k := Cap.rotate hc
  obtain ⟨xs,hx⟩ := hg.supply
  have hl := extent hg hx.clean (fun p => (hx.mem p).mp)
  refine ⟨replace (snap s n) xs,xs,(north_zero _).1,(north_zero _).2,
    hx.finite,hx.saturated,hx.kept,hl,?_⟩
  have hu : Reads s t P := reads_iff.mpr ⟨v,hh⟩
  have hr : Reads (replace (snap s n) xs) 0 P := by
    intro j _
    rw [← hx.path.read,← hx.path.read,snap_read,snap_read,← Nat.add_assoc]
    exact hu (n+j) (by omega)
  obtain ⟨w,hw⟩ := hr.highway
  exact ⟨P,w,hP,hw.drift_ne_zero hP,hw⟩

theorem descend (hp : ¬ZeroDensity (low s k)) : Example k := by
  induction k generalizing s with
  | zero =>
    by_cases hm : Moves s
    · exact realize hm hp
    · obtain ⟨c,_,_⟩ := Surplus.choose hp
      exact False.elim (Nat.not_lt_zero _ (c.drop hm))
  | succ k ih =>
    by_cases hm : Moves s
    · exact realize hm hp
    · obtain ⟨_,_,_,_,_,_,hh⟩ := drops hm hp
      exact (ih hh).weaken (Nat.le_succ _)

theorem strict (h : ¬Moves s) (hp : ¬ZeroDensity (low s (m+1))) : Example m := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := drops h hp
  exact descend hh

theorem obstruction (h : ¬Moves s) (he : ¬Example m) : ZeroDensity (low s (m+1)) :=
  Classical.byContradiction (fun hp => he (strict h hp))

theorem all (he : ¬Example m) (s : State) : ZeroDensity (low s m) :=
  Classical.byContradiction (fun hp => he (descend hp))

end LangtonsAnt.Bilateral.Active.Density

/-!
# The translating alternative realizes positive density

Any immediate example returns to the same cap at every full period.
This gives the exact existence criterion over arbitrary sources.
-/
namespace LangtonsAnt.Bilateral.Active.Density
open Trim Debit Focus Compact Roster Surplus Onset Onset.Cost

variable {s r : State} {p q : Point} {xs : List Point}
  {H T N b i j k n l m : Nat} {events : List Nat} {P Q : Nat → Prop}

variable {t D : Nat} {v : Point}

theorem after (h : HighwayFrom s 0 D v) (hc : Cap s k) : Cap (run s D) k := by
  obtain ⟨ys,hy,hb⟩ := hc
  refine ⟨ys.map (fun p => addPoint p v),by rwa [List.length_map],?_⟩
  intro p hp
  let q := subPoint p v
  have he : addPoint q v=p := by apply Prod.ext <;> simp [addPoint,q,subPoint]
  apply List.mem_map.mpr
  refine ⟨q,hb q ((moves h q).mp ?_),he⟩
  rwa [he]

theorem repeats (h : HighwayFrom s t D v) (hc : low s k t) (i : Nat) :
    low s k (t+i*D) := by
  induction i with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using hc
  | succ i ih =>
    unfold low
    rw [Nat.succ_mul,← Nat.add_assoc,run_add s (t+i*D)]
    exact after (suffix h (by omega)) ih

theorem positive (h : Translates s t) (hc : low s k t) : ¬ZeroDensity (low s k) := by
  obtain ⟨D,v,hD,_,hh⟩ := h
  intro hz
  obtain ⟨L,hL⟩ := hz (D+1)
  let N := L+1
  let f := fun i => t+i*D
  have hl : L≤N*D := by
    have hx := Nat.mul_le_mul_left N hD
    rw [Nat.mul_one] at hx
    unfold N at *
    omega
  have he : Sampled (low s k) t (N*D) ((List.range N).map f) := by
    constructor
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      intro i j hne he
      exact hne (Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel he))
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right (List.mem_range.mp hj) hD) _,repeats hh hc j⟩
  have ha := hL _ _ _ hl he
  rw [List.length_map,List.length_range,Nat.succ_mul,Nat.mul_comm D N] at ha
  unfold N at ha
  omega

theorem exact_criterion (m : Nat) :
    (∃ s, ¬ZeroDensity (low s m)) ↔ Example m := by
  constructor
  · rintro ⟨s,h⟩
    exact descend h
  · rintro ⟨r,xs,_,_,_,_,hx,hl,ht⟩
    have hc : Cap r m := ⟨xs,hl,fun p => (hx.mem p).mpr⟩
    exact ⟨r,positive ht hc⟩

theorem criterion (he : ¬Example m) (s : State) :
    ¬ZeroDensity (low s (m+1)) ↔ ∃ t, Translates s t ∧ low s (m+1) t := by
  constructor
  · intro hp
    have hh : Moves s := Classical.byContradiction (fun hn => he (strict hn hp))
    have ho : Frequent (low s (m+1)) :=
      Classical.byContradiction (fun hh => hp (isolated (Spacing.finite_gap hh)).zero)
    obtain ⟨t,D,v,hd,hv,hg⟩ := hh
    obtain ⟨n,hn,hc⟩ := ho t
    exact ⟨n,⟨D,v,hd,hv,fun i hi => hg i (Nat.le_trans hn hi)⟩,hc⟩
  · rintro ⟨t,ht,hc⟩
    exact positive ht hc

end LangtonsAnt.Bilateral.Active.Density
