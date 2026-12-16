import BilateralTrim
import SingleFlipReduction

/-!
# Future-active ink, always including the current departure

Stock s xs lists exactly the currently black sites that are queried
at some nonnegative time. It does not include sites queried only in
the past, and does include the current head whenever it is black.
-/
namespace LangtonsAnt.Bilateral.Debit
open TimeReversal Trim

variable {s r : State} {p q : Point} {i k n m a b : Nat} {xs ys : List Point}

def Used (s : State) (p : Point) := Scanned s p ∧ s.board p=true

def Saturated (s : State) := ∀ p, s.board p=true → Scanned s p

structure Stock (s : State) (xs : List Point) : Prop where
  clean : xs.Nodup
  mem : ∀ p, p ∈ xs ↔ Used s p

def Has (s : State) (m : Nat) := ∃ xs, Stock s xs ∧ xs.length=m

theorem listed (P : Point → Prop) (l : List Point) :
    ∃ xs : List Point, xs.Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ l ∧ P p := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons p l ih =>
    obtain ⟨xs,hn,hi⟩ := ih
    by_cases e : P p ∧ p ∉ xs
    · refine ⟨p::xs,List.nodup_cons.mpr ⟨e.2,hn⟩,?_⟩
      intro q
      by_cases he : q=p
      · subst q
        simp [e.1]
      · simp [he,hi q]
    · refine ⟨xs,hn,?_⟩
      intro q
      by_cases he : q=p
      · subst q
        exact ⟨fun h => ⟨by simp,((hi p).mp h).2⟩,
          fun h => Classical.byContradiction (fun hh => e ⟨h.2,hh⟩)⟩
      · simp [he,hi q]

theorem exists_stock (hf : FiniteSupport s.board) : ∃ xs, Stock s xs := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨xs,hn,hi⟩ := listed (Used s) l
  refine ⟨xs,hn,?_⟩
  intro p
  rw [hi]
  exact ⟨And.right,fun hp => ⟨hl p hp.2,hp⟩⟩

theorem Stock.le (h : Stock s xs) (hcover : ∀ p, Used s p → p ∈ ys) :
    xs.length≤ys.length :=
  h.clean.length_le_of_subset (fun p hp => hcover p ((h.mem p).mp hp))

theorem Stock.same_length (h : Stock s xs) (g : Stock s ys) : xs.length=ys.length :=
  Nat.le_antisymm (h.le (fun _ => (g.mem _).mpr)) (g.le (fun _ => (h.mem _).mpr))

theorem Has.unique (h : Has s m) (g : Has s n) : m=n := by
  obtain ⟨_,hx,rfl⟩ := h
  obtain ⟨_,hy,rfl⟩ := g
  exact hx.same_length hy

theorem Stock.head (h : Stock s xs) : s.pos ∈ xs ↔ s.board s.pos=true :=
  (h.mem s.pos).trans ⟨And.right,fun hp => ⟨current s,hp⟩⟩

theorem returning_iff (s : State) (k : Nat) :
    Scanned (step (run s k)) (run s k).pos ↔
    ∃ j, k<j ∧ (run s j).pos=(run s k).pos := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨k+(i+1),by omega,by rwa [run_add,← after_one]⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j-k-1,by rwa [after_one,← run_add,show k+(j-k-1+1)=j by omega]⟩

end LangtonsAnt.Bilateral.Debit

/-!
# Discarding all sites not read by the future

A finite cover of the currently active black sites suffices to
construct an exact future replacement. In particular this can
be applied independently at every suffix, not just at time zero.
-/
namespace LangtonsAnt.Bilateral.Debit
open TimeReversal Trim

variable {s r : State} {p q : Point} {i k n m a b : Nat} {xs ys : List Point}

structure Follows (s r : State) : Prop where
  pos : s.pos=r.pos
  dir : s.dir=r.dir
  ink : ∀ p, Scanned s p → s.board p=r.board p

theorem Follows.next (h : Follows s r) : Follows (step s) (step r) := by
  have he : s.board s.pos=r.board r.pos := by
    rw [h.ink _ (current s),h.pos]
  refine ⟨?_,?_,?_⟩
  · change move s.pos (turn (s.board s.pos) s.dir)=move r.pos (turn (r.board r.pos) r.dir)
    rw [he,h.pos,h.dir]
  · change turn (s.board s.pos) s.dir=turn (r.board r.pos) r.dir
    rw [he,h.dir]
  · intro p hp
    have hc := h.ink p ((scan_next s p).mpr (Or.inr hp))
    change flip s.board s.pos p=flip r.board r.pos p
    simp only [flip,h.pos,hc]

theorem Follows.future (h : Follows s r) (n : Nat) : Follows (run s n) (run r n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

theorem path_iff : Path s r ↔ Follows s r :=
  ⟨fun h => ⟨(h 0).1,(h 0).2,fun _ => h.agree⟩,
    fun h n => ⟨(h.future n).pos,(h.future n).dir⟩⟩

theorem scans (h : Path s r) (p : Point) : Scanned s p ↔ Scanned r p := by
  simp only [Scanned,fun k => (h k).1]

def replace (s : State) (xs : List Point) : State :=
  (FiniteState.mk xs s.pos s.dir).toState

theorem replace_ink (s : State) (xs : List Point) (p : Point) :
    (replace s xs).board p=true ↔ p ∈ xs := decide_eq_true_iff

theorem Stock.path (h : Stock s xs) : Path s (replace s xs) := by
  apply path_iff.mpr
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  apply Bool.eq_iff_iff.mpr
  rw [replace_ink,h.mem]
  exact ⟨fun hb => ⟨hp,hb⟩,And.right⟩

theorem Stock.saturated (h : Stock s xs) : Saturated (replace s xs) := by
  intro p hp
  exact (scans h.path p).mp ((h.mem p).mp ((replace_ink _ _ _).mp hp)).1

theorem Stock.kept (h : Stock s xs) : Stock (replace s xs) xs := by
  refine ⟨h.clean,?_⟩
  intro p
  rw [Used,replace_ink]
  exact ⟨fun hp => ⟨h.saturated p ((replace_ink _ _ _).mpr hp),hp⟩,And.right⟩

theorem Stock.finite (h : Stock s xs) : FiniteSupport (replace s xs).board :=
  ⟨xs,fun p hp => (h.kept.mem p).mpr ⟨h.saturated p hp,hp⟩⟩

theorem Stock.least (h : Stock s xs) (hp : Path s r) (q : Point)
    (hq : (replace s xs).board q=true) : r.board q=true := by
  obtain ⟨hv,hb⟩ := (h.mem q).mp ((replace_ink _ _ _).mp hq)
  exact (hp.agree hv).symm.trans hb

end LangtonsAnt.Bilateral.Debit

/-!
# Exact prefix accounting

Black departures debit one unit. A white departure earns one
unit only if the head will later visit that very site again; the
return need not fall inside the measured prefix.
-/
namespace LangtonsAnt.Bilateral.Debit
open TimeReversal Trim

variable {s r : State} {p q : Point} {i k n m a b : Nat} {xs ys : List Point}

def debit (s : State) : Nat := if s.board s.pos then 1 else 0

noncomputable def credit (s : State) : Nat := by
  classical
  exact if s.board s.pos=false ∧ Scanned (step s) s.pos then 1 else 0

def spent (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => spent s n + debit (run s n)

noncomputable def earned (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => earned s n + credit (run s n)

theorem earns_iff (s : State) (n : Nat) : credit (run s n)=1 ↔
    readColor s n=false ∧ ∃ j, n<j ∧ (run s j).pos=(run s n).pos := by
  classical
  rw [← returning_iff]
  simp [credit,readColor]

theorem unchanged_off (e : p≠s.pos) : Used (step s) p ↔ Used s p := by
  unfold Used
  rw [scan_next s p,or_iff_right (Ne.symm e)]
  change Scanned (step s) p ∧ flip s.board s.pos p=true ↔ _
  rw [flip_other _ e]

theorem Stock.outflow (h : Stock s xs) (hb : s.board s.pos=true) :
    Stock (step s) (xs.erase s.pos) := by
  refine ⟨h.clean.erase _,?_⟩
  intro p
  rw [h.clean.mem_erase_iff,h.mem]
  by_cases e : p=s.pos
  · subst p
    change _ ↔ Scanned (step s) s.pos ∧ flip s.board s.pos s.pos=true
    simp [hb]
  · rw [unchanged_off e,and_iff_right e]

theorem Stock.inflow (h : Stock s xs) (hw : s.board s.pos=false)
    (hr : Scanned (step s) s.pos) : Stock (step s) (s.pos::xs) := by
  have he : s.pos ∉ xs := fun e => Bool.noConfusion (hw.symm.trans (h.head.mp e))
  refine ⟨List.nodup_cons.mpr ⟨he,h.clean⟩,?_⟩
  intro p
  rw [List.mem_cons,h.mem]
  by_cases e : p=s.pos
  · subst p
    change _ ↔ Scanned (step s) s.pos ∧ flip s.board s.pos s.pos=true
    simp [hw,hr]
  · rw [unchanged_off e,or_iff_right e]

theorem Stock.idle (h : Stock s xs) (hw : s.board s.pos=false)
    (hr : ¬Scanned (step s) s.pos) : Stock (step s) xs := by
  refine ⟨h.clean,?_⟩
  intro p
  by_cases e : p=s.pos
  · subst p
    simp [h.head,Used,hw,hr]
  · rw [h.mem,unchanged_off e]

theorem Stock.tick (h : Stock s xs) :
    ∃ ys, Stock (step s) ys ∧ ys.length + debit s=xs.length + credit s := by
  classical
  cases he : s.board s.pos with
  | true =>
    have hh := h.head.mpr he
    refine ⟨_,h.outflow he,?_⟩
    have hx : xs.length>0 := List.length_pos_of_mem hh
    rw [List.length_erase_of_mem hh]
    simp [debit,credit,he] <;> omega
  | false =>
    by_cases hr : Scanned (step s) s.pos
    · exact ⟨_,h.inflow he hr,by simp [debit,credit,he,hr]⟩
    · exact ⟨_,h.idle he hr,by simp [debit,credit,he,hr]⟩

theorem Stock.balance (h : Stock s xs) (n : Nat) :
    ∃ ys, Stock (run s n) ys ∧ ys.length+spent s n=xs.length+earned s n := by
  induction n with
  | zero => exact ⟨xs,h,rfl⟩
  | succ n ih =>
    obtain ⟨_,hs,he⟩ := ih
    obtain ⟨ys,hy,hh⟩ := hs.tick
    refine ⟨ys,hy,?_⟩
    rw [spent,earned]
    omega

end LangtonsAnt.Bilateral.Debit

/-!
# A conditional minimum-active-ink counterexample

The threshold is taken over **all** finite boards and poses,
counting only future-active ink. No failure of eventual
standardness is assumed outside the displayed hypotheses.
-/
namespace LangtonsAnt.Bilateral.Debit
open TimeReversal Trim

variable {s r : State} {p q : Point} {i k n m a b : Nat} {xs ys : List Point}

def Bad (s : State) := FiniteSupport s.board ∧ ¬EventuallyStandard s

def Floor (m : Nat) := ∀ (s : State) (xs : List Point), Bad s → Stock s xs → m≤xs.length

structure Low (s : State) (m : Nat) : Prop where
  bad : Bad s
  floor : Floor m
  has : Has s m

theorem minimum (hc : ¬HighwayConjecture) : ∃ s m, Low s m := by
  let P := fun m => ∃ s : State, Bad s ∧ Has s m
  have hex : ∃ m, P m := by
    apply Classical.byContradiction
    intro hn
    apply hc
    intro s hs
    apply Classical.byContradiction
    intro he
    obtain ⟨xs,h⟩ := exists_stock hs
    exact hn ⟨xs.length,s,⟨hs,he⟩,xs,h,rfl⟩
  obtain ⟨m,⟨s,hb,hx⟩,hm⟩ := exists_first_nat P hex
  refine ⟨s,m,hb,?_,hx⟩
  intro r ys hr hy
  exact Nat.le_of_not_gt (fun hl => hm _ hl ⟨r,hr,ys,hy,rfl⟩)

theorem Bad.later (h : Bad s) (n : Nat) : Bad (run s n) :=
  ⟨finiteSupport_run s h.1 n,fun he => h.2 he.of_run⟩

theorem Low.cost (h : Low s m) (n : Nat) : spent s n≤earned s n := by
  obtain ⟨xs,hx,hm⟩ := h.has
  obtain ⟨ys,hy,he⟩ := hx.balance n
  have hg := h.floor _ _ (h.bad.later n) hy
  omega

theorem Low.at_floor (h : Low s m) (n : Nat) :
    Low (run s n) m ↔ spent s n=earned s n := by
  obtain ⟨xs,hx,hm⟩ := h.has
  obtain ⟨ys,hy,he⟩ := hx.balance n
  constructor
  · intro hr
    have hg := hr.has.unique (show Has (run s n) ys.length from ⟨ys,hy,rfl⟩)
    omega
  · intro hg
    exact ⟨h.bad.later n,h.floor,ys,hy,by omega⟩

theorem Low.white (h : Low s m) : s.board s.pos=false := by
  classical
  have hw := h.cost 1
  cases he : s.board s.pos with
  | false => rfl
  | true => simp [spent,earned,debit,credit,he] at hw

theorem Low.wait (h : Low s m) (hr : ¬Scanned (step s) s.pos) : Low (step s) m := by
  obtain ⟨xs,hx,hm⟩ := h.has
  exact ⟨h.bad.later 1,h.floor,xs,hx.idle h.white hr,hm⟩

theorem Low.erase (h : Low s m) :
    ∃ r, Low r m ∧ Saturated r ∧ Path s r ∧
      (∀ p, r.board p=true ↔ Used s p) := by
  obtain ⟨xs,hx,hm⟩ := h.has
  have hb : Bad (replace s xs) :=
    ⟨hx.finite,fun he => h.bad.2 (hx.path.eventual.mpr he)⟩
  exact ⟨_,⟨hb,h.floor,xs,hx.kept,hm⟩,hx.saturated,hx.path,
    fun p => (replace_ink _ _ _).trans (hx.mem p)⟩

theorem Floor.below (h : Floor m) (hf : ∀ p, s.board p=true → p ∈ xs)
    (hl : xs.length<m) : EventuallyStandard s := by
  have hs : FiniteSupport s.board := ⟨xs,hf⟩
  obtain ⟨ys,hy⟩ := exists_stock hs
  apply Classical.byContradiction
  intro he
  have hx := h s ys ⟨hs,he⟩ hy
  have hh : ys.length≤xs.length := hy.le (fun p hp => hf p hp.2)
  omega

theorem Low.strict (h : Low s m) (hs : Saturated s)
    (hsr : ∀ p, r.board p=true → s.board p=true)
    (hx : ∃ p, s.board p=true ∧ r.board p=false) : EventuallyStandard r := by
  obtain ⟨xs,hh,hm⟩ := h.has
  obtain ⟨p,hp,he⟩ := hx
  have ha : p ∈ xs := (hh.mem _).mpr ⟨hs p hp,hp⟩
  apply h.floor.below (xs:=xs.erase p)
  · intro q hq
    have hb := hsr q hq
    have hn : q≠p := fun e => by subst q;rw [he] at hq;contradiction
    exact (List.mem_erase_of_ne hn).mpr ((hh.mem q).mpr ⟨hs q hb,hb⟩)
  · rw [List.length_erase_of_mem ha]
    have := List.length_pos_of_mem ha
    omega

end LangtonsAnt.Bilateral.Debit

/-!
# Choosing a repeatedly queried white head

This means **one** strictly later visit to the initial site,
not infinitely many visits. At most two moves are needed while
keeping the same minimum. The subsequent erasure keeps the full
future pose path, not the earlier history.
-/
namespace LangtonsAnt.Bilateral.Debit
open TimeReversal Trim

variable {s r : State} {p q : Point} {i k n m a b : Nat} {xs ys : List Point}

def Returns (s : State) := ∃ n, 0<n ∧ (run s n).pos=s.pos

theorem returns_iff (s : State) : Returns s ↔ Scanned (step s) s.pos :=
  (returning_iff s 0).symm

theorem white_step (h : s.board s.pos=false) :
    (step s).pos=move s.pos s.dir.right ∧ (step s).dir=s.dir.right := by
  simp [step,h,turn]

theorem square (h₀ : s.board s.pos=false)
    (h₁ : (step s).board (step s).pos=false)
    (h₂ : (step (step s)).board (step (step s)).pos=false)
    (h₃ : (step (step (step s))).board (step (step (step s))).pos=false) :
    (step (step (step (step s)))).pos=s.pos := by
  rw [(white_step h₃).1,(white_step h₂).1,(white_step h₂).2,
    (white_step h₁).1,(white_step h₁).2,(white_step h₀).1,(white_step h₀).2]
  cases s.dir <;> apply Prod.ext <;> simp only [Direction.right,move] <;> omega

theorem Low.select (h : Low s m) : ∃ k, k≤2 ∧ Low (run s k) m ∧ Returns (run s k) := by
  by_cases e₀ : Scanned (step s) s.pos
  · exact ⟨0,by decide,h,(returns_iff _).mpr e₀⟩
  have h₁ := h.wait e₀
  by_cases e₁ : Scanned (step (step s)) (step s).pos
  · exact ⟨1,by decide,h₁,(returns_iff _).mpr e₁⟩
  have h₂ := h₁.wait e₁
  by_cases e₂ : Scanned (step (step (step s))) (step (step s)).pos
  · exact ⟨2,by decide,h₂,(returns_iff _).mpr e₂⟩
  have h₃ := h₂.wait e₂
  exact False.elim (e₀ ⟨3,square h.white h₁.white h₂.white h₃.white⟩)

theorem Low.choose (h : Low s m) :
    ∃ k r, k≤2 ∧ Low (run s k) m ∧ Low r m ∧ Saturated r ∧
      Returns r ∧ Path (run s k) r ∧ (∀ p, r.board p=true ↔ Used (run s k) p) := by
  obtain ⟨k,hk,hg,j,hj,he⟩ := h.select
  obtain ⟨r,hr,hs,hp,hx⟩ := hg.erase
  refine ⟨k,r,hk,hg,hr,hs,⟨j,hj,?_⟩,hp,hx⟩
  exact (hp j).1.symm.trans (he.trans (hp 0).1)

end LangtonsAnt.Bilateral.Debit

/-!
# A minimum-view reduction of the finite-board conjecture

This is a necessary profile for a smallest failure, not an
existence assertion. The pressure in earlier intervals uses
ordinary time, not the head-flipped reverse color convention.
-/
namespace LangtonsAnt.Bilateral.Debit
open TimeReversal Trim

variable {s r : State} {p q : Point} {i k n m a b : Nat} {xs ys : List Point}

theorem finite_back (h : FiniteSupport (run r n).board) : FiniteSupport r.board := by
  have hf := finiteSupport_run (reverseC (run r n)) (reverseC_finiteSupport h) n
  rw [reverse_after] at hf
  have hg := reverseC_finiteSupport hf
  rwa [reverseC_involutive] at hg

theorem Low.past (h : Low s m) (he : run r n=s) : earned r n≤spent r n := by
  have hf := finite_back (r:=r) (n:=n) (by rw [he];exact h.bad.1)
  have hb : Bad r := ⟨hf,fun g => h.bad.2 (by rw [← he];exact g.run n)⟩
  obtain ⟨xs,hx⟩ := exists_stock hf
  have hl := h.floor r xs hb hx
  obtain ⟨ys,hy,hh⟩ := hx.balance n
  rw [he] at hy
  have hm := h.has.unique (show Has s ys.length from ⟨ys,hy,rfl⟩)
  omega

theorem Low.rear (h : Low s m) (hs : Saturated s) :
    s.board (Onset.before s).pos=false := by
  cases he : s.board (Onset.before s).pos with
  | false => rfl
  | true =>
    have hx : EventuallyStandard (Onset.before s) := by
      apply h.strict hs
      · intro p hp
        change flip s.board (Onset.before s).pos p=true at hp
        by_cases e : p=(Onset.before s).pos
        · exact e.symm ▸ he
        · rwa [flip_other _ e] at hp
      · refine ⟨_,he,?_⟩
        change flip s.board (Onset.before s).pos (Onset.before s).pos=false
        rw [flip_same,he] <;> rfl
    have hb := hx.run 1
    rw [run_succ,run_zero,Onset.undo] at hb
    exact False.elim (h.bad.2 hb)

theorem Low.positive (h : Low s m) : 0<m := by
  obtain ⟨xs,hx,hm⟩ := h.has
  by_cases e : m=0
  · have hnil := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
    subst xs
    apply False.elim
    apply h.bad.2
    apply hx.path.eventual.mpr
    have hw : replace s []=whiteAt s.pos s.dir := by
      simp [replace,FiniteState.toState,whiteAt]
    rw [hw]
    refine ⟨_,_,?_,whiteAt_standard _ _⟩
    exact diagonal_rotated_southwest _
  · omega

def Below (m : Nat) := ∀ (r : State) (xs : List Point),
    Stock r xs → xs.length<m → EventuallyStandard r

theorem Floor.smaller (h : Floor m) : Below m := by
  intro r xs hx he
  apply hx.path.eventual.mpr
  exact h.below (fun _ hp => (replace_ink _ _ _).mp hp) he

structure Profile (s : State) (m : Nat) : Prop where
  finite : FiniteSupport s.board
  amount : Has s m
  positive : 0<m
  saturated : Saturated s
  white : s.board s.pos=false
  behind : s.board (Onset.before s).pos=false
  again : Returns s
  future : ∀ n, spent s n≤earned s n
  past : ∀ (r : State) (n : Nat), run r n=s → earned r n≤spent r n
  below : Below m
  deleted : ∀ r : State, (∀ p, r.board p=true → s.board p=true) →
    (∃ p, s.board p=true ∧ r.board p=false) → EventuallyStandard r

theorem Low.profile (h : Low s m) (hs : Saturated s) (hr : Returns s) : Profile s m :=
  ⟨h.bad.1,h.has,h.positive,hs,h.white,h.rear hs,hr,h.cost,fun _ _ => h.past,
    h.floor.smaller,fun _ => h.strict hs⟩

theorem reduction (hc : ¬HighwayConjecture) :
    ∃ s m, Profile s m ∧ ¬EventuallyStandard s := by
  obtain ⟨s,m,h⟩ := minimum hc
  obtain ⟨_,r,_,_,hr,hs,hv,_⟩ := h.choose
  exact ⟨r,m,hr.profile hs hv,hr.bad.2⟩

theorem conjecture_iff :
    HighwayConjecture ↔ ∀ s m, Profile s m → EventuallyStandard s := by
  constructor
  · exact fun h s _ g => h s g.finite
  · intro h
    apply Classical.byContradiction
    intro hc
    obtain ⟨s,m,hp,he⟩ := reduction hc
    exact he (h s m hp)

end LangtonsAnt.Bilateral.Debit
