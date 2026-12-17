import ActiveUniform

/-!
# Whole-period prices on normalized immediate examples

A period need not be primitive. The first phase is required to
meet the cap. All marked sites of a test example must be used.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

def Model (s : State) (k : Nat) :=
  ∃ xs, s.pos=(0,0) ∧ s.dir=.north ∧ FiniteSupport s.board ∧
    Saturated s ∧ Stock s xs ∧ xs.length≤k

def Limit (k B D : Nat) :=
  ∀ s, Model s k → ∀ P v, 0<P → HighwayFrom s 0 P v →
    ∀ es, Sampled (low s k) 0 P es → D*es.length≤B*P

def Limited (k B D N : Nat) :=
  ∀ s, Model s k → ∀ P v, 0<P → P≤N → HighwayFrom s 0 P v →
    ∀ es, Sampled (low s k) 0 P es → D*es.length≤B*P

theorem Limit.limited (h : Limit k B D) (N : Nat) : Limited k B D N :=
  fun s hs P v hp _ => h s hs P v hp

theorem Model.cap (h : Model s k) : Cap s k := by
  obtain ⟨xs,_,_,_,_,hx,hl⟩ := h
  exact ⟨xs,hl,fun p => (hx.mem p).mpr⟩

theorem normalize (hc : Cap s k) : ∃ r, Model r k ∧ readColor s=readColor r := by
  obtain ⟨xs,hx⟩ := hc.rotate.supply
  have hl := extent hc.rotate hx.clean (fun p => (hx.mem p).mp)
  exact ⟨replace (north s) xs,⟨xs,(north_zero s).1,(north_zero s).2,hx.finite,hx.saturated,
    hx.kept,hl⟩,Labels.tape hx.path⟩

theorem period (h : HighwayFrom s 0 P v) (he : readColor s=readColor r) :
    ∃ w, HighwayFrom r 0 P w := by
  have hr : Reads r 0 P := by
    intro n hn
    rw [← he]
    exact h.reads_periodic hn
  exact hr.highway

theorem Limited.actual (h : Limited k B D N) (hc : Cap s k) (hp : 0<P) (hn : P≤N)
    (hg : HighwayFrom s 0 P v) (he : Sampled (low s k) 0 P es) :
    D*es.length≤B*P := by
  obtain ⟨r,hr,hh⟩ := normalize hc
  obtain ⟨w,hw⟩ := period hg hh
  apply h r hr P w hp hn hw es
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨ha,hb,hl⟩ := he.2 i hi
  refine ⟨ha,hb,?_⟩
  apply cap_tape (s:=run s i) _ hl
  funext j
  rw [read_after,read_after,hh]

theorem Limit.lower (h : Limit (k+1) B D) : Limit k B D := by
  intro s hs P v hp hg es he
  have hx : Model s (k+1) := by
    obtain ⟨xs,ha,hb,hc,hd,hx,hl⟩ := hs
    exact ⟨xs,ha,hb,hc,hd,hx,by omega⟩
  apply h s hx P v hp hg es
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨ha,hb,xs,hl,hu⟩ := he.2 i hi
  exact ⟨ha,hb,xs,by omega,hu⟩

theorem Limit.scale (h : Limit k B D) (H : Nat) : Limit k (H*B+1) (H*D) := by
  intro s hs P v hp hg es he
  have hx := Nat.mul_le_mul_left H (h s hs P v hp hg es he)
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at hx
  rw [Nat.succ_mul (H*B) P]
  omega

end LangtonsAnt.Bilateral.Active.Average

/-!
# A bounded suffix pays only one incomplete remainder

At each new block start the cap is still met. The bound D·P
depends explicitly on the period, and is not yet uniform.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem Limited.block (h : Limited k B D N) (hc : low s k i) (hp : 0<P) (hN : P≤N)
    (hg : HighwayFrom s i P v) (he : Sampled (low s k) i P es) :
    D*es.length≤B*P := by
  have hr : ∀ j, j<P → low s k (i+j) → low (run s i) k j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hz⟩ := Density.rebase he hr
  rw [← hz]
  exact h.actual hc hp hN (suffix hg (Nat.le_refl i)) hy

theorem Limited.tail (h : Limited k B D N) (hc : low s k i) (hp : 0<P) (hN : P≤N)
    (hg : HighwayFrom s i P v) (he : Sampled (low s k) i n es) :
    D*es.length≤B*n+D*P := by
  induction n using Nat.strongRecOn generalizing i es with
  | ind n ih =>
    by_cases hn : P≤n
    · obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he hn
      have h₀ := h.block hc hp hN hg hy
      have hc' : low s k (i+P) := by
        unfold low
        rw [run_add]
        exact Density.after (suffix hg (Nat.le_refl _)) hc
      have hg' : HighwayFrom s (i+P) P v := fun j hj => hg j (by omega)
      have h₁ := ih (n-P) (by omega) hc' hg' hz
      have hm : B*(n-P)+B*P=B*n := by
        rw [← Nat.mul_add,Nat.sub_add_cancel hn]
      rw [hl,Nat.mul_add]
      omega
    · have := Nat.mul_le_mul_left D (Nat.le_trans he.size (by omega : n≤P))
      omega

def Small (s : State) (N : Nat) :=
  ∃ P v, 0<P ∧ P≤N ∧ v≠(0,0) ∧ HighwayFrom s 0 P v

def BeforeSmall (s : State) (k N i : Nat) := low s k i ∧ ¬Small (run s i) N

theorem Limited.bounded (h : Limited k B D N) (hc : low s k i)
    (hu : Small (run s i) N) (he : Sampled (low s k) i n es) :
    D*es.length≤B*n+D*N := by
  obtain ⟨P,v,hp,hn,_,hh⟩ := hu
  have hg : HighwayFrom s i P v := by
    intro j hj
    have hx := hh (j-i) (Nat.zero_le _)
    rw [← run_add,← run_add,← Nat.add_assoc,Nat.add_sub_of_le hj] at hx
    exact hx
  exact Nat.le_trans (h.tail hc hp hn hg he) (Nat.add_le_add_left (Nat.mul_le_mul_left D hn) _)

end LangtonsAnt.Bilateral.Active.Average

/-!
# Repeating any one-period sample

Whole-period pricing is necessary even when samples have no
contiguity or order assumptions.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem repeat_sample (hg : HighwayFrom s 0 P v)
    (he : Sampled (low s k) 0 P es) (m : Nat) :
    ∃ ys, Sampled (low s k) 0 (m*P) ys ∧ ys.length=m*es.length := by
  induction m with
  | zero => exact ⟨[],⟨List.nodup_nil,by simp⟩,by simp⟩
  | succ m ih =>
    obtain ⟨ys,hy,hl⟩ := ih
    let zs := es.map (fun i => i+m*P)
    have hz : Sampled (low s k) (m*P) P zs := by
      refine ⟨?_,?_⟩
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ he.1
        intro i j hne heq
        exact hne (Nat.add_right_cancel heq)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      obtain ⟨_,hj',hc⟩ := he.2 j hj
      have hh : HighwayFrom s j P v := fun x _ => hg x (Nat.zero_le _)
      exact ⟨by omega,by omega,Density.repeats hh hc m⟩
    refine ⟨ys++zs,⟨?_,?_⟩,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨hy.1,hz.1,?_⟩
      intro i hi j hj
      have h₀ := (hy.2 _ hi).2.1
      have h₁ := (hz.2 _ hj).1
      omega
    · intro i hi
      rw [Nat.succ_mul]
      rcases List.mem_append.mp hi with hi|hi
      · obtain ⟨hb,hn,hc⟩ := hy.2 _ hi
        exact ⟨hb,by omega,hc⟩
      · obtain ⟨_,hn,hc⟩ := hz.2 _ hi
        exact ⟨Nat.zero_le _,by omega,hc⟩
    · rw [List.length_append,hl,Nat.succ_mul]
      simp only [zs,List.length_map]

end LangtonsAnt.Bilateral.Active.Average

/-!
# Removing the rate slack on a complete period

Use H=P+1 and repeat sufficiently many times; a numerator violation
of one already exceeds the permitted error P.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem squeeze (hm : 0<m)
    (hh : (P+1)*D*(m*n)≤((P+1)*B+1)*(m*P)) : D*n≤B*P := by
  have hx : m*((P+1)*(D*n)) ≤ m*((P+1)*(B*P)+P) := by
    calc
      _ = (P+1)*D*(m*n) := by ac_rfl
      _ ≤ ((P+1)*B+1)*(m*P) := hh
      _ = _ := by
        rw [Nat.succ_mul ((P+1)*B),Nat.mul_add m]
        ac_rfl
  have hy := Nat.le_of_mul_le_mul_left hx hm
  apply Nat.le_of_not_gt
  intro hl
  have hz := Nat.mul_le_mul_left (P+1) hl
  rw [Nat.mul_succ (P+1)] at hz
  omega

theorem necessary (h : Rate (All k) B D) : Limit k B D := by
  intro s _ P v hp hg es he
  obtain ⟨N,hN⟩ := h (P+1)
  obtain ⟨ys,hy,hl⟩ := repeat_sample hg he (N+1)
  have hn : N≤(N+1)*P := by
    have hx := Nat.mul_le_mul_left (N+1) hp
    rw [Nat.mul_one] at hx
    omega
  have hx := hN s 0 _ _ hn hy
  rw [hl] at hx
  exact squeeze (Nat.succ_pos _) hx

end LangtonsAnt.Bilateral.Active.Average

/-!
# Finite labels supply a uniform cutoff only for labelled phases

A complete read tape transports the very same period, though the
physical drift need not be identical in the two pose frames.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem transplant (h : Translates s 0) (he : readColor s=readColor r) :
    Translates r 0 := by
  obtain ⟨P,v,hp,_,hg⟩ := h
  obtain ⟨w,hw⟩ := period hg he
  exact ⟨P,w,hp,hw.drift_ne_zero hp,hw⟩

def Governs (rs : List State) (N : Nat) :=
  ∀ r ∈ rs, Translates r 0 → Small r N

theorem Small.raise (h : Small s N) (hn : N≤m) : Small s m := by
  obtain ⟨P,v,hp,hl,hv,hg⟩ := h
  exact ⟨P,v,hp,Nat.le_trans hl hn,hv,hg⟩

theorem cutoff (rs : List State) : ∃ N, Governs rs N := by
  induction rs with
  | nil => exact ⟨0,by simp [Governs]⟩
  | cons r rs ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases ht : Translates r 0
    · obtain ⟨P,v,hp,hv,hg⟩ := ht
      refine ⟨N+P,?_⟩
      intro s hs hx
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨P,v,hp,by omega,hv,hg⟩
      · exact (hN s hs hx).raise (by omega)
    · refine ⟨N,?_⟩
      intro s hs hx
      rcases List.mem_cons.mp hs with rfl|hs
      · exact False.elim (ht hx)
      · exact hN s hs hx

theorem Governs.periodic (h : Governs rs N) (hm : readColor s ∈ rs.map readColor)
    (ht : Translates s 0) : Small s N := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  obtain ⟨P,v,hp,hn,_,hg⟩ := h r hr (transplant ht he.symm)
  obtain ⟨w,hw⟩ := period hg he
  exact ⟨P,w,hp,hn,hw.drift_ne_zero hp,hw⟩

end LangtonsAnt.Bilateral.Active.Average

/-!
# A lower-cap block bound outside the small-period suffix

The finite tree from ActiveWindow is used on normalized *whole*
tapes. Only exact labels can invoke the cutoff. Partial shadows
supply delayed query witnesses, not an infinite transfer.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem alternatives (k L : Nat) :
    ∃ rs N, ∀ s i, BeforeSmall s (k+1) N i → Named s rs i ∨ Ordinary s k L i := by
  obtain ⟨rs,hr⟩ := Window.tree k L (k+2) [] List.nodup_nil (by simp)
  obtain ⟨N,hN⟩ := cutoff rs
  refine ⟨rs,N,?_⟩
  rintro s i ⟨hc,hb⟩
  have hx : Fits (snap s i) k [] :=
    ⟨(north_zero _).1,(north_zero _).2,Cap.rotate hc,by simp⟩
  rcases hr _ hx with he|⟨r,h⟩
  · have ht : readColor (run s i)=readColor (snap s i) := by
      funext j
      rw [read_after,snap_read]
    rw [← ht] at he
    exact Or.inl ⟨fun hh => hb (hN.periodic he hh),he⟩
  · right
    refine ⟨hc,r,?_⟩
    intro j hj hm
    apply h j hj
    apply cap_tape (s:=run s (i+j)) _ hm
    funext l
    rw [read_after,read_after,snap_read,Nat.add_assoc]

theorem outside (hl : 0<L) (hw : Price k L W) (hp : D*W≤B*L) :
    ∃ N, Affine (fun s => BeforeSmall s (k+1) N) B D := by
  obtain ⟨rs,N,hr⟩ := alternatives k L
  refine ⟨N,D*rs.length+B*(L-1),?_⟩
  intro s b n es he
  obtain ⟨ys,hy,hh⟩ := split_labels he (hr s)
  have hg := Window.blocks hw _ hy (Window.span n hl).1
  have hx := Nat.mul_le_mul_left D (Nat.le_trans hh (Nat.add_le_add_left hg _))
  have hy' := Nat.mul_le_mul_right (windows n L) hp
  have hz := Nat.mul_le_mul_left B (Window.span n hl).2
  rw [Nat.mul_add,← Nat.mul_assoc] at hx
  rw [Nat.mul_assoc B L] at hy'
  rw [Nat.mul_add] at hz
  omega

end LangtonsAnt.Bilateral.Active.Average

/-!
# Split at the first low timestamp with bounded period

The left and right intervals need not be aligned with one another;
the first low bounded-period timestamp itself is included on
the right. The split timestamp need not belong to the input sample.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem merge (h : Limited k B D N) (hx : Affine (fun s => BeforeSmall s k N) B D) :
    Affine (All k) B D := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨C+D*N,?_⟩
  intro s b n es he
  by_cases hp : ∃ i, b≤i ∧ i<b+n ∧ low s k i ∧ Small (run s i) N
  · obtain ⟨i,⟨hb,hn,hc,hs⟩,hm⟩ := exists_first_nat
      (fun i => b≤i ∧ i<b+n ∧ low s k i ∧ Small (run s i) N) hp
    obtain ⟨ys,zs,hy,hz,hl⟩ := split_sample he (by omega : i-b≤n)
    have hu : Sampled (BeforeSmall s k N) b (i-b) ys := by
      refine ⟨hy.1,?_⟩
      intro x hx
      obtain ⟨ha,hg,hx'⟩ := hy.2 _ hx
      exact ⟨ha,hg,hx',fun hs => hm x (by omega) ⟨ha,by omega,hx',hs⟩⟩
    rw [Nat.add_sub_of_le hb] at hz
    have h₀ := hC s b (i-b) ys hu
    have h₁ := h.bounded hc hs hz
    have hh : B*(n-(i-b))+B*(i-b)=B*n := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : i-b≤n)]
    rw [hl,Nat.mul_add]
    omega
  · have hu : Sampled (BeforeSmall s k N) b n es := by
      refine ⟨he.1,?_⟩
      intro i hi
      obtain ⟨ha,hg,hc⟩ := he.2 _ hi
      exact ⟨ha,hg,hc,fun hs => hp ⟨i,ha,hg,hc,hs⟩⟩
    have := hC s b n es hu
    omega

end LangtonsAnt.Bilateral.Active.Average

/-!
# Uniform rate if and only if all whole-period prices hold

The existential short-period cutoff comes after the choice
of lower-cap block size and therefore after the slack index H.
-/
namespace LangtonsAnt.Bilateral.Active.Average
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform

variable {s r : State} {v w : Point} {xs : List Point} {rs : List State}
  {P k b i j l m n H N L W B D : Nat} {es : List Nat}

theorem step (h : Limit (k+1) B D) (hr : Rate (All k) B D) :
    ∀ H, Affine (All (k+1)) (H*B+1) (H*D) := by
  intro H
  by_cases he : H*D=0
  · exact ⟨0,fun _ _ _ _ _ => by rw [he,Nat.zero_mul];exact Nat.zero_le _⟩
  have hd := Nat.pos_of_ne_zero he
  obtain ⟨N,hN⟩ := hr H
  let W := ((H*B+1)*(N+1))/(H*D)
  have hw : Price k (N+1) W := by
    intro r es hs
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm es.length]
    exact hN r 0 (N+1) es (Nat.le_succ _) hs
  obtain ⟨M,hM⟩ := outside (B:=H*B+1) (D:=H*D)
    (Nat.succ_pos N) hw (Nat.mul_div_le _ _)
  exact merge ((h.scale H).limited M) hM

theorem zero (B D : Nat) : Rate (All 0) B D := by
  have hn : ¬Density.Example 0 := by
    rintro ⟨s,xs,_,_,_,_,hx,hl,ht⟩
    exact Singleton.needed ht ⟨xs,hl,fun p => (hx.mem p).mpr⟩
  intro H
  obtain ⟨N,hN⟩ := (Uniform.exact_criterion 0).mpr hn (H*D)
  refine ⟨N,?_⟩
  intro s b n es hl he
  have := hN s b n es hl he
  rw [Nat.succ_mul (H*B) n]
  omega

theorem sufficient (h : Limit k B D) : Rate (All k) B D := by
  induction k with
  | zero => exact zero B D
  | succ k ih => exact absorb (step h (ih h.lower))

theorem iff_price (k B D : Nat) : Rate (All k) B D ↔ Limit k B D :=
  ⟨necessary,sufficient⟩

theorem witness (h : ¬Rate (All k) B D) :
    ∃ s, Model s k ∧ ∃ P v, 0<P ∧ v≠(0,0) ∧ HighwayFrom s 0 P v ∧
      ∃ es, Sampled (low s k) 0 P es ∧ B*P<D*es.length := by
  apply Classical.byContradiction
  intro hx
  apply h
  apply sufficient
  intro s hs P v hp hg es he
  exact Nat.le_of_not_gt (fun hl => hx ⟨s,hs,P,v,hp,hg.drift_ne_zero hp,hg,es,he,hl⟩)

end LangtonsAnt.Bilateral.Active.Average
