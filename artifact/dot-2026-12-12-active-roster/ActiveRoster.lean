import ActiveSpacing

/-!
# Uniform inverse-density estimates on arbitrary temporal samples

The samples need not contain every hit or be listed in time order.
No threshold for eventual absence is intended.
-/
namespace LangtonsAnt.Bilateral.Active.Roster
open Trim Debit Focus Compact Exception Sweep Spacing Onset Onset.Cost

variable {s : State} {p q x : Point}
  {a b i j k l m n t u v D R T : Nat} {xs ys : List Point}
  {P Q : Nat → Prop} {events : List Nat}

def Sampled (P : Nat → Prop) (b n : Nat) (events : List Nat) :=
  events.Nodup ∧ ∀ i ∈ events, b≤i ∧ i<b+n ∧ P i

def Rare (P : Nat → Prop) :=
  ∀ H : Nat, ∃ C : Nat, ∀ b n events, Sampled P b n events → H*events.length≤n+C

def ZeroDensity (P : Nat → Prop) :=
  ∀ H : Nat, ∃ L : Nat, ∀ b n events, L≤n → Sampled P b n events → H*events.length≤n

theorem Rare.zero (h : Rare P) : ZeroDensity P := by
  intro H
  obtain ⟨C,hc⟩ := h (2*H)
  refine ⟨C,?_⟩
  intro b n es hn he
  have hh := hc b n es he
  rw [Nat.mul_assoc] at hh
  omega

theorem Sampled.size (h : Sampled P b n events) : events.length≤n := by
  have hs : events ⊆ List.range' b n := by
    intro i hi
    obtain ⟨hb,hn,_⟩ := h.2 _ hi
    exact List.mem_range'_1.mpr ⟨hb,hn⟩
  simpa only [List.length_range'] using h.1.length_le_of_subset hs

theorem ZeroDensity.rare (h : ZeroDensity P) : Rare P := by
  intro H
  obtain ⟨L,hL⟩ := h H
  refine ⟨H*L,?_⟩
  intro b n es he
  by_cases hn : L≤n
  · exact Nat.le_trans (hL _ _ _ hn he) (Nat.le_add_right _ _)
  · have hh := Nat.mul_le_mul_left H (Nat.le_trans he.size (by omega : n≤L))
    omega

theorem Rare.mono (h : Rare Q) (hsub : ∀ i, P i → Q i) : Rare P := by
  intro H
  obtain ⟨C,hc⟩ := h H
  refine ⟨C,?_⟩
  intro b n es he
  apply hc b n es
  refine ⟨he.1,?_⟩
  intro i hi
  obtain ⟨hb,hn,hp⟩ := he.2 i hi
  exact ⟨hb,hn,hsub i hp⟩

theorem Rare.join (h : Rare P) (g : Rare Q) : Rare (fun i => P i ∨ Q i) := by
  classical
  intro H
  obtain ⟨A,hA⟩ := h (2*H)
  obtain ⟨B,hB⟩ := g (2*H)
  refine ⟨A+B,?_⟩
  intro b n es he
  let test := fun i => decide (P i)
  have hp : Sampled P b n (es.filter test) := by
    refine ⟨he.1.filter _,?_⟩
    intro i hi
    obtain ⟨hh,hp⟩ := List.mem_filter.mp hi
    obtain ⟨hb,hn,_⟩ := he.2 i hh
    exact ⟨hb,hn,of_decide_eq_true hp⟩
  have hq : Sampled Q b n (es.filter (fun i => ¬test i)) := by
    refine ⟨he.1.filter _,?_⟩
    intro i hi
    obtain ⟨hh,hp⟩ := List.mem_filter.mp hi
    obtain ⟨hb,hn,hj⟩ := he.2 i hh
    have hf : ¬P i := by simpa [test] using hp
    exact ⟨hb,hn,hj.resolve_left hf⟩
  have ha := hA _ _ _ hp
  have hc := hB _ _ _ hq
  have hl := List.length_eq_countP_add_countP test (l:=es)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at hl
  rw [Nat.mul_assoc] at ha hc
  rw [hl,Nat.mul_add]
  omega

theorem isolated (h : Isolated P) : Rare P := by
  intro H
  let D := H+1
  have hd : 0<D := Nat.succ_pos _
  obtain ⟨T,ht⟩ := h D
  refine ⟨D*(T+1),?_⟩
  intro b n es he
  let tag := fun i => if i<T then i else T+(i-b)/D
  have strict (i j : Nat) (hi : i ∈ es) (hj : j ∈ es) (hlt : i<j) :
      tag i<tag j := by
    obtain ⟨hb,_,hp⟩ := he.2 _ hi
    obtain ⟨_,_,hq⟩ := he.2 _ hj
    unfold tag
    by_cases hh : i<T
    · rw [ite_eq_left hh]
      split
      · exact hlt
      · exact Nat.lt_of_lt_of_le hh (Nat.le_add_right _ _)
    · have hg := ht i j (by omega) hlt hp hq
      rw [ite_eq_right hh,ite_eq_right (by omega : ¬j<T)]
      have hx := Nat.div_le_div_right (c:=D) (by omega : i-b+D≤j-b)
      rw [Nat.add_div_right _ hd] at hx
      omega
  have hu : (es.map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ he.1
    intro i j hi hj hne hEq
    by_cases hlt : i<j
    · exact Nat.ne_of_lt (strict i j hi hj hlt) hEq
    · exact Nat.ne_of_lt (strict j i hj hi (by omega)) hEq.symm
  have hs : es.map tag ⊆ List.range (T+1+n/D) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,hn,_⟩ := he.2 _ hi
    have hc := Nat.div_le_div_right (c:=D) (by omega : i-b≤n)
    apply List.mem_range.mpr
    unfold tag
    split
    · exact Nat.lt_of_lt_of_le (by omega : i<T+1) (Nat.le_add_right _ _)
    · omega
  have hl := hu.length_le_of_subset hs
  rw [List.length_map,List.length_range] at hl
  have h₀ := Nat.mul_le_mul_left D hl
  rw [Nat.mul_add] at h₀
  have h₁ := Nat.mul_div_le n D
  have h₂ : D*es.length≤n+D*(T+1) := by omega
  exact Nat.le_trans (Nat.mul_le_mul_right es.length (Nat.le_succ H)) h₂

theorem union {α : Type} (f : α → Nat → Prop) (l : List α)
    (h : ∀ a ∈ l, Rare (f a)) : Rare (fun n => ∃ a ∈ l, f a n) := by
  induction l with
  | nil =>
    apply isolated
    intro D
    exact ⟨0,by simp⟩
  | cons a l ih =>
    have hp := h a (by simp)
    have hq := ih (fun b hb => h b (by simp [hb]))
    apply (hp.join hq).mono
    intro n he
    obtain ⟨b,hb,hf⟩ := he
    rcases List.mem_cons.mp hb with rfl|hm
    · exact Or.inl hf
    · exact Or.inr ⟨_,hm,hf⟩

end LangtonsAnt.Bilateral.Active.Roster

/-!
# A finite roster in the snapshot frame

Every predicate used for the sampling includes future use. The
inner profile is not an observable from the bitmap alone.
-/
namespace LangtonsAnt.Bilateral.Active.Roster
open Trim Debit Focus Compact Exception Sweep Spacing Onset Onset.Cost

variable {s : State} {p q x : Point}
  {a b i j k l m n t u v D R T : Nat} {xs ys : List Point}
  {P Q : Nat → Prop} {events : List Nat}

def masks : List Point → List (List Point)
  | [] => [[]]
  | p::xs => masks xs ++ (masks xs).map (fun ys => p::ys)

theorem present (f : Point → Bool) (xs : List Point) :
    xs.filter f ∈ masks xs := by
  induction xs with
  | nil => simp [masks]
  | cons p xs ih =>
    rw [masks,List.mem_append,List.filter_cons]
    split
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact Or.inl ih

def box (R : Nat) := square (0,0) R

theorem inside (R : Nat) (p : Point) : p ∈ box R ↔ Near (0,0) p R :=
  square_mem _ _ _

noncomputable def inner (s : State) (R : Nat) :=
  (box R).filter (flag (north s))

theorem inner_mem : p ∈ inner s R ↔ Near (0,0) p R ∧ Used (north s) p := by
  rw [inner,List.mem_filter,inside,flag_iff]

theorem inner_seen (s : State) (R : Nat) : inner s R ∈ masks (box R) :=
  present _ _

theorem inner_clean (s : State) (R : Nat) : (inner s R).Nodup :=
  (square_nodup _ _).filter _

theorem physical (s : State) (p : Point) (R : Nat) :
    Near s.pos (absolute s p) R ↔ Near (0,0) p R := by
  have hz : world s.dir s.pos (0,0)=s.pos := by
    rw [← (north_zero s).1]
    exact congrArg State.pos (placed s)
  have he := (world_iso s.dir s.pos).near (0,0) p R
  rw [hz] at he
  exact he

/-- At most one active site lies outside the actual current square. -/
def OneOutside (s : State) (R : Nat) := ∀ p q, Used s p → Used s q →
  ¬Near s.pos p R → ¬Near s.pos q R → p=q

theorem unique (h : OneOutside s R) (hp : Used (north s) p) (hq : Used (north s) q)
    (hn : ¬Near (0,0) p R) (hm : ¬Near (0,0) q R) : p=q := by
  apply (world_iso s.dir s.pos).injects
  exact h _ _ ((active s p).mp hp) ((active s q).mp hq)
    (fun he => hn ((physical s p R).mp he)) (fun he => hm ((physical s q R).mp he))

theorem available (h : OneOutside s R) : Cap (north s) ((inner s R).length+1) := by
  by_cases he : ∃ p, Used (north s) p ∧ ¬Near (0,0) p R
  · obtain ⟨p,hp,hf⟩ := he
    refine ⟨p::inner s R,Nat.le_refl _,?_⟩
    intro q hq
    by_cases hg : Near (0,0) q R
    · exact List.mem_cons.mpr (Or.inr (inner_mem.mpr ⟨hg,hq⟩))
    · exact List.mem_cons.mpr (Or.inl (unique h hq hp hg hf))
  · refine ⟨inner s R,Nat.le_succ _,?_⟩
    intro p hp
    exact inner_mem.mpr ⟨Classical.byContradiction (fun hn => he ⟨p,hp,hn⟩),hp⟩

theorem held (h : OneOutside (run s n) R) : Holds s (inner (run s n) R) n :=
  ⟨available h,fun _ hp => (inner_mem.mp hp).2⟩

end LangtonsAnt.Bilateral.Active.Roster

/-!
# A finite localization of any positive-density obstruction
-/
namespace LangtonsAnt.Bilateral.Active.Roster
open Trim Debit Focus Compact Exception Sweep Spacing Onset Onset.Cost

variable {s : State} {p q x : Point}
  {a b i j k l m n t u v D R T : Nat} {xs ys : List Point}
  {P Q : Nat → Prop} {events : List Nat}

def times (s : State) (R : Nat) (n : Nat) := OneOutside (run s n) R

def slice (s : State) (R : Nat) (xs : List Point) (n : Nat) :=
  times s R n ∧ inner (run s n) R=xs

theorem choose_mask (h : ¬ZeroDensity (times s R)) :
    ∃ xs ∈ masks (box R), ¬Rare (slice s R xs) := by
  apply Classical.byContradiction
  intro he
  apply h
  apply Rare.zero
  have hh : ∀ ys ∈ masks (box R), Rare (slice s R ys) :=
    fun ys hy => Classical.byContradiction (fun hq => he ⟨ys,hy,hq⟩)
  exact (union (slice s R) (masks (box R)) hh).mono (fun _ ht => ⟨_,inner_seen _ _,ht,rfl⟩)

theorem obstruction (h : ¬Moves s) (hn : ¬ZeroDensity (times s R)) :
    ∃ xs ∈ masks (box R), xs.Nodup ∧
      (∀ p ∈ xs, Near (0,0) p R) ∧ ¬EventuallyStandard (literal xs) ∧
      Frequent (slice s R xs) ∧ ¬ZeroDensity (slice s R xs) := by
  obtain ⟨xs,hx,he⟩ := choose_mask hn
  have hf : Frequent (slice s R xs) :=
    Classical.byContradiction (fun hh => he (isolated (finite_gap hh)))
  obtain ⟨n,_,_,hg⟩ := hf 0
  have hd : xs.Nodup := hg ▸ inner_clean _ _
  refine ⟨xs,hx,hd,?_,?_,hf,fun hh => he hh.rare⟩
  · intro p hp
    rw [← hg] at hp
    exact (inner_mem.mp hp).1
  · intro hb
    apply he
    apply (isolated (profile h hd hb)).mono
    intro i hi
    rw [← hi.2]
    exact held hi.1

def Verified (R : Nat) := ∀ xs ∈ masks (box R), EventuallyStandard (literal xs)

theorem square_density (h : ¬Moves s) (hv : Verified R) :
    ZeroDensity (times s R) := by
  apply Classical.byContradiction
  intro he
  obtain ⟨xs,hx,_,_,hb,_⟩ := obstruction h he
  exact hb (hv _ hx)

theorem reduce (h : ¬Moves s) (hn : ¬ZeroDensity (times s R)) :
    ∃ r : State, r.pos=(0,0) ∧ r.dir=.north ∧
      (∀ p, r.board p=true → Near r.pos p R) ∧ Bad r := by
  obtain ⟨xs,_,_,hx,hb,_⟩ := obstruction h hn
  exact ⟨literal xs,rfl,rfl,fun p hp => hx p (of_decide_eq_true hp),
    ⟨xs,fun _ hp => of_decide_eq_true hp⟩,hb⟩

end LangtonsAnt.Bilateral.Active.Roster

/-!
# A fixed cap and all but one of its sites in a bounded region
-/
namespace LangtonsAnt.Bilateral.Active.Roster
open Trim Debit Focus Compact Exception Sweep Spacing Onset Onset.Cost

variable {s : State} {p q x : Point}
  {a b i j k l m n t u v D R T : Nat} {xs ys : List Point}
  {P Q : Nat → Prop} {events : List Nat}

theorem physical_profile (s : State) (R : Nat) :
    ((inner s R).map (absolute s)).Nodup ∧
    ((inner s R).map (absolute s)).length=(inner s R).length ∧
    ∀ p, p ∈ (inner s R).map (absolute s) ↔ Near s.pos p R ∧ Used s p := by
  refine ⟨?_,List.length_map _,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (inner_clean s R)
    intro p q h he
    exact h ((world_iso s.dir s.pos).injects he)
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hn,hu⟩ := inner_mem.mp hq
    exact ⟨(physical s q R).mpr hn,(active s q).mp hu⟩
  · rintro ⟨hn,hu⟩
    obtain ⟨q,hq⟩ := world_full s.dir s.pos p
    have he : absolute s q=p := hq
    rw [← he] at hn hu
    exact List.mem_map.mpr ⟨q,inner_mem.mpr ⟨(physical s q R).mp hn,
      (active s q).mpr hu⟩,he⟩

def packed (s : State) (m R : Nat) :=
  Cap s (m+1) ∧ m≤(inner s R).length

theorem tag (h : packed (run s n) m R) :
    ∃ xs ∈ masks (box R), xs.Nodup ∧ xs.length=m ∧ Holds s xs n := by
  let ys := (inner (run s n) R).take m
  have hd : ys.Nodup := (inner_clean _ _).take
  have hl : ys.length=m := List.length_take_of_le h.2
  have hin : ys ⊆ inner (run s n) R := (List.take_sublist _ _).subset
  let f := fun p => decide (p ∈ ys)
  let zs := (box R).filter f
  have hz : zs.Nodup := (square_nodup _ _).filter _
  have hu : zs ⊆ ys := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  have hv : ys ⊆ zs := by
    intro p hp
    exact List.mem_filter.mpr ⟨(inside _ _).mpr (inner_mem.mp (hin hp)).1,
      decide_eq_true hp⟩
  have hh : zs.length=m := by
    have h₀ := hd.length_le_of_subset hv
    have h₁ := hz.length_le_of_subset hu
    omega
  refine ⟨zs,present _ _,hz,hh,?_,?_⟩
  · rw [hh]
    exact h.1.rotate
  · intro p hp
    exact (inner_mem.mp (hin (hu hp))).2

theorem packed_rare (h : ¬Moves s) (hf : Floor (m+1)) (R : Nat) :
    Rare (fun n => packed (run s n) m R) := by
  let P := fun xs : List Point => fun n => xs.Nodup ∧ xs.length=m ∧ Holds s xs n
  have hh : ∀ xs ∈ masks (box R), Rare (P xs) := by
    intro xs _
    by_cases he : xs.Nodup ∧ xs.length=m
    · exact (isolated (Spacing.floor h hf he.1 (by omega))).mono
        (fun _ hp => hp.2.2)
    · apply isolated
      intro D
      exact ⟨0,fun _ _ _ _ hp _ => False.elim (he ⟨hp.1,hp.2.1⟩)⟩
  exact (union P _ hh).mono (fun _ hp => tag hp)

theorem packed_density (h : ¬Moves s) (hf : Floor (m+1)) (R : Nat) :
    ZeroDensity (fun n => packed (run s n) m R) :=
  (packed_rare h hf R).zero

end LangtonsAnt.Bilateral.Active.Roster
