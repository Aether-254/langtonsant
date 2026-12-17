import ActiveWindow
import ActiveAtlas

/-!
# Witnessing all active sites in a short translating window

The catalogue is not used for the query deadline. Project the
two bracketing departure points onto twice the first coordinate.
At drift ±2 in that coordinate, a whole period can separate them
by no more than 26 copies of the drift. One copy lies strictly
beyond the active site.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

theorem progress (p : Point) (v : Point) (n : Nat) :
    (v.1=2 → (ray p v n).1=p.1+2*(n:Int)) ∧
    (v.1= -2 → (ray p v n).1=p.1-2*(n:Int)) := by
  induction n with
  | zero => simp [ray_zero]
  | succ n ih =>
    rw [ray_next]
    simp only [addPoint]
    constructor <;> intro he
    · have := ih.1 he
      omega
    · have := ih.2 he
      omega

theorem horizon (h : HighwayFrom s 0 104 v) (hv : DiagonalDrift v)
    (hs : Supply s) : Soon s 2704 := by
  intro p hp
  have hh := bracket h (by decide) hs hp
  obtain ⟨i,k,hi,he⟩ := hh.earlier
  obtain ⟨j,l,hj,ha⟩ := hh.ahead
  have ht : Shift (fun q => 2*axis true q) v (2*axis true v) := by
    intro q
    simp [axis,addPoint] <;> omega
  have hx := (Active.clock true).arcs h ht i hi
  have hy := (Active.clock true).arcs h ht j hj
  simp only [axis,ite_true] at hx hy
  have h₁ := progress (run s i).pos v k
  have h₂ := progress p v (l+1)
  rw [he] at h₁
  rw [ha] at h₂
  have hk : k<26 := by
    rcases hv.1 with hv|hv
    · have h₃ := h₁.1 hv
      have h₄ := h₂.1 hv
      omega
    · have h₃ := h₁.2 hv
      have h₄ := h₂.2 hv
      omega
  exact visit_iff.mpr ⟨i+k*104, by omega, ((copies h i (Nat.zero_le _) k).1).trans he⟩

def By (U : Nat) (s : State) :=
  ∃ a v, a≤U ∧ DiagonalDrift v ∧ StandardHighwayFrom s a v

def Ceiling (T U : Nat) :=
  ∀ j, j<T → FirstVisitAt blank j → By U (singleBlack (run blank j).pos)

theorem By.later (h : By U s) (hu : U≤M) : By M s := by
  obtain ⟨a,v,ha,hv,ht⟩ := h
  exact ⟨a,v,Nat.le_trans ha hu,hv,ht⟩

theorem ceiling (ht : Cadence.Cleared T) : ∃ U, Ceiling T U := by
  have hc (j : Nat) (hj : j<T) (hf : FirstVisitAt blank j) :
      EventuallyStandard (singleBlack (run blank j).pos) := by
    cases j with
    | zero => exact Atlas.origin
    | succ i => exact ht _ (Nat.succ_pos _) hj hf
  suffices ∀ m, m≤T → ∃ U, Ceiling m U from this T (Nat.le_refl _)
  intro m hm
  induction m with
  | zero => exact ⟨0,fun _ hj => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨U,hU⟩ := ih (by omega)
    by_cases he : FirstVisitAt blank m
    · obtain ⟨a,v,hv,ha⟩ := hc m hm he
      refine ⟨U+a,?_⟩
      intro j hj hf
      by_cases hm : j=m
      · subst j
        exact ⟨a,v,by omega,hv,ha⟩
      · exact (hU j (by omega) hf).later (by omega)
    · refine ⟨U,?_⟩
      intro j hj hf
      have hn : j≠m := fun h => he (h ▸ hf)
      exact hU j (by omega) hf

end LangtonsAnt.Bilateral.Active.Pulse

/-!
# Blank-like starts are separated by a marker, even on infinite boards

A later clear segment covers every originally black site not
touched in the first segment. This is a statement about the
physical board, not an assumption on positions in the two
separately normalized frames.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

def Clear (s : State) (T : Nat) := ∀ j, j<T → s.board (run s j).pos=false

def Mimic (s : State) (T : Nat) := ∀ j, j<T → readColor s j=readColor blank j

theorem empty_tape (s : State) : readColor (perturb s.board s)=readColor blank := by
  apply Labels.tape
  apply path_iff.mpr
  refine ⟨(north_zero _).1,(north_zero _).2,?_⟩
  intro p _
  simp [north,normalize,translate,rotateState,perturb,blank]

theorem clear_iff (s : State) (T : Nat) : Clear s T ↔ Mimic s T := by
  constructor
  · intro h j hj
    rw [← empty_tape s]
    unfold readColor
    rw [run_perturb_avoids _ _ j (fun i hi => h i (by omega))]
    change _=((run s j).board (run s j).pos ^^ s.board (run s j).pos)
    rw [h j hj,Bool.xor_false]
  · intro h
    rcases firstContact_or_never s.board s with ⟨t,hc⟩|hc
    · have ht : T≤t := by
        apply Nat.le_of_not_gt
        intro hl
        have he := (firstContact_reads hc).1
        rw [empty_tape,h t hl] at he
        cases hq : readColor blank t <;> rw [hq] at he <;> contradiction
      exact fun j hj => hc.2 j (by omega)
    · exact fun j _ => hc j

theorem concatenated (ha : Clear s T) (hb : Clear (run s d) T) (hd : d≤T) :
    Clear s (d+T) := by
  intro j hj
  by_cases he : j<d
  · exact ha j (by omega)
  by_cases hp : (run s j).pos ∈ visits s d
  · obtain ⟨i,hi,hi'⟩ := visit_iff.mp hp
    rw [← hi']
    exact ha i (by omega)
  · have hh := hb (j-d) (by omega)
    rwa [← run_add,Nat.add_sub_of_le (by omega : d≤j),unchanged hp] at hh

theorem gap (ht : Cadence.Marker T) (ha : Mimic s T) (hb : Mimic (run s d) T)
    (hd : 0<d) : T+1≤d := by
  apply Nat.le_of_not_gt
  intro hl
  have hm := concatenated ((clear_iff _ _).mpr ha) ((clear_iff _ _).mpr hb) (by omega)
  obtain ⟨j,hj,hg⟩ := ht d hd (by omega)
  apply hg
  exact (hb j hj).symm.trans
    ((read_after s d j).trans ((clear_iff _ _).mp hm _ (by omega)))

theorem apart (ht : Cadence.Marker T) (ha : Mimic (run s i) T)
    (hb : Mimic (run s j) T) (hi : i<j) : i+(T+1)≤j := by
  have hh : Mimic (run (run s i) (j-i)) T := by
    rwa [← run_add,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have := gap ht ha hh (by omega)
  omega

end LangtonsAnt.Bilateral.Active.Pulse

/-!
# A sufficiently late discrepancy creates a gap in cap-two samples

A template phase has at least eleven active black sites. Its
immediate 2,704-step deadline transfers all those witnesses to
the actual orbit. No forecast beyond the first mismatch is used.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

def Silent (s : State) (U M : Nat) :=
  ∀ j, U≤j → j<M → ¬Cap (run s j) 2

theorem silent (hs : By U r) (hr : Supply r) (h : Break r s t) (ht : M+2704≤t) :
    Silent s U M := by
  intro j hj hj' hc
  obtain ⟨a,v,ha,hv,hg⟩ := hs
  have he : EventuallyStandard r := ⟨a,v,hv,hg⟩
  have hy := suffix hg.1 (by omega : a≤j)
  have hn := horizon hy hv (hr.later j)
  have hm : Cap (run r j) 2 := by
    obtain ⟨xs,hx,hh⟩ := hc
    exact ⟨xs,hx,fun p hp => hh p (Window.transfer h (by omega : j+2704≤t) hn hp)⟩
  have hu : Translates (run r j) 0 :=
    ⟨104,v,by decide,hy.drift_ne_zero (by decide),hy⟩
  have := Singleton.standard_floor hu (he.run j) hm
  omega

theorem move (h : Silent s U M) (he : readColor s=readColor r) : Silent r U M := by
  intro j hj hl hc
  apply h j hj hl
  apply cap_tape (s:=run r j) _ hc
  funext k
  rw [read_after,read_after,he]

def Free (s : State) (T U M : Nat) := Mimic s T ∨ Silent s U M

theorem carry (h : Free s T U M) (he : readColor s=readColor r) : Free r T U M := by
  rcases h with hm|hm
  · exact Or.inl (fun i hi => (congrFun he i).symm.trans (hm i hi))
  · exact Or.inr (move hm he)

theorem full {xs : List Point} (h : Fits s 1 xs)
    (hd : xs.Nodup) (hs : xs.length=2) : readColor s=readColor (leaf xs) := by
  rcases Window.fork h with he|⟨t,_,hp,hf⟩
  · exact he
  · have hh := extent hf.2.2.1 (List.nodup_cons.mpr ⟨hp,hd⟩) hf.2.2.2
    rw [List.length_cons,hs] at hh
    omega

theorem single (p : Point) : leaf [p]=singleBlack p := by
  simp [leaf,FiniteState.toState,singleBlack]

theorem empty : leaf []=blank := finiteBlank_toState

end LangtonsAnt.Bilateral.Active.Pulse

/-!
# At most T·(M+2705) complete labels

An exact blank match can remain free. For each possible first
contact before T, list the singleton and every possible second
addition before M+2704. A third distinct addition is unaffordable.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

def children (M : Nat) (p : Point) : List State :=
  leaf [p] :: (visits (leaf [p]) (M+2704)).map (fun q => leaf [q,p])

def roster (T M : Nat) := (visits blank T).flatMap (children M)

theorem length (T M : Nat) : (roster T M).length=T*(M+2705) := by
  have hx (xs : List Point) : (xs.flatMap (children M)).length=xs.length*(M+2705) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp only [children,List.length_cons,List.length_map,visits,List.length_range]
      omega
  rw [roster,hx,visits,List.length_map,List.length_range]

theorem branch (h : Fits s 1 [p]) (hp : By U (singleBlack p)) :
    readColor s ∈ (children M p).map readColor ∨ Silent s U M := by
  rcases Window.fork h with he|⟨t,ht,hn,hf⟩
  · exact Or.inl (List.mem_map.mpr ⟨_,List.mem_cons_self,he.symm⟩)
  by_cases hl : t<M+2704
  · have hd := List.nodup_cons.mpr ⟨hn,by simp⟩
    have hg := full hf hd rfl
    have hm : (run (leaf [p]) t).pos ∈ visits (leaf [p]) (M+2704) :=
      visit_iff.mpr ⟨t,hl,rfl⟩
    exact Or.inl (List.mem_map.mpr ⟨_,
      List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨_,hm,rfl⟩)),hg.symm⟩)
  · have hr : Supply (leaf [p]) :=
      Supply.of_finite (FiniteState.finiteSupport ⟨[p],(0,0),.north⟩)
    rw [← single] at hp
    exact Or.inr (silent hp hr ht (by omega))

theorem choose (hc : Ceiling T U) (h : Fits s 1 []) :
    readColor s ∈ (roster T M).map readColor ∨ Free s T U M := by
  rcases Window.fork h with he|⟨t,ht,_,hf⟩
  · rw [empty] at he
    exact Or.inr (Or.inl (fun j _ => congrFun he j))
  rw [empty] at ht hf
  by_cases hl : t<T
  · have hv : FirstVisitAt blank t := by
      intro i hi he
      exact ht.fresh (visit_iff.mpr ⟨i,hi,he⟩)
    rcases branch (M:=M) hf (hc t hl hv) with hm|hs
    · obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
      exact Or.inl (List.mem_map.mpr ⟨r,
        List.mem_flatMap.mpr ⟨_,visit_iff.mpr ⟨t,hl,rfl⟩,hr⟩,he⟩)
    · exact Or.inr (Or.inr hs)
  · exact Or.inr (Or.inl (fun j hj => (ht.reads j (by omega)).symm))

def Remains (s : State) (T U M i : Nat) :=
  low s 2 i ∧ Free (run s i) T U M

theorem separate (hc : Ceiling T U) (M : Nat) (h : Pre s 2 i) :
    Named s (roster T M) i ∨ Remains s T U M i := by
  have hn : Fits (north (run s i)) 1 [] :=
    ⟨(north_zero _).1,(north_zero _).2,Cap.rotate h.2,by simp⟩
  have he : readColor (north (run s i))=readColor (run s i) := by
    funext j
    exact normalize_readColor _ _ _ _
  rcases choose (M:=M) hc hn with hm|hs
  · exact Or.inl ⟨h.1,by rwa [he] at hm⟩
  · exact Or.inr ⟨h.2,carry hs he⟩

end LangtonsAnt.Bilateral.Active.Pulse

/-!
# A paid block at every left boundary

If the next T+1 positions have only blank-like samples there
is room for at most one. Otherwise take the first non-blank-like
sample. Earlier samples cost at most one, and starting at that
sample at most U further hits fit before the silence through M.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

def span (T U : Nat) := (T+1)*(U+1)

theorem span_le (T U : Nat) : T+1≤span T U := by
  rw [span,Nat.mul_succ]
  omega

theorem few (ht : Cadence.Marker T) (h : Sampled E b n es) (hn : n≤T+1)
    (hy : ∀ i ∈ es, Mimic (run s i) T) : es.length≤1 := by
  cases es with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    have hm : a ∈ a::xs := List.mem_cons_self
    have ha := hy a hm
    obtain ⟨hb,he,_⟩ := h.2 a hm
    have hs : a::xs ⊆ [a] := by
      intro i hi
      obtain ⟨hx,hf,_⟩ := h.2 i hi
      apply List.mem_singleton.mpr
      have hi' := hy i hi
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun hh => by have := apart ht ha hi' hh;omega)
      · exact Nat.le_of_not_gt (fun hh => by have := apart ht hi' ha hh;omega)
    exact h.1.length_le_of_subset hs

theorem burst (ht : Cadence.Marker T) (he : T+1≤M)
    (hx : ∃ i, b≤i ∧ i<b+(T+1) ∧ Remains s T U M i ∧ ¬Mimic (run s i) T)
    (h : Sampled (Remains s T U M) b M es) : es.length≤U+1 := by
  obtain ⟨a,⟨ha,ha',hs,hn⟩,hf⟩ := exists_first_nat
    (fun i => b≤i ∧ i<b+(T+1) ∧ Remains s T U M i ∧ ¬Mimic (run s i) T) hx
  have hu : Silent (run s a) U M := hs.2.resolve_left hn
  obtain ⟨ys,zs,hy,hz,heq⟩ := split_sample h (by omega : a-b≤M)
  have h₀ : ys.length≤1 := by
    apply few ht hy (s:=s) (by omega)
    intro i hi
    obtain ⟨hb,hg,hi'⟩ := hy.2 i hi
    exact Classical.byContradiction (fun hm => hf i (by omega) ⟨hb,by omega,hi',hm⟩)
  have h₁ : Sampled (Remains s T U M) a U zs := by
    refine ⟨hz.1,?_⟩
    intro i hi
    obtain ⟨hb,hg,hi'⟩ := hz.2 i hi
    have hl : i<a+U := by
      apply Nat.lt_of_not_ge
      intro hn
      apply hu (i-a) (by omega) (by omega)
      rw [← run_add,Nat.add_sub_of_le (by omega : a≤i)]
      exact hi'.1
    exact ⟨by omega,hl,hi'⟩
  have := h₁.size
  omega

def Paid (E : Nat → Prop) (D M : Nat) :=
  ∀ b, ∃ l, 0<l ∧ l≤M ∧ ∀ es, Sampled E b l es → D*es.length≤l

theorem paid (s : State) (ht : Cadence.Marker T) (U : Nat) :
    Paid (Remains s T U (span T U)) (T+1) (span T U) := by
  intro b
  have he := span_le T U
  by_cases hx : ∃ i, b≤i ∧ i<b+(T+1) ∧ Remains s T U (span T U) i ∧ ¬Mimic (run s i) T
  · refine ⟨span T U,by omega,Nat.le_refl _,?_⟩
    intro es h
    exact Nat.mul_le_mul_left (T+1) (burst ht he hx h)
  · refine ⟨T+1,Nat.succ_pos T,he,?_⟩
    intro es h
    have hm : es.length≤1 := by
      apply few ht h (s:=s) (Nat.le_refl _)
      intro i hi
      obtain ⟨hb,hg,hi'⟩ := h.2 i hi
      exact Classical.byContradiction (fun hn => hx ⟨i,hb,hg,hi',hn⟩)
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (T+1) hm

end LangtonsAnt.Bilateral.Active.Pulse

/-!
# Summing the block inequalities on arbitrary finite intervals

All complete blocks pay exactly their allowed slope. A truncated
last block costs at most the maximum block length in this estimate.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

theorem payment (h : Paid E d M) (hy : Sampled E b n es) : d*es.length≤n+M := by
  induction n using Nat.strongRecOn generalizing b es with
  | ind n ih =>
    obtain ⟨l,hl,hm,hg⟩ := h b
    by_cases hn : l≤n
    · obtain ⟨ys,zs,ha,hb,he⟩ := split_sample hy hn
      have h₀ := hg ys ha
      have h₁ := ih (n-l) (by omega) hb
      rw [he,Nat.mul_add]
      omega
    · have ha : Sampled E b l es := by
        refine ⟨hy.1,?_⟩
        intro i hi
        obtain ⟨hi₀,hi₁,hh⟩ := hy.2 i hi
        exact ⟨hi₀,by omega,hh⟩
      have := hg es ha
      omega

def overhead (T U : Nat) := (T+1)*(T*(span T U+2705))+span T U

theorem endpoint (ht : Cadence.Marker T) (hu : Ceiling T U)
    (h : Sampled (Pre s 2) b n es) :
    (T+1)*es.length≤n+overhead T U := by
  obtain ⟨ys,hy,hl⟩ := split_labels h (fun _ => separate hu (span T U))
  rw [length] at hl
  have hm := Nat.mul_le_mul_left (T+1) hl
  rw [Nat.mul_add (T+1) (T*(span T U+2705)) ys.length] at hm
  have := payment (paid s ht U) hy
  unfold overhead
  omega

theorem endpoint_all (ht : Cadence.Marker T) (hu : Ceiling T U)
    (hs : ¬Moves s ∨ EventuallyStandard s)
    (h : Sampled (low s 2) b n es) :
    (T+1)*es.length≤n+overhead T U := by
  apply endpoint (s:=s) (b:=b) ht hu
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨hb,hn,hc⟩ := h.2 i hi
  refine ⟨hb,hn,?_,hc⟩
  intro he
  rcases hs with hm|hs
  · exact hm ⟨i,Total.lift he⟩
  · have := Singleton.standard_floor he (hs.run i) hc
    omega

end LangtonsAnt.Bilateral.Active.Pulse

/-!
# The constant is uniform in the board and orbit

The finite clearance predicate itself supplies existence of a
common onset ceiling. The formulas give a numerical constant
only if a numerical ceiling is supplied.
-/
namespace LangtonsAnt.Bilateral.Active.Pulse
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Roster Surplus Window

variable {s r : State} {p q v : Point} {i j b l m n k d t T U M N L : Nat}
  {es : List Nat} {E : Nat → Prop}

def Budget (T C : Nat) :=
  (∀ s b n es, Sampled (Pre s 2) b n es → (T+1)*es.length≤n+C) ∧
  (∀ s, ¬Moves s ∨ EventuallyStandard s →
    ∀ b n es, Sampled (low s 2) b n es → (T+1)*es.length≤n+C)

theorem explicit (ht : Cadence.Marker T) (hu : Ceiling T U) :
    Budget T (overhead T U) :=
  ⟨fun _ _ _ _ h => endpoint ht hu h,
    fun _ hs _ _ _ h => endpoint_all ht hu hs h⟩

theorem uniform (ht : Cadence.Test T) : ∃ C, Budget T C := by
  obtain ⟨U,hu⟩ := ceiling ht.cleared
  exact ⟨overhead T U,explicit ht.marker hu⟩

end LangtonsAnt.Bilateral.Active.Pulse
