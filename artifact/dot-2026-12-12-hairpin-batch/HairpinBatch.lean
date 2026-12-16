import HairpinProbe

/-!
# End-state values along the five moving diagonals

These formulas describe the dependence on the hidden index k.
The variable stock of padding must be included in both displays.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k l M E : Nat}
variable {p : Point} {ink : Bool}

def path (ink : Bool) (k : Nat) (p : Point) : Prop :=
  if ink then
    (weight p= -1 ∧ 1≤p.2 ∧ p.2≤(k:Int)+3) ∨
    (weight p= -2 ∧ p.2=(k:Int)+3) ∨
    (weight p= -4 ∧ p.2=(k:Int)+2) ∨
    (weight p= -5 ∧ 2≤p.2 ∧ p.2≤(k:Int)+1)
  else
    (weight p= -2 ∧ 0≤p.2 ∧ p.2≤(k:Int)+2) ∨
    (weight p= -3 ∧ p.2=(k:Int)+2) ∨
    (weight p= -4 ∧ 2≤p.2 ∧ p.2≤(k:Int)+1)

theorem path_iff (k : Nat) (p : Point) (ink : Bool) :
    (p,ink) ∈ ribbon k ↔ path ink k p := by
  induction k generalizing p with
  | zero =>
    obtain ⟨x,y⟩ := p
    cases ink <;> simp [ribbon,cap,path,weight] <;> omega
  | succ k ih =>
    rw [ribbon,List.mem_append,List.mem_append,ascent,ih]
    obtain ⟨x,y⟩ := p
    cases ink <;> simp [beginLeg,endLeg,path,down,weight] <;> omega

def extra (M k : Nat) (p : Point) :=
  weight p= -2 ∧ (k:Int)+4≤p.2 ∧ p.2+k≤(M:Int)-30

theorem padding (hk : 33+2*k≤M) (p : Point) :
    p ∈ stock k M ↔ p=flag M ∨ extra M k p := by
  rw [stock,List.mem_cons]
  refine or_congr Iff.rfl ?_
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range,price_eq] at hi
    unfold extra weight dotAt
    omega
  · intro h
    unfold extra weight at h
    refine List.mem_map.mpr ⟨p.2.toNat-(k+4),?_,?_⟩
    · rw [List.mem_range,price_eq]
      omega
    · apply Prod.ext <;> simp only [dotAt] <;> omega

def common (ink : Bool) (M : Nat) (p : Point) :=
  (p,ink) ∈ fixed ∨ p ∈ bank ∨ p=flag M

def flexible (ink : Bool) (M k : Nat) (p : Point) :=
  path ink k p ∨ extra M k p

theorem all_cells (hk : 33+2*k≤M) (p : Point) (ink : Bool) :
    p ∈ total k (stock k M) ink ↔ common ink M p ∨ flexible ink M k p := by
  rw [total,List.mem_append,List.mem_append,mem_marks,all,List.mem_append,
    List.mem_append,padding hk,path_iff,common,fixed,List.mem_append,flexible]
  simp only [or_assoc,or_left_comm,or_comm]

theorem initial_cells (hk : 33+2*k≤M) (p : Point) :
    (startAt k M).board p=true ↔
      p≠(0,0) ∧ (common true M p ∨ flexible true M k p) := by
  rw [initial_mem hk,all_cells hk]

theorem terminal_cells (hk : 33+2*k≤M) (p : Point) :
    (endAt k M).board p=true ↔ common false M p ∨ flexible false M k p := by
  rw [terminal_mem hk,all_cells hk]

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch

/-!
# Thresholds and singleton exceptions

On this fixed family each bit is determined by one threshold or one
equality test. The implication is deliberately one-way so that
constant and complemented bits require no extra cases.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k l M E : Nat}
variable {p : Point} {ink : Bool}

inductive Test where
  | cut (m : Nat)
  | pin (m : Nat)

def verdict : Test → Nat → Prop
  | .cut m, i => i<m
  | .pin m, i => i=m

def stencil (ink : Bool) (M : Nat) (p : Point) : Test :=
  if ink then
    if weight p= -1 then .cut (p.2-3).toNat
    else if weight p= -2 then .cut (min (p.2-2).toNat ((M:Int)-29-p.2).toNat)
    else if weight p= -4 then .pin (p.2-2).toNat
    else .cut (p.2-1).toNat
  else
    if weight p= -2 then
      if 2*p.2≤(M:Int)-27 then .pin (p.2-3).toNat
      else .cut ((M:Int)-29-p.2).toNat
    else if weight p= -3 then .pin (p.2-2).toNat
    else .cut (p.2-1).toNat

theorem stencil_match (hk : 33+2*k≤M) (hl : 33+2*l≤M)
    (h : verdict (stencil ink M p) k ↔ verdict (stencil ink M p) l) :
    flexible ink M k p ↔ flexible ink M l p := by
  cases ink <;> simp only [stencil,flexible,path,extra,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · split at h <;> split at h <;> simp only [verdict] at h <;> omega
  · split at h
    · simp only [verdict] at h
      omega
    · split at h
      · simp only [verdict] at h
        omega
      · split at h <;> simp only [verdict] at h <;> omega

structure Cell where
  out : Bool
  pos : Point

def Cell.ask (q : Cell) (s r : State) := (if q.out then r else s).board q.pos

def Cell.test (q : Cell) (M : Nat) := stencil (!q.out) M q.pos

theorem Cell.matching (q : Cell) (hk : 33+2*k≤M) (hl : 33+2*l≤M)
    (h : verdict (q.test M) k ↔ verdict (q.test M) l) :
    q.ask (startAt k M) (endAt k M) = q.ask (startAt l M) (endAt l M) := by
  obtain ⟨out,p⟩ := q
  apply Bool.eq_iff_iff.mpr
  cases out
  · change (startAt k M).board p=true ↔ (startAt l M).board p=true
    rw [initial_cells hk,initial_cells hl,stencil_match (ink:=true) (p:=p) hk hl h]
  · change (endAt k M).board p=true ↔ (endAt l M).board p=true
    rw [terminal_cells hk,terminal_cells hl,stencil_match (ink:=false) (p:=p) hk hl h]

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch

/-!
# Partition by cuts first, then peel singleton exceptions

For the threshold probes the number of passed cuts suffices. A
singleton probe can add only its own class, even if the remainder
of a class becomes disconnected in the index order.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k l M E : Nat}
variable {p : Point} {ink : Bool}

def cuts : List Test → Nat
  | [] => 0
  | .cut _ :: xs => cuts xs + 1
  | .pin _ :: xs => cuts xs

def pins : List Test → List Nat
  | [] => []
  | .cut _ :: xs => pins xs
  | .pin m :: xs => m :: pins xs

def bucket : List Test → Nat → Nat
  | [], _ => 0
  | .cut m :: xs, i => if i<m then bucket xs i else bucket xs i+1
  | .pin _ :: xs, i => bucket xs i

theorem cut_count (xs : List Test) : (pins xs).length + cuts xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [pins,cuts,List.length_cons] <;> omega

theorem pin_mem (xs : List Test) {m : Nat} (h : .pin m ∈ xs) : m ∈ pins xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he|he
    · subst x
      exact List.mem_cons.mpr (Or.inl rfl)
    · cases x
      · exact ih he
      · exact List.mem_cons.mpr (Or.inr (ih he))

theorem bucket_le (xs : List Test) (i : Nat) : bucket xs i ≤ cuts xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x
    · rw [bucket,cuts]
      split <;> omega
    · exact ih

theorem bucket_mono (xs : List Test) (h : k≤l) : bucket xs k ≤ bucket xs l := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x
    · rw [bucket,bucket]
      split <;> split <;> omega
    · exact ih

theorem bucket_cut (xs : List Test) {m : Nat} (hm : .cut m ∈ xs)
    (h : bucket xs k=bucket xs l) : k<m ↔ l<m := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hm)
  | cons x xs ih =>
    have hx : k≤l → bucket xs k ≤ bucket xs l := bucket_mono xs
    have hy : l≤k → bucket xs l ≤ bucket xs k := bucket_mono xs
    cases x with
    | pin n =>
      rw [List.mem_cons] at hm
      exact ih (hm.resolve_left (by intro e;cases e)) h
    | cut n =>
      rw [bucket,bucket] at h
      rcases List.mem_cons.mp hm with he|he
      · cases he
        split at h <;> split at h <;> omega
      · apply ih he
        split at h <;> split at h <;> omega

def tag (xs : List Test) (i : Nat) : Nat ⊕ Nat :=
  if i ∈ pins xs then .inl i else .inr (bucket xs i)

def codes (xs : List Test) : List (Nat ⊕ Nat) :=
  (pins xs).map Sum.inl ++ (List.range (cuts xs+1)).map Sum.inr

theorem codes_length (xs : List Test) : (codes xs).length = xs.length+1 := by
  rw [codes,List.length_append,List.length_map,List.length_map,List.length_range]
  have := cut_count xs
  omega

theorem tag_mem (xs : List Test) (i : Nat) : tag xs i ∈ codes xs := by
  rw [tag,codes,List.mem_append]
  split
  next h => exact Or.inl (List.mem_map.mpr ⟨i,h,rfl⟩)
  next => exact Or.inr (List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (bucket_le xs i)),rfl⟩)

theorem tag_sound (xs : List Test) (h : tag xs k=tag xs l)
    (t : Test) (ht : t ∈ xs) : verdict t k ↔ verdict t l := by
  unfold tag at h
  split at h <;> split at h
  · have e := Sum.inl.inj h
    rw [e]
  · cases h
  · cases h
  next hk hl =>
    cases t with
    | cut m => exact bucket_cut xs ht (Sum.inr.inj h)
    | pin m =>
      have hm := pin_mem xs ht
      exact iff_of_false (fun e : k=m => hk (e.symm ▸ hm)) (fun e : l=m => hl (e.symm ▸ hm))

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch

/-!
# Capacity of arbitrary nonadaptive two-display observations
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k l M E : Nat}
variable {p : Point} {ink : Bool}

def Same (Q : List Cell) (s r x y : State) : Prop :=
  ∀ q ∈ Q, Cell.ask q s r = Cell.ask q x y

def rules (M : Nat) (Q : List Cell) := Q.map (fun q => q.test M)

theorem from_tag (Q : List Cell) (hk : 33+2*k≤M) (hl : 33+2*l≤M)
    (h : tag (rules M Q) k=tag (rules M Q) l) :
    Same Q (startAt k M) (endAt k M) (startAt l M) (endAt l M) := by
  intro q hq
  exact q.matching hk hl (tag_sound _ h _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

/-- The number of different transcripts on any selection of valid
indices cannot exceed the count of probes plus one. -/
theorem classes (M : Nat) (Q : List Cell) (pick : Nat → Nat) (n : Nat)
    (hv : ∀ i<n, 33+2*pick i≤M)
    (hd : ∀ i<n, ∀ j<n, Same Q (startAt (pick i) M) (endAt (pick i) M)
      (startAt (pick j) M) (endAt (pick j) M) → i=j) :
    n ≤ Q.length+1 := by
  let xs := rules M Q
  let f := fun i => tag xs (pick i)
  have hn : ((List.range n).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=n))
    intro i j hi hj hij he
    rw [List.mem_range] at hi hj
    exact hij (hd _ hi _ hj (from_tag _ (hv _ hi) (hv _ hj) he))
  have hs : (List.range n).map f ⊆ codes xs := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact tag_mem _ _
  have h := hn.length_le_of_subset hs
  rwa [List.length_map,List.length_range,codes_length,
    show xs.length=Q.length by unfold xs rules;rw [List.length_map]] at h

def Uses (V : Point → Prop) (Q : List Cell) := ∀ q ∈ Q, V (Cell.pos q)

def Only (Q : List Cell) (f : State → State → Nat) :=
  ∀ s r x y, Same Q s r x y → f s r = f x y

def Good (M E : Nat) (f : State → State → Nat) :=
  ∀ k : Nat, 33+2*k≤M → Probe.Near E k (f (startAt k M) (endAt k M))

def Feasible (V : Point → Prop) (M b E : Nat) :=
  ∃ (Q : List Cell) (f : State → State → Nat),
    Q.length≤b ∧ Uses V Q ∧ Only Q f ∧ Good M E f

theorem local_error (hv : Access V M H) (h : Feasible V M b E) :
    2*((M-33)/2-(H-2).toNat)≤E := by
  obtain ⟨Q,f,_,hQ,hf,hg⟩ := h
  apply lower hv
  refine ⟨f,?_,hg⟩
  intro s x r y hs hr _ _ _ _ _ _ _ _
  apply hf
  intro q hq
  have hp := hQ q hq
  unfold Cell.ask
  split
  · exact hr.cells q.pos hp
  · exact hs.cells q.pos hp

theorem separated {i j t : Nat}
    (hi : Probe.Near E (i*(E/2+1)) t) (hj : Probe.Near E (j*(E/2+1)) t) :
    i=j := by
  unfold Probe.Near at hi hj
  have h (a b : Nat) (he : a<b) : a*(E/2+1)+(E/2+1)≤b*(E/2+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ he
  have hx := h i j
  have hy := h j i
  omega

theorem capacity (h : Feasible V M b E) : (M-31)/2 ≤ (b+1)*(E/2+1) := by
  obtain ⟨Q,f,hb,_,hf,hg⟩ := h
  by_cases ha : (M-31)/2 ≤ (b+1)*(E/2+1)
  · exact ha
  let pick := fun i => i*(E/2+1)
  have hv (i : Nat) (hi : i<b+2) : 33+2*pick i≤M := by
    have hm := Nat.mul_le_mul_right (E/2+1) (show i≤b+1 by omega)
    unfold pick
    omega
  have hn : b+2≤Q.length+1 := by
    apply classes M Q pick _ hv
    intro i hi j hj he
    have eq := hf _ _ _ _ he
    have h1 := hg _ (hv i hi)
    rw [eq] at h1
    exact separated h1 (hg _ (hv j hj))
  omega

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch

/-!
# Optimal fixed list, using only the terminal diagnostic ray

A list for a prefix of length c is extended by peeling a rightmost
block of length floor(E/2)+1. The one new threshold is visible, and
does not depend on any of the observed bits.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k l M E : Nat}
variable {p : Point} {ink : Bool}

variable {m d : Nat}

def Ray (Q : List Cell) := ∀ q ∈ Q, ∃ i : Nat, q=Cell.mk true (lamp i)

def Plan (V : Point → Prop) (M E b c : Nat) :=
  ∃ (Q : List Cell) (f : State → State → Nat),
    Q.length≤b ∧ Uses V Q ∧ Ray Q ∧ Only Q f ∧
    ∀ k<c, 33+2*k≤M → Probe.Near E k (f (startAt k M) (endAt k M))

def ByRay (V : Point → Prop) (M b E : Nat) :=
  ∃ (Q : List Cell) (f : State → State → Nat),
    Q.length≤b ∧ Uses V Q ∧ Ray Q ∧ Only Q f ∧ Good M E f

theorem one (hc : c≤E/2+1) : Plan V M E b c := by
  refine ⟨[],fun _ _ => 21+2*(c-1),Nat.zero_le _,?_,?_,?_,?_⟩
  · exact fun _ h => (List.not_mem_nil h).elim
  · exact fun _ h => (List.not_mem_nil h).elim
  · exact fun _ _ _ _ _ => rfl
  · intro k hk _
    simp only [Probe.Near]
    omega

def readAt (m : Nat) : Cell := ⟨true,lamp (m-1)⟩

def add (m c : Nat) (f : State → State → Nat) (s r : State) :=
  if (readAt m).ask s r then 21+2*(m+c-1) else f s r

theorem extend (h : Plan V M E b m) (hm : 0<m) (hc : c≤m+(E/2+1))
    (hv : V (lamp (m-1))) : Plan V M E (b+1) c := by
  obtain ⟨Q,f,hb,hQ,hr,hf,hg⟩ := h
  refine ⟨readAt m :: Q,add m c f,Nat.succ_le_succ hb,?_,?_,?_,?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact hv
    · exact hQ _ e
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact ⟨m-1,rfl⟩
    · exact hr _ e
  · intro s r x y he
    have a := he _ (List.mem_cons.mpr (Or.inl rfl))
    have j := hf s r x y (fun q hq => he _ (List.mem_cons.mpr (Or.inr hq)))
    rw [add,add,a,j]
  · intro k hk hvk
    have hit : (readAt m).ask (startAt k M) (endAt k M)=true ↔ m-1<k :=
      (readout hvk _).2
    rw [add]
    by_cases h : m-1<k
    · rw [ite_eq_left (hit.mpr h)]
      unfold Probe.Near
      omega
    · rw [ite_eq_right (mt hit.mp h)]
      exact hg k (by omega) hvk

theorem linear (hv : ∀ i : Nat, i<d → V (lamp i))
    (hd : c≤d+(E/2+1)) (hb : c≤(b+1)*(E/2+1)) :
    Plan V M E b c := by
  induction b generalizing c with
  | zero =>
    rw [Nat.one_mul] at hb
    exact one hb
  | succ b ih =>
    by_cases hw : c≤E/2+1
    · exact one hw
    rw [Nat.succ_mul] at hb
    let m := c-(E/2+1)
    have hm : 0<m ∧ m≤d ∧ m≤(b+1)*(E/2+1) ∧ c=m+(E/2+1) := by
      unfold m
      omega
    exact extend (ih (c:=m) (by omega) (by omega)) hm.1 (by omega) (hv _ (by omega))

theorem construct (hv : ∀ i : Nat, i<d → V (lamp i))
    (hd : 2*((M-33)/2-d)≤E) (hb : (M-31)/2 ≤ (b+1)*(E/2+1)) :
    ByRay V M b E := by
  obtain ⟨Q,f,hb,hQ,hr,hf,hg⟩ := linear (M:=M) hv (by omega) hb
  exact ⟨Q,f,hb,hQ,hr,hf,fun k hk => hg k (by omega) hk⟩

theorem byRay_feasible (h : ByRay V M b E) : Feasible V M b E := by
  obtain ⟨Q,f,hb,hQ,_,hf,hg⟩ := h
  exact ⟨Q,f,hb,hQ,hf,hg⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch

/-!
# Exact tradeoff between visible region, nonadaptive budget and time error
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k M E : Nat}

theorem feasible_iff (hv : Access V M H) :
    Feasible V M b E ↔
      2*((M-33)/2-(H-2).toNat)≤E ∧ (M-31)/2 ≤ (b+1)*(E/2+1) := by
  constructor
  · intro h
    exact ⟨local_error hv h,capacity h⟩
  · rintro ⟨hd,hp⟩
    exact byRay_feasible (construct (d:=(H-2).toNat) (fun i hi => hv.scan i (by omega)) hd hp)

theorem ray_optimal (hv : Access V M H) : ByRay V M b E ↔ Feasible V M b E := by
  refine ⟨byRay_feasible,?_⟩
  intro h
  obtain ⟨hd,hp⟩ := (feasible_iff hv).mp h
  exact construct (d:=(H-2).toNat) (fun i hi => hv.scan i (by omega)) hd hp

theorem visible_iff (H : Int) (M b E : Nat) :
    Feasible (Visible H) M b E ↔
      2*((M-33)/2-(H-2).toNat)≤E ∧ (M-31)/2 ≤ (b+1)*(E/2+1) :=
  feasible_iff (low_access M H)

theorem shell_iff (M W b E : Nat) :
    Feasible (Shell M W) M b E ↔
      2*((M-33)/2-(W-5))≤E ∧ (M-31)/2 ≤ (b+1)*(E/2+1) := by
  rw [feasible_iff (shell_access M W)]
  omega

theorem shell_exact (M W b : Nat) :
    Feasible (Shell M W) M b 0 ↔ (M-33)/2≤W-5 ∧ (M-31)/2≤(b+1) := by
  rw [shell_iff]
  omega

theorem full_ray (ha : ∀ i : Nat, i<(M-33)/2 → V (lamp i)) :
    Feasible V M b E ↔ (M-31)/2 ≤ (b+1)*(E/2+1) := by
  refine ⟨capacity,?_⟩
  intro h
  exact byRay_feasible (construct ha (by omega) h)

theorem unrestricted (M b E : Nat) :
    Feasible (fun _ => True) M b E ↔ (M-31)/2 ≤ (b+1)*(E/2+1) :=
  full_ray (fun _ _ => trivial)

theorem report_minimum (M b E : Nat) :
    (M-31)/2 ≤ (b+1)*(E/2+1) ↔ 2*((M-33)/2 / (b+1)) ≤ E := by
  have eq : (M-31)/2 ≤ (b+1)*(E/2+1) ↔ (M-33)/2 / (b+1) < E/2+1 := by
    rw [Nat.div_lt_iff_lt_mul (show 0<b+1 by omega), Nat.mul_comm (E/2+1)]
    have h : 0 < (b+1)*(E/2+1) := Nat.mul_pos (show 0<b+1 by omega) (Nat.succ_pos (E/2))
    omega
  rw [eq]
  omega

theorem minimax (hv : Access V M H) :
    Feasible V M b E ↔
      2*max ((M-33)/2-(H-2).toNat) ((M-33)/2 / (b+1)) ≤ E := by
  rw [feasible_iff hv,report_minimum]
  omega

theorem shell_minimax (M W b E : Nat) :
    Feasible (Shell M W) M b E ↔
      2*max ((M-33)/2-(W-5)) ((M-33)/2 / (b+1)) ≤ E := by
  rw [shell_iff,report_minimum]
  omega

theorem unrestricted_exact (M b : Nat) :
    Feasible (fun _ => True) M b 0 ↔ (M-31)/2≤(b+1) := by
  rw [unrestricted]
  omega

/-- With 2^b candidates, b adaptive bits suffice whereas every
fixed list needs at least 2^b−1 bits. Both models see the same frame. -/
theorem powers (b n : Nat) :
    let M := 31 + 2 * 2^b
    let W := 2^b + 4
    Probe.Feasible (Shell M W) M b 0 ∧
      (Feasible (Shell M W) M n 0 ↔ 2^b ≤ n+1) := by
  dsimp only
  rw [Probe.shell_exact,shell_exact]
  have := Nat.two_pow_pos b
  omega

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Batch
