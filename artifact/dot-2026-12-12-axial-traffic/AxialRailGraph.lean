import AxialRails

/-! # A proof checker for partial timed-row constraints

Each edge is an integer difference bound; all weights are affine in m.
An inconsistent set may be refuted by exhibiting a directed cycle with
strictly positive total weight at both ends of the parameter interval.
The checker does not trust the algorithm that found the cycles. -/

namespace LangtonsAnt.AxialRails.Search

structure Offset where
  c : Int
  slope : Int
  deriving Repr

def val (m : Int) (w : Offset) : Int := w.c+w.slope*m

def Offset.neg (w : Offset) : Offset := ⟨-w.c,-w.slope⟩
def Offset.add (w u : Offset) : Offset := ⟨w.c+u.c,w.slope+u.slope⟩
def shift (f d : Bool) : Offset := if d = f then ⟨0,-1⟩ else ⟨1,1⟩

theorem val_neg (m : Int) (w : Offset) : val m w.neg = -val m w := by
  simp only [val,Offset.neg,Int.neg_mul]
  omega

theorem val_add (m : Int) (w u : Offset) : val m (w.add u) = val m w + val m u := by
  simp only [val,Offset.add,Int.add_mul]
  omega

theorem val_shift (m : Int) (f d : Bool) : val m (shift f d) = delta m f d := by
  unfold shift delta
  split <;> simp [val] <;> omega

structure Edge where
  i : Nat
  j : Nat
  w : Offset
  deriving Repr

def Edge.lift (k : Nat) (e : Edge) : Edge := ⟨k+e.i,k+e.j,e.w⟩

def Bound (m : Int) (σ : Nat → Int) (e : Edge) : Prop :=
  σ e.i + val m e.w ≤ σ e.j

def Good (m : Int) (σ : Nat → Int) (es : List Edge) : Prop :=
  ∀ e ∈ es, Bound m σ e

variable {m : Int} {σ : Nat → Int} {es : List Edge}

theorem Good.append {u v : List Edge} (hu : Good m σ u) (hv : Good m σ v) :
    Good m σ (u ++ v) := by
  intro e he
  exact (List.mem_append.mp he).elim (hu _) (hv _)

/-- A proposed cycle is just a list of edge numbers. -/
def path (es : List Edge) : List Nat → Option Edge
  | [] => none
  | [i] => es[i]?
  | i::j::is =>
    match es[i]?,path es (j::is) with
    | some e,some u => if e.j = u.i then some ⟨e.i,u.j,e.w.add u.w⟩ else none
    | _,_ => none

theorem path_bound (h : Good m σ es) {is : List Nat} {e : Edge}
    (hp : path es is = some e) : Bound m σ e := by
  induction is generalizing e with
  | nil => contradiction
  | cons i is ih =>
    cases is with
    | nil =>
      rw [path] at hp
      exact h e (List.mem_of_getElem? hp)
    | cons j js =>
      rw [path] at hp
      split at hp
      · rename_i a b ha hb
        have h₁ := h a (List.mem_of_getElem? ha)
        have h₂ := ih hb
        split at hp
        · rename_i he
          cases hp
          unfold Bound at *
          simp only [val_add]
          rw [he] at h₁
          omega
        contradiction
      contradiction

def clash (es : List Edge) (is : List Nat) : Bool :=
  match path es is with
  | none => false
  | some e => decide (e.i = e.j ∧ 0 < val 4 e.w ∧ 0 ≤ e.w.slope)

theorem no_clash (h : Good m σ es) (hm : 4 ≤ m) (is : List Nat) :
    clash es is = false := by
  unfold clash
  split
  · rfl
  rename_i e he
  have hb := path_bound h he
  rw [decide_eq_false_iff_not]
  rintro ⟨hij,h₄,hs⟩
  unfold Bound at hb
  rw [hij] at hb
  unfold val at *
  have := Int.mul_le_mul_of_nonneg_left hm hs
  omega

def order : List Nat → List Edge
  | i::j::js => ⟨i,j,1,0⟩ :: order (j::js)
  | _ => []

theorem order_good (xs : List Nat) (h : (xs.map σ).Pairwise (· < ·)) :
    Good m σ (order xs) := by
  induction xs with
  | nil => intro e he; contradiction
  | cons i xs ih =>
    cases xs with
    | nil => intro e he; contradiction
    | cons j js =>
      rw [List.map_cons,List.pairwise_cons] at h
      intro e he
      rw [order] at he
      rcases List.mem_cons.mp he with he|he
      · subst e
        have ht := h.1 (σ j) (by simp)
        simp only [Bound,val,Int.zero_mul,Int.add_zero]
        omega
      exact ih h.2 e he

/-- Link the common prefix only: unmatched events may be supplied later. -/
def link (w : Offset) : List Nat → List Nat → List Edge
  | i::is,j::js => ⟨i,j,w⟩ :: ⟨j,i,w.neg⟩ :: link w is js
  | _,_ => []

theorem link_good {xs ys : List Nat} {u v : List Int} {w : Offset}
    (hu : xs.map σ <+: u) (hv : ys.map σ <+: v)
    (he : u.map (fun t => t + val m w) = v) : Good m σ (link w xs ys) := by
  subst v
  induction xs generalizing ys u with
  | nil => intro e h; contradiction
  | cons i xs ih =>
    cases ys with
    | nil => intro e h; contradiction
    | cons j ys =>
      cases u with
      | nil => simp at hu
      | cons a u =>
        rw [List.map_cons,List.cons_prefix_cons] at hu
        rw [List.map_cons,List.map_cons,List.cons_prefix_cons] at hv
        intro e h
        rw [link] at h
        rcases List.mem_cons.mp h with h|h
        · subst e
          change σ i + val m w ≤ σ j
          rw [hu.1,hv.1]
          exact Int.le_refl _
        rcases List.mem_cons.mp h with h|h
        · subst e
          change σ j + val m w.neg ≤ σ i
          rw [hu.1,hv.1,val_neg]
          omega
        exact ih hu.2 hv.2 _ h

abbrev Wires := List (Nat × Bool)

def wire (offset : Nat) (bits : List Bool) : Wires :=
  (bits.zipIdx offset).map Prod.swap

def pins (xs : Wires) (d : Bool) : List Nat :=
  (xs.filter fun x => x.2 == d).map Prod.fst

def mix (xs : Wires) : Wires :=
  xs.zipIdx.map fun p => (p.1.1,p.1.2 ^^ decide (p.2 % 2 = 1))

def label (σ : Nat → Int) (xs : Wires) : Events :=
  xs.map fun p => (σ p.1,p.2)

theorem label_mix (σ : Nat → Int) (xs : Wires) :
    label σ (mix xs) = alternate (label σ xs) := by
  simp only [mix,label,alternate,List.range_eq_range',← List.zipIdx_eq_zip_range',
    List.zipIdx_map,List.map_map]
  rfl

theorem label_pins (σ : Nat → Int) (xs : Wires) (d : Bool) :
    (pins xs d).map σ = port (label σ xs) d := by
  simp only [label,port,pins,List.filter_map,List.map_map]
  rfl

theorem wire_prefix (o : Nat) {p q : List Bool} (h : p <+: q) :
    wire o p <+: wire o q := by
  obtain ⟨l,rfl⟩ := h
  simp [wire,List.zipIdx_append]

theorem mix_prefix {p q : Wires} (h : p <+: q) : mix p <+: mix q := by
  obtain ⟨l,rfl⟩ := h
  simp [mix,List.zipIdx_append]

theorem pins_prefix {p q : Wires} (d : Bool) (h : p <+: q) :
    pins p d <+: pins q d :=
  List.IsPrefix.map _ (List.IsPrefix.filter _ h)

structure Graph where
  enter : List Nat
  leave : List Nat
  edges : List Edge
  deriving Repr

def root : Graph := ⟨[],[],[]⟩

def Holds (m : Int) (σ : Nat → Int) (g : Graph) (a : Boundary) : Prop :=
  g.enter.map σ = a.enter ∧ g.leave.map σ = a.leave ∧ Good m σ g.edges

def extend (k : Nat) (q c : Events) (σ : Nat → Int) (i : Nat) : Int :=
  if i < k then ((q[i]?).getD (0,false)).1
  else if i < 2*k then ((c[i-k]?).getD (0,false)).1
  else σ (i-2*k)

theorem extend_old (k : Nat) (q c : Events) (σ : Nat → Int) (i : Nat) :
    extend k q c σ (2*k+i) = σ i := by
  unfold extend
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show 2*k+i-2*k=i by omega]

theorem label_wire {l : Events} {o : Nat}
    (h : ∀ i, (hi : i < l.length) → σ (o+i) = l[i].1) :
    label σ (wire o (l.map Prod.snd)) = l := by
  apply List.ext_getElem (by simp [wire,label])
  intro i _ hi
  simp only [wire,label,List.getElem_map,List.getElem_zipIdx,Prod.fst_swap,Prod.snd_swap]
  rw [h i hi]

variable {g : Graph} {a b : Boundary} {k : Nat} {q c : Events}

theorem label_q_le (σ : Nat → Int) (c : Events) (hq : q.length ≤ k) :
    label (extend k q c σ) (wire 0 (q.map Prod.snd)) = q := by
  apply label_wire
  intro i hi
  rw [Nat.zero_add,extend,ite_eq_left (by omega),List.getElem?_eq_getElem hi]
  rfl

theorem label_c_le (σ : Nat → Int) (q : Events) (hc : c.length ≤ k) :
    label (extend k q c σ) (wire k (c.map Prod.snd)) = c := by
  apply label_wire
  intro i hi
  rw [extend,ite_eq_right (by omega),ite_eq_left (by omega),show k+i-k=i by omega,
    List.getElem?_eq_getElem hi]
  rfl

theorem label_q (σ : Nat → Int) (c : Events) (hq : q.length = k) :
    label (extend k q c σ) (wire 0 (q.map Prod.snd)) = q :=
  label_q_le σ c (Nat.le_of_eq hq)

theorem label_c (σ : Nat → Int) (q : Events) (hc : c.length = k) :
    label (extend k q c σ) (wire k (c.map Prod.snd)) = c :=
  label_c_le σ q (Nat.le_of_eq hc)

/-- If a port has unmatched traffic on the remote rail, the next
local event with the appropriate tag must occur strictly after the
last observed event, whether or not it has that tag. -/
def reserve (w : Offset) (u : Wires) (d : Bool) (ys : List Nat) : List Edge :=
  match u.getLast?, ys[(pins u d).length]? with
  | some i,some j => [⟨i.1,j,Offset.add ⟨1,0⟩ w⟩]
  | _,_ => []

private theorem mem_target {u v : List Int} {xs : List Nat} {n : Nat}
    (hp : xs.map σ <+: u ++ v) (hn : n = u.length)
    {j : Nat} (hj : xs[n]? = some j) : σ j ∈ v := by
  have hlt : n < xs.length := (List.getElem?_eq_some_iff.mp hj).choose
  have he : (xs.map σ)[n]? = (u ++ v)[n]? := by
    have hh : n < (xs.map σ).length := by simpa using hlt
    rw [List.getElem?_eq_getElem hh,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hh hp.length_le)]
    exact congrArg some (hp.getElem hh)
  rw [List.getElem?_map,hj,List.getElem?_append_right (by omega)] at he
  exact List.mem_of_getElem? he.symm

theorem reserve_good {u v : Wires} {ys : List Nat} {w : Offset} {d : Bool}
    (h : u <+: v) (ht : ((label σ v).map Prod.fst).Pairwise (· < ·))
    (hp : ys.map σ <+: (port (label σ v) d).map (fun t => t + val m w)) :
    Good m σ (reserve w u d ys) := by
  obtain ⟨l,rfl⟩ := h
  rw [show label σ (u ++ l) = label σ u ++ label σ l from List.map_append] at ht hp
  rw [List.map_append,List.pairwise_append] at ht
  rw [port,List.filter_append,List.map_append,List.map_append] at hp
  intro e he
  unfold reserve at he
  split at he
  · rename_i i j hi hj
    have hn : (pins u d).length =
        (((label σ u).filter fun x => x.2 == d).map Prod.fst |>.map
          (fun t => t + val m w)).length := by
      change (pins u d).length = ((port (label σ u) d).map _).length
      rw [← label_pins,List.length_map,List.length_map]
    have hmem := mem_target hp hn hj
    obtain ⟨t,hh,hj'⟩ := List.mem_map.mp hmem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    have hu : σ i.1 ∈ (label σ u).map Prod.fst :=
      List.mem_map.mpr ⟨(_,i.2),List.mem_map.mpr ⟨i,List.mem_of_getLast? hi,rfl⟩,rfl⟩
    have hl : z.1 ∈ (label σ l).map Prod.fst :=
      List.mem_map.mpr ⟨z,(List.mem_filter.mp hz).1,rfl⟩
    have hlt := ht.2.2 _ hu _ hl
    rw [List.mem_singleton] at he
    subst e
    change σ i.1 + val m (Offset.add ⟨1,0⟩ w) ≤ σ j
    rw [val_add,show val m ⟨1,0⟩ = 1 by simp [val]]
    omega
  contradiction

def couple (w : Offset) (u v : Wires) (d : Bool) : List Edge :=
  link w (pins u d) (pins v d) ++
  reserve w u d (pins v d) ++ reserve w.neg v d (pins u d)

theorem couple_good {u u' v v' : Wires} {w : Offset} {d : Bool}
    (hu : u <+: u') (hv : v <+: v')
    (ht : ((label σ u').map Prod.fst).Pairwise (· < ·))
    (hs : ((label σ v').map Prod.fst).Pairwise (· < ·))
    (he : (port (label σ u') d).map (fun t => t + val m w) =
      port (label σ v') d) :
    Good m σ (couple w u v d) := by
  have pu : (pins u d).map σ <+: port (label σ u') d := by
    rw [← label_pins]
    exact List.IsPrefix.map _ (pins_prefix _ hu)
  have pv : (pins v d).map σ <+: port (label σ v') d := by
    rw [← label_pins]
    exact List.IsPrefix.map _ (pins_prefix _ hv)
  refine ((link_good pu pv he).append (reserve_good hu ht ?_)).append (reserve_good hv hs ?_)
  · rw [he]; exact pv
  · rw [← he,List.map_map]
    simp only [Function.comp_def,val_neg,Int.add_neg_cancel_right,List.map_id']
    exact pu

theorem fst_mix (σ : Nat → Int) (u : Wires) :
    (label σ (mix u)).map Prod.fst = (label σ u).map Prod.fst := by
  simp only [mix,label,List.map_map,Function.comp_def]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

def anchor (u : Wires) (ys : List Nat) : List Edge :=
  link ⟨0,0⟩ (pins u true) ys ++ reserve ⟨0,0⟩ u true ys

theorem anchor_good {u u' : Wires} {ys : List Nat}
    (hu : u <+: u')
    (ht : ((label σ u').map Prod.fst).Pairwise (· < ·))
    (he : port (label σ u') true = ys.map σ) :
    Good m σ (anchor u ys) := by
  have pu : (pins u true).map σ <+: port (label σ u') true := by
    rw [← label_pins]
    exact List.IsPrefix.map _ (pins_prefix _ hu)
  have hv : ys.map σ <+: ys.map σ := List.prefix_rfl
  apply Good.append (link_good pu hv ?_) (reserve_good hu ht ?_)
  · simp [val,he]
  · simp [val,he]; exact hv

def expand (f : Bool) (g : Graph) (k : Nat) (p r : List Bool) : Graph :=
  let u := wire 0 p
  let v := wire k r
  let s := fun x => 2*k+x
  ⟨pins u false,pins v false,
    order (u.map Prod.fst) ++ order (v.map Prod.fst) ++
    anchor u (g.leave.map s) ++ anchor v (g.enter.map s) ++
    couple (shift f true) (mix u) (mix v) true ++
    couple (shift f false) (mix u) (mix v) false ++
    g.edges.map (Edge.lift (2*k))⟩

private theorem ordered {t : Events} {u v : Wires} {τ : Nat → Int}
    (h : u <+: v) (he : label τ v = t) (ht : (t.map Prod.fst).Pairwise (· < ·)) :
    Good m τ (order (u.map Prod.fst)) := by
  rw [← he] at ht
  apply order_good
  exact List.Pairwise.sublist ((h.map Prod.fst).map τ).sublist
    (by simpa only [label,List.map_map,Function.comp_def] using ht)

private theorem lifted (h : Good m σ g.edges) (k : Nat) (q c : Events) :
    Good m (extend k q c σ) (g.edges.map (Edge.lift (2*k))) := by
  intro e he
  obtain ⟨e,hin,rfl⟩ := List.mem_map.mp he
  simp only [Bound,Edge.lift,extend_old]
  exact h e hin

theorem expand_good_le {f : Bool} {p r : List Bool}
    (h : Holds m σ g a) (hf : Fits m f a b q c)
    (hq : q.length ≤ k) (hc : c.length ≤ k)
    (hp : p <+: q.map Prod.snd) (hr : r <+: c.map Prod.snd) :
    Good m (extend k q c σ) (expand f g k p r).edges := by
  have hu := wire_prefix 0 hp
  have hv := wire_prefix k hr
  have hu' := label_q_le σ c hq
  have hv' := label_c_le σ q hc
  have le (xs : List Nat) :
      (xs.map (fun i => 2*k+i)).map (extend k q c σ) = xs.map σ := by
    simp only [List.map_map,Function.comp_def,extend_old]
  have hor (d : Bool) : Good m (extend k q c σ)
      (couple (shift f d) (mix (wire 0 p)) (mix (wire k r)) d) := by
    apply couple_good (mix_prefix hu) (mix_prefix hv)
    · rw [fst_mix,hu']; exact hf.qOrder
    · rw [fst_mix,hv']; exact hf.cOrder
    rw [label_mix,label_mix,hu',hv',val_shift,hf.shift]
  refine ((((((ordered hu hu' hf.qOrder).append (ordered hv hv' hf.cOrder)).append
    ?_).append ?_).append (hor true)).append (hor false)).append (lifted h.2.2 k q c)
  · apply anchor_good hu
    · rw [hu']; exact hf.qOrder
    rw [hu',hf.qIn,le,h.2.1]
  · apply anchor_good hv
    · rw [hv']; exact hf.cOrder
    rw [hv',hf.cIn,le,h.1]

theorem expand_good {f : Bool} {p r : List Bool}
    (h : Holds m σ g a) (hf : Fits m f a b q c)
    (hq : q.length = k) (hc : c.length = k)
    (hp : p <+: q.map Prod.snd) (hr : r <+: c.map Prod.snd) :
    Good m (extend k q c σ) (expand f g k p r).edges :=
  expand_good_le h hf (Nat.le_of_eq hq) (Nat.le_of_eq hc) hp hr

theorem expand_full {f : Bool} (h : Holds m σ g a) (hf : Fits m f a b q c)
    (hq : q.length = k) (hc : c.length = k) :
    Holds m (extend k q c σ) (expand f g k (q.map Prod.snd) (c.map Prod.snd)) b := by
  refine ⟨?_,?_,expand_good h hf hq hc List.prefix_rfl List.prefix_rfl⟩
  · simp only [expand,label_pins,label_q σ c hq,hf.qOut]
  · simp only [expand,label_pins,label_c σ q hc,hf.cOut]

end LangtonsAnt.AxialRails.Search
