import RailParity

/-!
# Isolated extreme marks

Compare complete boards with a fixed reference at all visits to
one pose. An isolated outer column with just one discrepancy has
only three possible marked sites. For an isolated outer column
with two discrepancies, the pair is adjacent unless the column
is one of two fixed exceptions. The last claim concerns extreme
columns on the indicated side of the head.
-/
namespace LangtonsAnt.Hamming.Rails
open Ridge

/-- True = left edge, false = right edge. -/
def signed (e : Bool) (x : Int) : Int := if e then x else -x

def Gap (e : Bool) (x y : Int) := signed e x+2 ≤ signed e y

def Tip (e : Bool) (c : Board) (u : State) (q : Point) :=
  u.board q≠c q ∧ ∀ t, u.board t≠c t → t=q ∨ Gap e q.1 t.1

def Pair (e : Bool) (c : Board) (u : State) (x a b : Int) :=
  a<b ∧ u.board (x,a)≠c (x,a) ∧ u.board (x,b)≠c (x,b) ∧
    ∀ t, u.board t≠c t → (t.1=x ∧ (t.2=a ∨ t.2=b)) ∨ Gap e x t.1

variable {s : State} {c : Board} {e : Bool} {p q : Point} {d : Direction} {i j : Nat}

theorem isolated (R : Return) {x a b : Int} (ha : a<b)
    (hc : R.Changed (x,a)) (hd : R.Changed (x,b))
    (hp : ∀ t, R.Changed t → (t.1=x ∧ (t.2=a ∨ t.2=b)) ∨ Gap e x t.1) :
    b=a+1 := by
  cases e
  · apply shelf (spin R .east) (y:=-x) ha
    · rw [spin_changed]
      simpa only [rotatePoint,inverseRotation,Int.neg_neg] using hc
    intro t h
    rw [spin_changed] at h
    have := hp _ h
    simp [rotatePoint,inverseRotation,Gap,signed] at this
    omega
  · have ht : -a = -b+1 := by
      apply shelf (spin R .west) (a:=-b) (y:=x) (by omega)
      · rw [spin_changed]
        simpa only [rotatePoint,inverseRotation,Int.neg_neg] using hd
      intro t h
      rw [spin_changed] at h
      have := hp _ h
      simp [rotatePoint,inverseRotation,Gap,signed] at this
      omega
    omega

private theorem tip_order (hp : (run s i).pos=(run s j).pos)
    (hd : (run s i).dir=(run s j).dir)
    (ha : Tip e c (run s i) p) (hb : Tip e c (run s j) q) : signed e q.1 ≤ signed e p.1 := by
  apply Int.le_of_not_gt
  intro hx
  have clear (t : Point) (h : t.1=p.1) : (run s j).board t=c t := by
    apply Classical.byContradiction
    intro ht
    rcases hb.2 t ht with rfl|hg
    · rw [h] at hx
      omega
    · rw [h] at hg
      unfold Gap at hg
      omega
  obtain ⟨R,_,hr⟩ := compare_pose s c hp hd ⟨p,ha.1,clear _ rfl⟩
  have hm : R.Changed p := (hr _).mpr (Or.inl ⟨ha.1,fun h => h (clear _ rfl)⟩)
  obtain ⟨t,hn,he,ht⟩ := R.partner false hm
  change t.1=p.1 at he
  rcases (hr t).mp ht with ⟨h,_⟩|⟨h,_⟩
  · have hg := (ha.2 t h).resolve_left hn
    rw [he] at hg
    unfold Gap at hg
    omega
  · exact h (clear t he)

private theorem tip_rise (hp : (run s i).pos=(run s j).pos)
    (hd : (run s i).dir=(run s j).dir)
    (ha : Tip e c (run s i) p) (hb : Tip e c (run s j) q)
    (hx : p.1=q.1) (hy : p.2<q.2) : q.2=p.2+1 := by
  have clear (r t : Point) (u : State) (ht : Tip e c u t) (he : r.1=t.1) (hn : r.2≠t.2) :
      u.board r=c r := by
    apply Classical.byContradiction
    intro hh
    have hg := (ht.2 r hh).resolve_left (fun h => hn (congrArg Prod.snd h))
    rw [he] at hg
    unfold Gap at hg
    omega
  have h₁ := clear p q _ hb hx (Int.ne_of_lt hy)
  have h₂ := clear q p _ ha hx.symm (Int.ne_of_gt hy)
  obtain ⟨R,_,hr⟩ := compare_pose s c hp hd ⟨p,ha.1,h₁⟩
  have hu : R.Changed p := (hr _).mpr (Or.inl ⟨ha.1,fun h => h h₁⟩)
  have hv : R.Changed q := (hr _).mpr (Or.inr ⟨hb.1,fun h => h h₂⟩)
  apply isolated (e:=e) (x:=p.1) R hy hu (by rw [hx];exact hv)
  intro t ht
  rcases (hr t).mp ht with ⟨h,_⟩|⟨h,_⟩
  · rcases ha.2 t h with rfl|hg
    · exact Or.inl ⟨rfl,Or.inl rfl⟩
    · exact Or.inr hg
  · rcases hb.2 t h with rfl|hg
    · exact Or.inl ⟨hx.symm,Or.inr rfl⟩
    · rw [hx];exact Or.inr hg

theorem tip_near (hp : (run s i).pos=(run s j).pos)
    (hd : (run s i).dir=(run s j).dir)
    (ha : Tip e c (run s i) p) (hb : Tip e c (run s j) q) :
    p.1=q.1 ∧ (p.2-q.2).natAbs≤1 := by
  have hu := tip_order hp hd ha hb
  have hv := tip_order hp.symm hd.symm hb ha
  have hx : p.1=q.1 := by cases e <;> simp [signed] at hu hv <;> omega
  refine ⟨hx,?_⟩
  rcases Int.lt_trichotomy p.2 q.2 with h|h|h
  · have := tip_rise hp hd ha hb hx h
    omega
  · omega
  · have := tip_rise hp.symm hd.symm hb ha hx.symm h
    omega

theorem tips (p d c s e) :
    ∃ xs : List Point, xs.length≤3 ∧
      ∀ i, (run s i).pos=p → (run s i).dir=d → ∀ t, Tip e c (run s i) t → t∈xs := by
  by_cases h : ∃ i, (run s i).pos=p ∧ (run s i).dir=d ∧ ∃ t, Tip e c (run s i) t
  · obtain ⟨j,hp,hd,⟨x,y⟩,ht⟩ := h
    refine ⟨[(x,y),(x,y-1),(x,y+1)],Nat.le_refl 3,?_⟩
    rintro i hi hj ⟨z,w⟩ hw
    obtain ⟨hx,hy⟩ := tip_near (hi.trans hp.symm) (hj.trans hd.symm) hw ht
    change z=x at hx
    change (w-y).natAbs≤1 at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  · exact ⟨[],by decide,fun i hi hj t ht => (h ⟨i,hi,hj,t,ht⟩).elim⟩

private theorem least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n≤m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ m, P m ∧ m<n
    · obtain ⟨m,hm,hl⟩ := he
      exact ih _ hl hm
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_gt fun hl => he ⟨m,hm,hl⟩⟩

theorem edge_trim (p : Point) (d : Direction) (c : Board) (s : State) (e : Bool) :
    ∃ X : List Int, X.length≤2 ∧ ∀ i, (run s i).pos=p → (run s i).dir=d →
      ∀ x a b, signed e x≤signed e p.1 → x∉X → Pair e c (run s i) x a b → b=a+1 := by
  let Floor := fun n : Nat => ∃ j y, (run s j).pos=p ∧ (run s j).dir=d ∧
    signed e y≤signed e p.1 ∧ (signed e p.1-signed e y).toNat=n ∧
    ∀ q, (run s j).board q≠c q → signed e y≤signed e q.1
  by_cases he : ∃ n, Floor n
  · obtain ⟨n,⟨j,y,hj,hj',hy,hn,hf⟩,hm⟩ := least Floor he
    refine ⟨[y,if e then y-1 else y+1],Nat.le_refl 2,?_⟩
    intro i hi hi' x a b hx hz ht
    have hl : Floor (signed e p.1-signed e x).toNat := by
      refine ⟨i,x,hi,hi',hx,rfl,?_⟩
      intro q h
      rcases ht.2.2.2 q h with ⟨hq,_⟩|hg
      · rw [hq];exact Int.le_refl _
      · unfold Gap at hg;omega
    have hu := hm _ hl
    have hg : Gap e x y := by
      cases e <;> simp [Gap,signed] at hx hy hn hu hz ⊢ <;> omega
    have clear (z : Int) : (run s j).board (x,z)=c (x,z) := by
      apply Classical.byContradiction
      intro h
      have ht : signed e y ≤ signed e x := hf _ h
      unfold Gap at hg
      omega
    obtain ⟨R,_,hr⟩ := compare_pose s c (hi.trans hj.symm) (hi'.trans hj'.symm)
      ⟨_,ht.2.1,clear _⟩
    have mark (z : Int) (h : (run s i).board (x,z)≠c (x,z)) : R.Changed (x,z) :=
      (hr _).mpr (Or.inl ⟨h,fun h' => h' (clear z)⟩)
    apply isolated (e:=e) R ht.1 (mark _ ht.2.1) (mark _ ht.2.2.1)
    intro t h
    rcases (hr _).mp h with ⟨hi,_⟩|⟨hj,_⟩
    · exact ht.2.2.2 t hi
    · right
      exact Int.le_trans hg (hf t hj)
  · refine ⟨[],by decide,?_⟩
    intro i hi hi' x a b hx _ ht
    apply False.elim
    apply he
    refine ⟨_,i,x,hi,hi',hx,rfl,?_⟩
    intro q h
    rcases ht.2.2.2 q h with ⟨hq,_⟩|hg
    · rw [hq];exact Int.le_refl _
    · unfold Gap at hg;omega

end LangtonsAnt.Hamming.Rails
