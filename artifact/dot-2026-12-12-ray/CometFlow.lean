import CometGraph

/-!
# Decomposing the two crossing strands

A finite acyclic matching has just two entries and two exits. The
cyclic order chosen at the lower upward transit puts the upper upward
transit before the upper downward one. Thus neither strand can return
to its own side. Every live arc lies on one of these two strands.
-/

namespace LangtonsAnt.OddTransit.Comet
open Node

structure Flow where
  stamp : Node → Nat
  step : Node → Node → Prop
  starts : ∀ i, i = U ∨ i = D → ∃ j, step i j
  source : ∀ {i j}, step i j → i = U ∨ i = D ∨ i ∈ whites
  target : ∀ {i j}, step i j → j = V ∨ j = C ∨ j ∈ whites
  forward : ∀ {i j}, step i j → j ∈ whites → ∃ k, step j k
  backward : ∀ {i j}, step i j → i ∈ whites → ∃ k, step k i
  unique : ∀ {i j k}, step i j → step i k → j = k
  inject : ∀ {i j k}, step i k → step j k → i = j
  grows : ∀ {i j}, step i j → stamp i < stamp j
  order : stamp V < stamp D

namespace Flow

inductive Route (f : Flow) : Node → List Node → Node → Prop where
  | done {x z} : f.step x z → Route f x [] z
  | pass {x y z l} : f.step x y → y ∈ whites → Route f y l z → Route f x (y::l) z

variable {f : Flow} {x y z i j : Node} {l r : List Node}

namespace Route

theorem inner (p : f.Route x l z) : l ⊆ whites := by
  induction p with
  | done _ => simp
  | pass _ hw _ ih =>
    intro elt ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hw
    · exact ih ha

theorem later (p : f.Route x l z) {elt : Node} (ha : elt ∈ l++[z]) :
    f.stamp x < f.stamp elt := by
  induction p with
  | done h => simp at ha; subst elt; exact f.grows h
  | pass h _ _ ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact f.grows h
    · exact Nat.lt_trans (f.grows h) (ih ha)

theorem nodup (p : f.Route x l z) : (x::l++[z]).Nodup := by
  induction p with
  | @done x z h =>
    have hn : x ≠ z := by
      intro he; subst z; exact Nat.lt_irrefl _ (f.grows h)
    simp [hn]
  | @pass x y z l h hw p ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro hx
    exact Nat.lt_irrefl _ ((Route.pass h hw p).later hx)

theorem prev (p : f.Route x l z) (ha : i ∈ l++[z]) :
    ∃ j ∈ x::l, f.step j i := by
  induction p with
  | done h => simp at ha; subst i; exact ⟨_,by simp,h⟩
  | pass h _ _ ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨_,by simp,h⟩
    · obtain ⟨j,hj,hji⟩ := ih ha
      exact ⟨j,List.mem_cons_of_mem _ hj,hji⟩

theorem advancing (p : f.Route x l z) (ha : i ∈ x::l) (he : f.step i j) :
    (i,j) ∈ arcs (x::l++[z]) ∧ j ∈ l++[z] := by
  induction p with
  | done h =>
    simp at ha
    subst i
    have := f.unique h he
    subst j; simp [arcs]
  | pass h _ _ ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · have := f.unique h he
      subst j; simp [arcs]
    · obtain ⟨ha,hb⟩ := ih ha
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb⟩

theorem sound (p : f.Route x l z) {e : Node × Node} (he : e ∈ arcs (x::l++[z])) :
    f.step e.1 e.2 := by
  induction p with
  | done h =>
    simp [arcs] at he
    subst e; exact h
  | pass h _ _ ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact h
    · exact ih he

end Route

theorem build (f : Flow) (x : Node) (hx : ∃ y, f.step x y) :
    ∃ l z, f.Route x l z ∧ (z = V ∨ z = C) := by
  let m := f.stamp U + f.stamp D + f.stamp V + f.stamp C +
    f.stamp a + f.stamp b + f.stamp c + f.stamp d + f.stamp zeta + f.stamp eta + 1
  have hi (x : Node) : f.stamp x < m := by cases x <;> unfold m <;> omega
  suffices aux : ∀ n x, f.stamp x + n ≥ m → (∃ y, f.step x y) →
      ∃ l z, f.Route x l z ∧ (z = V ∨ z = C) from aux m x (by omega) hx
  intro n
  induction n with
  | zero => intro x hm _; have := hi x;omega
  | succ n ih =>
    rintro x hm ⟨y,h⟩
    rcases f.target h with h₁|h₂|hw
    · exact ⟨[],y,.done h,.inl h₁⟩
    · exact ⟨[],y,.done h,.inr h₂⟩
    · obtain ⟨l,z,p,hz⟩ := ih y (by have := f.grows h;omega) (f.forward h hw)
      exact ⟨y::l,z,.pass h hw p,hz⟩

private theorem disjoint (p : f.Route U l y) (q : f.Route D r z)
    (hy : y = V ∨ y = C) (hz : z = V ∨ z = C)
    (ha : i ∈ U::l++[y]) (hb : i ∈ D::r++[z]) : False := by
  suffices aux : ∀ n j, f.stamp j < n → j ∈ U::l++[y] → j ∈ D::r++[z] → False from
    aux (f.stamp i+1) i (by omega) ha hb
  intro n
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    intro i hi ia ib
    have hne₁ : i ≠ U := by
      rintro rfl
      have hn : U ∉ r := fun h => (by simpa [whites] using q.inner h)
      simp [hn] at ib
      rcases hz with rfl|rfl <;> contradiction
    have hne₂ : i ≠ D := by
      rintro rfl
      have hn : D ∉ l := fun h => (by simpa [whites] using p.inner h)
      simp [hn] at ia
      rcases hy with rfl|rfl <;> contradiction
    obtain ⟨u,hu,he⟩ := p.prev ((List.mem_cons.mp ia).resolve_left hne₁)
    obtain ⟨v,hv,he'⟩ := q.prev ((List.mem_cons.mp ib).resolve_left hne₂)
    have := f.inject he he'
    subst v
    exact ih u (by have := f.grows he;omega)
      (List.mem_append.mpr (.inl hu)) (List.mem_append.mpr (.inl hv))

structure Draw (f : Flow) (l r : List Node) : Prop where
  up : f.Route U l V
  down : f.Route D r C

theorem draw (f : Flow) : ∃ l r, f.Draw l r := by
  obtain ⟨l,y,p,hy⟩ := f.build U (f.starts U (.inl rfl))
  obtain ⟨r,z,q,hz⟩ := f.build D (f.starts D (.inr rfl))
  have ez : z = C := by
    rcases hz with rfl|hz
    · have := q.later (elt:=V) (by simp)
      have := f.order
      omega
    · exact hz
  subst z
  rcases hy with rfl|rfl
  · exact ⟨l,r,p,q⟩
  · exact (disjoint (i:=C) p q (.inr rfl) (.inr rfl) (by simp) (by simp)).elim

namespace Draw
variable (d : f.Draw l r)
include d

theorem white : l++r ⊆ whites := by
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact d.up.inner h
  · exact d.down.inner h

theorem nodup : (l++r).Nodup := by
  have h₁ := (List.nodup_append.mp d.up.nodup).1
  have h₂ := (List.nodup_append.mp d.down.nodup).1
  refine List.nodup_append.mpr ⟨(List.nodup_cons.mp h₁).2,(List.nodup_cons.mp h₂).2,?_⟩
  rintro i hi _ hj rfl
  exact disjoint (i:=i) d.up d.down (.inl rfl) (.inr rfl)
    (List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hi)))
    (List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hj)))

theorem sound {e : Node × Node} (h : e ∈ edges l r) : f.step e.1 e.2 := by
  rcases List.mem_append.mp h with h|h
  · exact d.up.sound h
  · exact d.down.sound h

theorem live (h : f.step i j) : i = U ∨ i = D ∨ i ∈ l++r := by
  suffices aux : ∀ n i j, f.stamp i < n → f.step i j → i = U ∨ i = D ∨ i ∈ l++r from
    aux (f.stamp i+1) i j (by omega) h
  intro n
  induction n with
  | zero => intro i j hi;omega
  | succ n ih =>
    intro i j hi he
    rcases f.source he with h₁|h₂|hw
    · exact .inl h₁
    · exact .inr (.inl h₂)
    obtain ⟨k,hk⟩ := f.backward he hw
    have hks := ih k i (by have := f.grows hk;omega) hk
    have hw₁ : i ≠ V := by intro h; subst i;simp [whites] at hw
    have hw₂ : i ≠ C := by intro h; subst i;simp [whites] at hw
    have ha : k ∈ U::l ∨ k ∈ D::r := by simp at hks ⊢; grind
    right;right
    rcases ha with h|h
    · have hx := (d.up.advancing h hk).2
      simp [hw₁] at hx
      exact List.mem_append.mpr (.inl hx)
    · have hx := (d.down.advancing h hk).2
      simp [hw₂] at hx
      exact List.mem_append.mpr (.inr hx)

theorem complete (h : f.step i j) : (i,j) ∈ edges l r := by
  have ha : i ∈ U::l ∨ i ∈ D::r := by have := d.live h; simp at this ⊢;grind
  rcases ha with hi|hi
  · exact List.mem_append.mpr (.inl (d.up.advancing hi h).1)
  · exact List.mem_append.mpr (.inr (d.down.advancing hi h).1)

end Draw
end Flow
end LangtonsAnt.OddTransit.Comet
