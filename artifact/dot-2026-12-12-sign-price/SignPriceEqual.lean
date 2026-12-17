import SignPriceUpdate

/-!
# Exact equality of shortest route length and largest dual price

One causal sequence is pointwise maximal on the whole observation
interval, not just at a single selected time. Each endpoint may have
its own attaining route. The zero-horizon case is included.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

open Bilateral Bilateral.Active

variable {s z : State} {P T a b i j m n t K : Nat} {xs : List Nat}
  {u : Nat → Nat} {p q : Point}

theorem least (ha : T≤a) (hb : a≤b) (hx : Trace s a j xs) :
    bill s T b j≤xs.length :=
  (valid s T b j).lower ha hb (Nat.le_refl _) hx

theorem greatest (hb : T≤b) (hi : T≤i) (ht : i≤t) (h : Valid s T b t u) :
    u i≤bill s T b i := by
  obtain ⟨ha,he,hx⟩ := route s hb hi
  exact h.lower ha he ht hx

theorem attained (s : State) (hb : T≤b) (hi : T≤i) :
    ∃ a xs, T≤a ∧ a≤b ∧ Trace s a i xs ∧ xs.length=bill s T b i := by
  obtain ⟨ha,he,hx⟩ := route s hb hi
  exact ⟨_,_,ha,he,hx,rfl⟩

theorem zero (s : State) (hi : T≤i) (he : i≤b) : bill s T b i=0 :=
  (valid s T b i).zero _ hi he

theorem duality (s : State) (hb : T≤b) (ht : b≤t) :
    ∃ a xs u, T≤a ∧ a≤b ∧ Trace s a t xs ∧ Valid s T b t u ∧ xs.length=u t ∧
      (∀ p ys, T≤p → p≤b → Trace s p t ys → xs.length≤ys.length) ∧
      (∀ v, Valid s T b t v → ∀ i, T≤i → i≤t → v i≤u i) := by
  obtain ⟨a,xs,ha,he,hx,hl⟩ := attained s hb (Nat.le_trans hb ht)
  refine ⟨a,xs,_,ha,he,hx,valid s T b t,hl,?_,?_⟩
  · intro p ys hp hp' hy;rw [hl];exact least hp hp' hy
  intro v hv i hi ht'
  exact greatest hb hi ht' hv

theorem close_iff (hb : T≤b) (hi : T≤i) (K : Nat) :
    Close s T b i K ↔ bill s T b i≤K := by
  constructor
  · rintro ⟨_,_,ha,he,hx,hk⟩
    exact Nat.le_trans (least ha he hx) hk
  intro hk
  obtain ⟨a,xs,ha,he,hx,hl⟩ := attained s hb hi
  exact ⟨a,xs,ha,he,hx,Nat.le_trans (Nat.le_of_eq hl) hk⟩

theorem lower_iff (hb : T≤b) (ht : b≤t) (K : Nat) :
    K≤bill s T b t ↔ ∃ u, Valid s T b t u ∧ K≤u t :=
  ⟨fun h => ⟨_,valid s T b t,h⟩,
    fun ⟨_,hu,he⟩ => Nat.le_trans he (greatest hb (Nat.le_trans hb ht) (Nat.le_refl _) hu)⟩

theorem wider {T' b' : Nat} (hT : T'≤T) (hb : T≤b) (hb' : b≤b') (hi : T≤i) :
    bill s T' b' i≤bill s T b i := by
  obtain ⟨ha,he,hx⟩ := route s hb hi
  exact least (Nat.le_trans hT ha) (Nat.le_trans he hb') hx

theorem trivial_bound (hb : T≤b) (ht : b≤t) : bill s T b t≤t-b := by
  have hh := least hb (Nat.le_refl _) (between s ht)
  rwa [size] at hh

theorem empty_iff (hb : T≤b) (ht : b≤t) :
    bill s T b t=0 ↔ ∃ p, T≤p ∧ p≤b ∧ site s p=site s t := by
  constructor
  · intro he
    obtain ⟨p,xs,hp,hp',hx,hl⟩ := attained s hb (Nat.le_trans hb ht)
    have hn : xs=[] := List.length_eq_zero_iff.mp (hl.trans he)
    subst xs
    exact ⟨p,hp,hp',hx.path⟩
  rintro ⟨p,hp,hp',he⟩
  exact Nat.eq_zero_of_le_zero (least hp hp' (jump (by omega) he))

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price
