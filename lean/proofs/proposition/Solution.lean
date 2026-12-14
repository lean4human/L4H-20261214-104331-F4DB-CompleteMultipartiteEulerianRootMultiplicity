import Target

open Polynomial Finset

theorem CSS.exact_order (p q : Polynomial ℤ) (k : ℕ)
    (fac : p = q * (X + 1)^k) (hne : q.eval (-1) ≠ 0) :
    rootMultiplicity (-1) p = k := by
  have hq : q ≠ 0 := by
    intro e
    exact hne (by simp [e])
  have hr : rootMultiplicity (-1) q = 0 := rootMultiplicity_eq_zero hne
  rw [fac, show (X + 1 : Polynomial ℤ) = X - C (-1) by simp,
    rootMultiplicity_mul_X_sub_C_pow hq, hr, zero_add]

theorem CSS.odd_sign_sum {α : Type} (s : Finset α) (c : α → ℕ)
    (ho : Odd s.card) : (∑ a ∈ s, (-1 : ℤ) ^ c a) ≠ 0 := by
  have h : ∀ t : Finset α, ∃ z : ℤ, (∑ a ∈ t, (-1 : ℤ) ^ c a) = t.card + 2*z := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a t ha ih =>
      obtain ⟨z, hz⟩ := ih
      rw [sum_insert ha, card_insert_of_notMem ha, hz]
      rcases Nat.even_or_odd (c a) with he | he
      · exact ⟨z, by rw [he.neg_one_pow]; omega⟩
      · exact ⟨z - 1, by rw [he.neg_one_pow]; omega⟩
  obtain ⟨z, hz⟩ := h s
  obtain ⟨k, hk⟩ := ho
  omega

-- e counts the vertices of mixed pairs and of the possible singleton.
theorem CSS.minimum {m n s : ℕ} (a e : Fin m → ℕ)
    (ha : ∑ i, a i = n)
    (he : ∑ i, e i = 2*s + n%2)
    (parity : ∀ i, e i % 2 = a i % 2) :
    let r := (univ.filter fun i => a i % 2 = 1).card
    r / 2 ≤ s ∧ (s = r / 2 → ∀ i, e i = a i % 2) := by
  classical
  intro r
  have hr : ∑ i, a i % 2 = r := by
    have h (i : Fin m) : a i % 2 = if a i % 2 = 1 then 1 else 0 := by
      split <;> omega
    rw [sum_congr rfl (fun i _ => h i)]
    simp [r]
  have hdiv (f : Fin m → ℕ) :
      ∑ i, f i = (∑ i, f i % 2) + 2 * ∑ i, f i / 2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.mod_add_div (f i) 2).symm
  have aa := hdiv a
  have ee := hdiv e
  rw [ha, hr] at aa
  simp_rw [he, parity, hr] at ee
  refine ⟨by omega, fun hs i => ?_⟩
  have hzero : ∑ j, e j / 2 = 0 := by omega
  have hi : e i / 2 = 0 := (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (e j / 2))).mp
    hzero i (mem_univ i)
  have := parity i
  omega

open scoped Classical

theorem CSS.parity {α : Type} [DecidableEq α] (s : Finset α) (f : α → α)
    (inv : Function.Involutive f) (closed : ∀ a ∈ s, f a ∈ s) :
    s.card % 2 = (s.filter fun a => f a = a).card % 2 := by
  let t := s.filter fun a => f a ≠ a
  let r := t.image fun a => ({a, f a} : Finset α)
  have hf (b : Finset α) (hb : b ∈ r) :
      (t.filter fun a => ({a, f a} : Finset α) = b).card = 2 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨hs, ne⟩ := mem_filter.mp ha
    have e : (t.filter fun x => ({x, f x} : Finset α) = {a, f a}) = {a, f a} := by
      ext x
      constructor
      · intro h
        rw [← (mem_filter.mp h).2]
        exact mem_insert_self _ _
      · intro h
        rcases mem_insert.mp h with h | h
        · subst x
          exact mem_filter.mpr ⟨ha, rfl⟩
        · obtain rfl := mem_singleton.mp h
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨closed a hs, ?_⟩, ?_⟩
          · rw [inv a]
            exact Ne.symm ne
          · rw [inv a, pair_comm]
    rw [e, card_pair (Ne.symm ne)]
  have ht : t.card = r.card * 2 := by
    calc
      _ = ∑ b ∈ r, (t.filter fun a => ({a, f a} : Finset α) = b).card :=
        (card_eq_sum_card_fiberwise (fun a ha => mem_image_of_mem _ ha))
      _ = _ := by rw [sum_congr rfl hf]; simp
  have he := card_filter_add_card_filter_not (s := s) (fun a => f a = a)
  change _ + t.card = _ at he
  omega

variable {n m : ℕ}

def CSS.special (p : Fin n → Fin m) (f : Fin n → Fin n) (x : Fin n) : Prop :=
  f x = x ∨ p (f x) ≠ p x

def CSS.minimal (p : Fin n → Fin m) (S : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  Function.Involutive f ∧
  (∀ x, x ∉ S → f x = x) ∧
  (∀ x ∈ S, ∀ y ∈ S, f x = x → f y = y → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, CSS.special p f x → CSS.special p f y → p x = p y → x = y)

noncomputable def CSS.configs (p : Fin n → Fin m) (S : Finset (Fin n)) :=
  univ.filter (CSS.minimal p S)

def CSS.conj (a b : Fin n) (f : Fin n → Fin n) (x : Fin n) :=
  Equiv.swap a b (f (Equiv.swap a b x))

theorem CSS.conj_inv (a b : Fin n) : Function.Involutive (CSS.conj a b) := by
  intro f
  funext x
  simp [CSS.conj]

theorem CSS.conj_closed (p : Fin n → Fin m) (S : Finset (Fin n))
    (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S)
    (caseP : p a = p b ∨ Set.InjOn p (S : Set (Fin n)))
    (f : Fin n → Fin n) (hf : f ∈ CSS.configs p S) :
    CSS.conj a b f ∈ CSS.configs p S := by
  obtain ⟨inv, out, one, uniq⟩ := (mem_filter.mp hf).2
  let t := Equiv.swap a b
  have same (x : Fin n) (hx : x ∉ S) : t x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ ha)) (fun h => hx (h.symm ▸ hb))
  have inside (x : Fin n) (hx : x ∈ S) : t x ∈ S := by
    by_contra h
    have e := same (t x) h
    have et : t (t x) = x := Equiv.swap_apply_self _ _ _
    exact h ((e.symm.trans et).symm ▸ hx)
  have fixed (x : Fin n) (h : CSS.conj a b f x = x) : f (t x) = t x := by
    simpa [CSS.conj, t] using congrArg t h
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [CSS.conj, inv _]
  · intro x hx
    change t (f (t x)) = x
    rw [same x hx, out x hx, same x hx]
  · intro x hx y hy fx fy
    exact t.injective (one _ (inside x hx) _ (inside y hy) (fixed x fx) (fixed y fy))
  · intro x hx y hy sx sy eq
    rcases caseP with hp | hp
    · have pt (z : Fin n) : p (t z) = p z := by
        by_cases h : z = a
        · simp [t, h, hp]
        by_cases g : z = b
        · simp [t, g, hp]
        rw [show t z = z from Equiv.swap_apply_of_ne_of_ne h g]
      have tr (z : Fin n) (hz : CSS.special p (CSS.conj a b f) z) :
          CSS.special p f (t z) := by
        rcases hz with h | h
        · exact Or.inl (fixed z h)
        · right
          rw [pt z]
          exact fun e => h ((pt (f (t z))).trans e)
      apply t.injective
      apply uniq _ (inside x hx) _ (inside y hy) (tr x sx) (tr y sy)
      rw [pt, pt, eq]
    · exact hp hx hy eq

theorem CSS.fixed_pair {p : Fin n → Fin m} {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    {f : Fin n → Fin n} (hf : CSS.minimal p S f)
    (h : CSS.conj a b f = f) : f a = b := by
  have e : Equiv.swap a b (f a) = f b := by
    simpa [CSS.conj] using congrFun h b
  by_contra hne
  have hna : f a ≠ a := by
    intro he
    rw [he, Equiv.swap_apply_left] at e
    exact ne (hf.2.2.1 a ha b hb he e.symm)
  rw [Equiv.swap_apply_of_ne_of_ne hna hne] at e
  exact ne (hf.1.injective e)

def CSS.toggle (a b : Fin n) (f : Fin n → Fin n) (x : Fin n) :=
  f (Equiv.swap a b x)

theorem CSS.toggle_inv (a b : Fin n) : Function.Involutive (CSS.toggle a b) := by
  intro f
  funext x
  simp [CSS.toggle]

theorem CSS.toggle_same {a b x : Fin n} (f : Fin n → Fin n) (ha : x ≠ a) (hb : x ≠ b) :
    CSS.toggle a b f x = f x := by
  rw [CSS.toggle, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem CSS.toggle_invol {a b : Fin n} {f : Fin n → Fin n}
    (inv : Function.Involutive f)
    (ab : (f a = a ∧ f b = b) ∨ (f a = b ∧ f b = a)) :
    Function.Involutive (CSS.toggle a b f) := by
  intro x
  by_cases e : x = a
  · subst x
    rcases ab with h | h <;> simp [CSS.toggle, h.1, h.2]
  by_cases g : x = b
  · subst x
    rcases ab with h | h <;> simp [CSS.toggle, h.1, h.2]
  have ha : f x ≠ a := by
    intro he
    have h : f a = x := he ▸ inv x
    rcases ab with ab | ab <;> grind
  have hb : f x ≠ b := by
    intro he
    have h : f b = x := he ▸ inv x
    rcases ab with ab | ab <;> grind
  rw [CSS.toggle_same _ e g, CSS.toggle_same _ ha hb, inv]

theorem CSS.shrink {p : Fin n → Fin m} {S : Finset (Fin n)} {a b : Fin n}
    {f : Fin n → Fin n} (hf : CSS.minimal p S f) (hab : f a = b) :
    CSS.minimal p ((S.erase a).erase b) (CSS.toggle a b f) := by
  have hba : f b = a := hab ▸ hf.1 a
  have same (x : Fin n) (hx : x ∈ (S.erase a).erase b) :
      CSS.toggle a b f x = f x := CSS.toggle_same _ (mem_erase.mp (mem_erase.mp hx).2).1
        (mem_erase.mp hx).1
  have sub : (S.erase a).erase b ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨CSS.toggle_invol hf.1 (Or.inr ⟨hab,hba⟩), ?_, ?_, ?_⟩
  · intro x hx
    by_cases ea : x = a
    · simp [CSS.toggle, ea, hba]
    by_cases eb : x = b
    · simp [CSS.toggle, eb, hab]
    rw [CSS.toggle_same _ ea eb]
    exact hf.2.1 _ (fun h => hx (mem_erase.mpr ⟨eb, mem_erase.mpr ⟨ea,h⟩⟩))
  · intro x hx y hy
    rw [same x hx, same y hy]
    exact hf.2.2.1 _ (sub hx) _ (sub hy)
  · intro x hx y hy
    simp only [CSS.special, same x hx, same y hy]
    exact hf.2.2.2 _ (sub hx) _ (sub hy)

theorem CSS.restore {p : Fin n → Fin m} {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) (caseP : p a = p b ∨ Set.InjOn p (S : Set (Fin n)))
    {f : Fin n → Fin n} (hf : CSS.minimal p ((S.erase a).erase b) f) :
    CSS.minimal p S (CSS.toggle a b f) ∧ CSS.conj a b (CSS.toggle a b f) = CSS.toggle a b f := by
  have fa := hf.2.1 a (by simp)
  have fb := hf.2.1 b (by simp)
  have ga : CSS.toggle a b f a = b := by simp [CSS.toggle, fb]
  have gb : CSS.toggle a b f b = a := by simp [CSS.toggle, fa]
  have old (x : Fin n) (hx : x ∈ S) (ea : x ≠ a) (eb : x ≠ b) :
      x ∈ (S.erase a).erase b := by simp [ea, eb, hx]
  have fixed (x : Fin n) (hx : x ∈ S) (e : CSS.toggle a b f x = x) :
      x ∈ (S.erase a).erase b ∧ f x = x := by
    have ea : x ≠ a := by rintro rfl; exact ne (ga.symm.trans e).symm
    have eb : x ≠ b := by rintro rfl; exact ne (gb.symm.trans e)
    exact ⟨old x hx ea eb, (CSS.toggle_same f ea eb).symm.trans e⟩
  refine ⟨⟨CSS.toggle_invol hf.1 (Or.inl ⟨fa,fb⟩), ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases ea : x = a
    · exact (hx (ea.symm ▸ ha)).elim
    by_cases eb : x = b
    · exact (hx (eb.symm ▸ hb)).elim
    rw [CSS.toggle_same _ ea eb, hf.2.1 _ (by simp [hx])]
  · intro x hx y hy ex ey
    exact hf.2.2.1 _ (fixed x hx ex).1 _ (fixed y hy ey).1 (fixed x hx ex).2 (fixed y hy ey).2
  · intro x hx y hy sx sy eq
    rcases caseP with hp | hp
    · have special (z : Fin n) (hz : z ∈ S) (sz : CSS.special p (CSS.toggle a b f) z) :
          z ∈ (S.erase a).erase b ∧ CSS.special p f z := by
        have ea : z ≠ a := by rintro rfl; simp [CSS.special, ga, hp, Ne.symm ne] at sz
        have eb : z ≠ b := by rintro rfl; simp [CSS.special, gb, hp, ne] at sz
        rw [CSS.special, CSS.toggle_same _ ea eb] at sz
        exact ⟨old z hz ea eb, sz⟩
      exact hf.2.2.2 _ (special x hx sx).1 _ (special y hy sy).1
        (special x hx sx).2 (special y hy sy).2 eq
    · exact hp hx hy eq
  · funext x
    by_cases ea : x = a
    · simp [CSS.conj, ea, ga, gb]
    by_cases eb : x = b
    · simp [CSS.conj, eb, ga, gb]
    have hfx : f x ≠ a := fun h => ea (hf.1.injective (h.trans fa.symm))
    have hfy : f x ≠ b := fun h => eb (hf.1.injective (h.trans fb.symm))
    simp [CSS.conj, CSS.toggle, Equiv.swap_apply_of_ne_of_ne ea eb,
      Equiv.swap_apply_of_ne_of_ne hfx hfy]

theorem CSS.odd_configs (p : Fin n → Fin m) (S : Finset (Fin n)) :
    (CSS.configs p S).card % 2 = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : ∀ x ∈ S, ∀ y ∈ S, x = y
    · have e : CSS.configs p S = {id} := by
        ext f
        rw [CSS.configs, mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, inv, out, _⟩
          funext x
          by_cases hx : x ∈ S
          · have hf : f x ∈ S := by
              by_contra hn
              have he := out (f x) hn
              rw [inv x] at he
              exact hn (he ▸ hx)
            exact small (f x) hf x hx
          · exact out x hx
        · rintro rfl
          exact ⟨mem_univ _, fun x => rfl, fun x _ => rfl,
            fun x hx y hy _ _ => small x hx y hy, fun x hx y hy _ _ _ => small x hx y hy⟩
      rw [e, card_singleton]
    have pair : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        (p a = p b ∨ Set.InjOn p (S : Set (Fin n))) := by
      by_cases hp : Set.InjOn p (S : Set (Fin n))
      · push Not at small
        obtain ⟨a, ha, b, hb, ne⟩ := small
        exact ⟨a, ha, b, hb, ne, Or.inr hp⟩
      · unfold Set.InjOn at hp
        push Not at hp
        obtain ⟨a, ha, b, hb, he, ne⟩ := hp
        exact ⟨a, ha, b, hb, ne, Or.inl he⟩
    obtain ⟨a, ha, b, hb, ne, hp⟩ := pair
    let U := (S.erase a).erase b
    have less : U ⊂ S := by
      refine ⟨(erase_subset _ _).trans (erase_subset _ _), fun h => ?_⟩
      have := h ha
      simp [U] at this
    rw [CSS.parity _ _ (CSS.conj_inv a b) (CSS.conj_closed p S a b ha hb hp)]
    have count : ((CSS.configs p S).filter fun f => CSS.conj a b f = f).card =
        (CSS.configs p U).card := by
      apply card_bij (fun f _ => CSS.toggle a b f)
      · intro f h
        obtain ⟨hc, e⟩ := mem_filter.mp h
        have hf := (mem_filter.mp hc).2
        exact mem_filter.mpr ⟨mem_univ _, CSS.shrink hf (CSS.fixed_pair ha hb ne hf e)⟩
      · exact fun _ _ _ _ h => (CSS.toggle_inv a b).injective h
      · intro f h
        obtain ⟨hc, e⟩ := CSS.restore ha hb ne hp (mem_filter.mp h).2
        exact ⟨CSS.toggle a b f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, e⟩,
          CSS.toggle_inv a b f⟩
    rw [count, ih U less]

abbrev CSS.Label (n : ℕ) := Equiv.Perm (Fin n)
abbrev CSS.Arc (n : ℕ) := Fin n × Fin n

def CSS.next (i : Fin n) : Fin n :=
  if i.val % 2 = 1 then ⟨i.val - 1, by omega⟩
  else if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i

theorem CSS.next_inv : Function.Involutive (@CSS.next n) := by
  intro i
  apply Fin.ext
  unfold CSS.next
  split_ifs <;> simp only at * <;> omega

theorem CSS.next_iff (i j : Fin n) :
    i.val / 2 = j.val / 2 ↔ i = j ∨ CSS.next i = j := by
  unfold CSS.next
  split_ifs <;> simp only [Fin.ext_iff] <;> omega

def CSS.mate (l : CSS.Label n) (u : Fin n) := l.symm (CSS.next (l u))

theorem CSS.mate_inv (l : CSS.Label n) : Function.Involutive (CSS.mate l) := by
  intro u
  simp [CSS.mate, CSS.next_inv _]

def CSS.matching (f : Fin n → Fin n) : Prop :=
  Function.Involutive f ∧ ∀ x y, f x = x → f y = y → x = y

theorem CSS.mate_matching (l : CSS.Label n) : CSS.matching (CSS.mate l) := by
  refine ⟨CSS.mate_inv l, fun x y hx hy => l.injective ?_⟩
  have last (i : Fin n) (h : CSS.next i = i) : i.val + 1 = n := by
    unfold CSS.next at h
    split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
  have a := last (l x) (by simpa [CSS.mate] using congrArg l hx)
  have b := last (l y) (by simpa [CSS.mate] using congrArg l hy)
  omega

def CSS.block (l : CSS.Label n) (u : Fin n) := (l u).val / 2

theorem CSS.block_iff (l : CSS.Label n) (u v : Fin n) :
    CSS.block l u = CSS.block l v ↔ u = v ∨ CSS.mate l u = v := by
  simp only [CSS.block, CSS.next_iff, CSS.mate, l.injective.eq_iff, Equiv.symm_apply_eq]

noncomputable def CSS.fiber (f : Fin n → Fin n) :=
  univ.filter fun l : CSS.Label n => CSS.mate l = f

theorem CSS.mem_fiber (f : Fin n → Fin n) (l : CSS.Label n) :
    l ∈ CSS.fiber f ↔ CSS.mate l = f := by simp [CSS.fiber]

def CSS.lows (f : Fin n → Fin n) := univ.filter fun x => x < f x
def CSS.singles (f : Fin n → Fin n) := univ.filter fun x => x = f x

theorem CSS.sizes {f : Fin n → Fin n} (hf : CSS.matching f) :
    (CSS.lows f).card = n / 2 ∧ (CSS.singles f).card = n % 2 := by
  have one : (CSS.singles f).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hf.2 x y (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm
  let hi := univ.filter fun x => f x < x
  have same : (CSS.lows f).card = hi.card := by
    apply card_bij (fun x _ => f x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [hf.1 x]; exact (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => hf.1.injective h
    · intro x hx
      refine ⟨f x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hf.1 x⟩
      rw [hf.1 x]
      exact (mem_filter.mp hx).2
  have e : CSS.lows f ∪ hi ∪ CSS.singles f = univ := by
    ext i
    simp [CSS.lows, hi, CSS.singles]
    omega
  have d : Disjoint (CSS.lows f) hi := by
    rw [disjoint_left]
    intro i h g
    exact (not_lt_of_gt (mem_filter.mp h).2) (mem_filter.mp g).2
  have d' : Disjoint (CSS.lows f ∪ hi) (CSS.singles f) := by
    rw [disjoint_left]
    intro i h g
    simp [CSS.lows, hi] at h
    have : i = f i := (mem_filter.mp g).2
    omega
  have c := congrArg Finset.card e
  rw [card_union_of_disjoint d', card_union_of_disjoint d, card_univ, Fintype.card_fin] at c
  omega

noncomputable def CSS.transport {f g : Fin n → Fin n}
    (u : ↥(CSS.lows f) ≃ ↥(CSS.lows g))
    (v : ↥(CSS.singles f) ≃ ↥(CSS.singles g))
    (hf : CSS.matching f) (x : Fin n) : Fin n :=
  if h : x < f x then (u ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩⟩).val
  else if e : x = f x then (v ⟨x, mem_filter.mpr ⟨mem_univ _,e⟩⟩).val
  else g (u ⟨f x, mem_filter.mpr ⟨mem_univ _, by rw [hf.1 x]; omega⟩⟩).val

variable {f g : Fin n → Fin n}

theorem CSS.map_mate (u : ↥(CSS.lows f) ≃ ↥(CSS.lows g))
    (v : ↥(CSS.singles f) ≃ ↥(CSS.singles g))
    (hf : CSS.matching f) (hg : CSS.matching g) (x : Fin n) :
    CSS.transport u v hf (f x) = g (CSS.transport u v hf x) := by
  have lo (z : Fin n) (hz : z < f z) :
      CSS.transport u v hf (f z) = g (CSS.transport u v hf z) := by
    have ne : f z ≠ f (f z) := by rw [hf.1 z]; omega
    have h : ¬ f z < f (f z) := by rw [hf.1 z]; omega
    rw [CSS.transport, dite_eq_right h, dite_eq_right ne, CSS.transport, dite_eq_left hz]
    congr 3
    exact Subtype.ext (hf.1 z)
  rcases lt_trichotomy x (f x) with h | h | h
  · exact lo x h
  · rw [← h, CSS.transport, dite_eq_right (not_lt_of_ge h.ge), dite_eq_left h]
    exact (mem_filter.mp (v ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩⟩).property).2
  · have q := lo (f x) (by rw [hf.1 x]; exact h)
    rw [hf.1 x] at q
    rw [q, hg.1]

theorem CSS.undo (u : ↥(CSS.lows f) ≃ ↥(CSS.lows g))
    (v : ↥(CSS.singles f) ≃ ↥(CSS.singles g))
    (hf : CSS.matching f) (hg : CSS.matching g) :
    Function.LeftInverse (CSS.transport u.symm v.symm hg) (CSS.transport u v hf) := by
  have lo (z : Fin n) (hz : z < f z) :
      CSS.transport u.symm v.symm hg (CSS.transport u v hf z) = z := by
    let a : ↥(CSS.lows f) := ⟨z, mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    have he : (u a).val < g (u a).val := (mem_filter.mp (u a).property).2
    have ep : CSS.transport u v hf z = (u a).val := by
      rw [CSS.transport, dite_eq_left hz]
    rw [ep, CSS.transport, dite_eq_left he]
    exact congrArg Subtype.val (u.symm_apply_apply a)
  intro x
  rcases lt_trichotomy x (f x) with h | h | h
  · exact lo x h
  · let a : ↥(CSS.singles f) := ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have he : (v a).val = g (v a).val := (mem_filter.mp (v a).property).2
    have ep : CSS.transport u v hf x = (v a).val := by
      rw [CSS.transport, dite_eq_right (not_lt_of_ge h.ge), dite_eq_left h]
    rw [ep, CSS.transport, dite_eq_right (not_lt_of_ge he.ge), dite_eq_left he]
    exact congrArg Subtype.val (v.symm_apply_apply a)
  · have q := lo (f x) (by rw [hf.1 x]; exact h)
    rw [CSS.map_mate u v hf hg, CSS.map_mate u.symm v.symm hg hf] at q
    exact hf.1.injective q

theorem CSS.isomorphic (hf : CSS.matching f) (hg : CSS.matching g) :
    ∃ e : CSS.Label n, ∀ x, e (f x) = g (e x) := by
  let u := Fintype.equivOfCardEq (α := ↥(CSS.lows f)) (β := ↥(CSS.lows g))
    (by simp [(CSS.sizes hf).1, (CSS.sizes hg).1])
  let v := Fintype.equivOfCardEq (α := ↥(CSS.singles f)) (β := ↥(CSS.singles g))
    (by simp [(CSS.sizes hf).2, (CSS.sizes hg).2])
  exact ⟨⟨_, _, CSS.undo u v hf hg, CSS.undo u.symm v.symm hg hf⟩, CSS.map_mate u v hf hg⟩

theorem CSS.relabel (e : CSS.Label n) (he : ∀ x, e (f x) = g (e x))
    {l : CSS.Label n} (hl : l ∈ CSS.fiber g) : e.trans l ∈ CSS.fiber f := by
  rw [CSS.mem_fiber] at hl ⊢
  funext x
  change e.symm (CSS.mate l (e x)) = f x
  rw [hl, ← he, e.symm_apply_apply]

theorem CSS.uniform (hf : CSS.matching f) (hg : CSS.matching g) :
    (CSS.fiber f).card = (CSS.fiber g).card := by
  obtain ⟨e, he⟩ := CSS.isomorphic hf hg
  have hinv (x : Fin n) : e.symm (g x) = f (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  apply card_bij (fun l _ => e.symm.trans l)
  · exact fun _ hl => CSS.relabel e.symm hinv hl
  · intro l _ r _ h
    apply Equiv.ext
    intro x
    simpa using DFunLike.congr_fun h (e x)
  · intro l hl
    refine ⟨e.trans l, CSS.relabel e he hl, ?_⟩
    ext x
    simp

noncomputable def CSS.weight (n : ℕ) :=
  (CSS.fiber (CSS.mate (Equiv.refl (Fin n)))).card

theorem CSS.weight_pos (n : ℕ) : 0 < CSS.weight n :=
  card_pos.mpr ⟨Equiv.refl (Fin n), (CSS.mem_fiber _ _).mpr rfl⟩

theorem CSS.fiber_size (hf : CSS.matching f) : (CSS.fiber f).card = CSS.weight n :=
  CSS.uniform hf (CSS.mate_matching _)

def CSS.parts (p : Fin n → Fin m) (i : Fin m) := univ.filter fun u => p u = i

def CSS.oddParts (p : Fin n → Fin m) :=
  (univ.filter fun i => (CSS.parts p i).card % 2 = 1).card

noncomputable def CSS.exceptions (p : Fin n → Fin m) (f : Fin n → Fin n) :=
  univ.filter (CSS.special p f)

theorem CSS.part_parity (p : Fin n → Fin m) (hf : CSS.matching f) (i : Fin m) :
    ((CSS.exceptions p f).filter fun x => p x = i).card % 2 = (CSS.parts p i).card % 2 := by
  let t := (CSS.parts p i).filter fun x => ¬ CSS.special p f x
  have closed (x : Fin n) (hx : x ∈ t) : f x ∈ t := by
    obtain ⟨h, ns⟩ := mem_filter.mp hx
    have hpx : p (f x) = p x := by
      by_contra ne
      exact ns (Or.inr ne)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpx.trans (mem_filter.mp h).2⟩, ?_⟩
    rw [CSS.special, hf.1 x]
    exact fun z => ns (z.elim (fun he => Or.inl he.symm) (fun hn => (hn hpx.symm).elim))
  have zero : t.card % 2 = 0 := by
    rw [CSS.parity _ _ hf.1 closed]
    have he : (t.filter fun x => f x = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h, e⟩ := mem_filter.mp hx
      exact (mem_filter.mp h).2 (Or.inl e)
    rw [he, card_empty]
  have eq : ((CSS.exceptions p f).filter fun x => p x = i) =
      (CSS.parts p i).filter (CSS.special p f) := by
    ext x
    simp [CSS.exceptions, CSS.parts, and_comm]
  rw [eq]
  have h := card_filter_add_card_filter_not (s := CSS.parts p i) (CSS.special p f)
  change _ + t.card = _ at h
  omega

structure CSS.Graph (p : Fin n → Fin m) (A : Finset (CSS.Arc n)) : Prop where
  complete : ∀ x y, ((x,y) ∈ A ∨ (y,x) ∈ A) ↔ p x ≠ p y
  orient : ∀ x y, (x,y) ∈ A → (y,x) ∉ A

variable {p : Fin n → Fin m} {A : Finset (CSS.Arc n)}

lemma CSS.Graph.diff (H : CSS.Graph p A) {x y : Fin n} (h : (x,y) ∈ A) :
    p x ≠ p y := (H.complete x y).mp (Or.inl h)

def CSS.inner (A : Finset (CSS.Arc n)) (f : Fin n → Fin n) :=
  A.filter fun e => f e.1 = e.2

theorem CSS.exception_count (H : CSS.Graph p A) (hf : CSS.matching f) :
    (CSS.exceptions p f).card = 2 * (CSS.inner A f).card + n % 2 := by
  let u := univ.filter fun x => (x, f x) ∈ A
  let v := univ.filter fun x => (f x, x) ∈ A
  have hu : u.card = (CSS.inner A f).card := by
    apply card_bij (fun x _ => (x, f x))
    · exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).2, rfl⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).1
    · rintro ⟨x,y⟩ h
      obtain ⟨hxy, e⟩ := mem_filter.mp h
      change f x = y at e
      subst y
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
  have hv : v.card = u.card := by
    apply card_bij (fun x _ => f x)
    · intro x h
      exact mem_filter.mpr ⟨mem_univ _, by rw [hf.1 x]; exact (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ e => hf.1.injective e
    · intro x h
      refine ⟨f x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hf.1 x⟩
      rw [hf.1 x]
      exact (mem_filter.mp h).2
  have dis : Disjoint u v := disjoint_left.mpr fun x a b =>
    H.orient x (f x) (mem_filter.mp a).2 (mem_filter.mp b).2
  have eq : CSS.exceptions p f = CSS.singles f ∪ (u ∪ v) := by
    ext x
    simp only [CSS.exceptions, CSS.special, CSS.singles, u, v, mem_union, mem_filter,
      mem_univ, true_and, H.complete]
    simp [eq_comm]
  have dis' : Disjoint (CSS.singles f) (u ∪ v) := by
    apply disjoint_left.mpr
    intro x hx h
    have e := (mem_filter.mp hx).2
    have hne : p x ≠ p (f x) := by
      apply (H.complete x (f x)).mp
      rcases mem_union.mp h with g | g
      · exact Or.inl (mem_filter.mp g).2
      · exact Or.inr (mem_filter.mp g).2
    exact hne (congrArg p e)
  rw [eq, card_union_of_disjoint dis', card_union_of_disjoint dis,
    (CSS.sizes hf).2, hv, hu]
  omega

theorem CSS.threshold (H : CSS.Graph p A) (hf : CSS.matching f) :
    CSS.oddParts p / 2 ≤ (CSS.inner A f).card ∧
      ((CSS.inner A f).card = CSS.oddParts p / 2 ↔ CSS.minimal p univ f) := by
  let a := fun i => (CSS.parts p i).card
  let E := CSS.exceptions p f
  let e := fun i => (E.filter fun x => p x = i).card
  have ha : ∑ i, a i = n := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := p)
      (fun _ _ => mem_univ _)
    simpa [a, CSS.parts] using h.symm
  have he : ∑ i, e i = 2 * (CSS.inner A f).card + n % 2 := by
    rw [← CSS.exception_count H hf]
    exact (card_eq_sum_card_fiberwise (s := E) (t := univ) (f := p)
      (fun _ _ => mem_univ _)).symm
  have par : ∀ i, e i % 2 = a i % 2 := CSS.part_parity p hf
  obtain ⟨lb, mc⟩ := CSS.minimum a e ha he par
  refine ⟨lb, fun h => ⟨hf.1, by simp, fun x _ y _ => hf.2 x y, ?_⟩, ?_⟩
  · intro x _ y _ sx sy eq
    have hle : e (p y) ≤ 1 := by rw [mc h]; omega
    exact card_le_one.mp hle x (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, sx⟩, eq⟩)
      y (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, sy⟩, rfl⟩)
  · intro h
    have one (i : Fin m) : e i ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨ex, px⟩ := mem_filter.mp hx
      obtain ⟨ey, py⟩ := mem_filter.mp hy
      exact h.2.2.2 x (mem_univ _) y (mem_univ _) (mem_filter.mp ex).2
        (mem_filter.mp ey).2 (px.trans py.symm)
    have r : ∑ i, e i = CSS.oddParts p := by
      have hi (i : Fin m) : e i = if a i % 2 = 1 then 1 else 0 := by
        have := one i
        have := par i
        split <;> omega
      rw [sum_congr rfl (fun i _ => hi i)]
      simp [CSS.oddParts, a]
    omega

def CSS.reverseSet (p : Fin n → Fin m) (l r : CSS.Label n) :=
  (univ : Finset (CSS.Arc n)).filter fun e =>
    CSS.block l e.1 < CSS.block l e.2 ∧ CSS.block r e.2 < CSS.block r e.1 ∧ p e.1 ≠ p e.2

def CSS.flip (p : Fin n → Fin m) (f : Fin n → Fin n) (e : CSS.Arc n) : CSS.Arc n :=
  if p e.2 = p (f e.2) then (e.1, f e.2) else (f e.1, e.2)

theorem CSS.flip_inv (hf : CSS.matching f) : Function.Involutive (CSS.flip p f) := by
  rintro ⟨x,y⟩
  by_cases h : p y = p (f y)
  · simp [CSS.flip, hf.1 _, h]
  · simp [CSS.flip, hf.1 _, h]

theorem CSS.fixed_max {l : CSS.Label n} (hl : CSS.mate l = f)
    (x y : Fin n) (lt : CSS.block l x < CSS.block l y) : f x ≠ x := by
  intro e
  rw [← hl] at e
  have he : CSS.next (l x) = l x := by simpa [CSS.mate] using congrArg l e
  unfold CSS.block at lt
  unfold CSS.next at he
  split_ifs at he <;> simp only [Fin.ext_iff] at he <;> omega

theorem CSS.block_mate {l : CSS.Label n} (hl : CSS.mate l = f) (x : Fin n) :
    CSS.block l (f x) = CSS.block l x := by
  exact ((CSS.block_iff l x (f x)).mpr (Or.inr (congrFun hl x))).symm

theorem CSS.reverse_even (h : CSS.minimal p univ f)
    {l r : CSS.Label n} (hl : CSS.mate l = f) (hr : CSS.mate r = f) :
    (CSS.reverseSet p l r).card % 2 = 0 := by
  have hf : CSS.matching f := hl ▸ CSS.mate_matching l
  have closed (e : CSS.Arc n) (he : e ∈ CSS.reverseSet p l r) :
      CSS.flip p f e ∈ CSS.reverseSet p l r := by
    obtain ⟨x,y⟩ := e
    simp only [CSS.reverseSet, mem_filter, mem_univ, true_and] at he ⊢
    obtain ⟨ll,rr,ne⟩ := he
    by_cases py : p y = p (f y)
    · simpa only [CSS.flip, py, ite_true, CSS.block_mate hl, CSS.block_mate hr] using
        (show CSS.block l x < CSS.block l y ∧ CSS.block r y < CSS.block r x ∧ p x ≠ p y
          from ⟨ll,rr,ne⟩)
    · have nx : p (f x) ≠ p y := by
        intro eq
        have px : p (f (f x)) ≠ p (f x) := by rw [hf.1 x, eq]; exact ne
        have ee := h.2.2.2 _ (mem_univ _) _ (mem_univ _) (Or.inr px) (Or.inr (Ne.symm py)) eq
        rw [← ee, CSS.block_mate hl] at ll
        exact (lt_irrefl _ ll)
      simp only [CSS.flip, ite_eq_right py, CSS.block_mate hl, CSS.block_mate hr]
      exact ⟨ll,rr,nx⟩
  rw [CSS.parity _ _ (CSS.flip_inv hf) closed]
  have zero : ((CSS.reverseSet p l r).filter fun e => CSS.flip p f e = e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ he
    obtain ⟨hmem, eq⟩ := mem_filter.mp he
    obtain ⟨ll,rr,_⟩ := (mem_filter.mp hmem).2
    unfold CSS.flip at eq
    split at eq
    · exact CSS.fixed_max hr y x rr (Prod.mk.inj eq).2
    · exact CSS.fixed_max hl x y ll (Prod.mk.inj eq).1
  rw [zero, card_empty]

def CSS.back (A : Finset (CSS.Arc n)) (l : CSS.Label n) :=
  A.filter fun e => CSS.block l e.2 < CSS.block l e.1

theorem CSS.changed (H : CSS.Graph p A) {l r : CSS.Label n}
    (hl : CSS.mate l = f) (hr : CSS.mate r = f) :
    (CSS.reverseSet p l r).card =
      (CSS.back A l \ CSS.back A r).card + (CSS.back A r \ CSS.back A l).card := by
  let B := CSS.back A l
  let D := CSS.back A r
  have dis : Disjoint (B \ D) (D \ B) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  rw [← card_union_of_disjoint dis]
  let dir := fun e : CSS.Arc n => if e ∈ A then e else e.swap
  refine card_bij (fun e _ => dir e) ?_ ?_ ?_
  · rintro ⟨x,y⟩ he
    obtain ⟨ll,rr,ne⟩ := (mem_filter.mp he).2
    dsimp [dir]
    split
    next h =>
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h, rr⟩,
        fun m => not_lt_of_gt ll (mem_filter.mp m).2⟩)
    next h =>
      have hy := ((H.complete x y).mpr ne).resolve_left h
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy, ll⟩,
        fun m => not_lt_of_gt rr (mem_filter.mp m).2⟩)
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu eq
    have a : CSS.block l x < CSS.block l y := (mem_filter.mp hx).2.1
    have b : CSS.block l u < CSS.block l v := (mem_filter.mp hu).2.1
    simp only [dir, Prod.swap_prod_mk] at eq
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> grind
  · rintro ⟨x,y⟩ h
    have same : CSS.block l x = CSS.block l y ↔ CSS.block r x = CSS.block r y := by
      rw [CSS.block_iff, CSS.block_iff, hl, hr]
    rcases mem_union.mp h with h | h
    · obtain ⟨h, g⟩ := mem_sdiff.mp h
      obtain ⟨a, b⟩ := mem_filter.mp h
      have lb : CSS.block l y < CSS.block l x := b
      have rb : CSS.block r x < CSS.block r y :=
        lt_of_le_of_ne (le_of_not_gt fun h => g (mem_filter.mpr ⟨a,h⟩))
          (fun e => (ne_of_gt lb) (same.mpr e))
      exact ⟨(y,x), mem_filter.mpr ⟨mem_univ _, lb, rb, Ne.symm (H.diff a)⟩,
        by simp [dir, H.orient x y a]⟩
    · obtain ⟨h, g⟩ := mem_sdiff.mp h
      obtain ⟨a, b⟩ := mem_filter.mp h
      have rb : CSS.block r y < CSS.block r x := b
      have lb : CSS.block l x < CSS.block l y :=
        lt_of_le_of_ne (le_of_not_gt fun h => g (mem_filter.mpr ⟨a,h⟩))
          (fun e => (ne_of_gt rb) (same.mp e))
      exact ⟨(x,y), mem_filter.mpr ⟨mem_univ _, lb, rb, H.diff a⟩, by simp [dir, a]⟩

theorem CSS.sign (H : CSS.Graph p A) (h : CSS.minimal p univ f)
    {l r : CSS.Label n} (hl : CSS.mate l = f) (hr : CSS.mate r = f) :
    (-1 : ℤ) ^ (CSS.back A l).card = (-1 : ℤ) ^ (CSS.back A r).card := by
  have e := CSS.reverse_even h hl hr
  rw [CSS.changed H hl hr] at e
  have a := card_sdiff_add_card_inter (CSS.back A l) (CSS.back A r)
  have b := card_sdiff_add_card_inter (CSS.back A r) (CSS.back A l)
  rw [inter_comm] at b
  have sq (k : ℕ) : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
    simp
  rw [sq, sq (CSS.back A r).card]
  congr 1
  omega

def CSS.exchange (e : CSS.Arc n) (l : CSS.Label n) : CSS.Label n :=
  (Equiv.swap e.1 e.2).trans l

theorem CSS.exchange_inv (e : CSS.Arc n) : Function.Involutive (CSS.exchange e) := by
  intro l
  ext x
  simp [CSS.exchange]

theorem CSS.exchange_blocks {e : CSS.Arc n} (he : e ∈ CSS.inner A f)
    {l : CSS.Label n} (hl : CSS.mate l = f) (x : Fin n) :
    CSS.block (CSS.exchange e l) x = CSS.block l x := by
  have eq := (CSS.block_iff l e.1 e.2).mpr (Or.inr ((congrFun hl e.1).trans (mem_filter.mp he).2))
  change CSS.block l (Equiv.swap e.1 e.2 x) = _
  by_cases a : x = e.1
  · rw [a, Equiv.swap_apply_left, eq]
  by_cases b : x = e.2
  · rw [b, Equiv.swap_apply_right, eq]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem CSS.exchange_fiber {e : CSS.Arc n} (he : e ∈ CSS.inner A f)
    {l : CSS.Label n} (hl : l ∈ CSS.fiber f) : CSS.exchange e l ∈ CSS.fiber f := by
  rw [CSS.mem_fiber] at hl ⊢
  funext x
  have h (y : Fin n) : x = y ∨ CSS.mate (CSS.exchange e l) x = y ↔ x = y ∨ f x = y := by
    rw [← CSS.block_iff, CSS.exchange_blocks he hl, CSS.exchange_blocks he hl,
      CSS.block_iff, hl]
  by_cases a : x = f x
  · rcases (h (CSS.mate (CSS.exchange e l) x)).mp (Or.inr rfl) with b | b
    · exact b.symm.trans a
    · exact b.symm
  exact ((h (f x)).mpr (Or.inr rfl)).resolve_left a

theorem CSS.different (H : CSS.Graph p A) {e d : CSS.Arc n}
    (he : e ∈ CSS.inner A f) (hd : d ∈ CSS.inner A f) (ne : d ≠ e)
    (hf : CSS.matching f) (l : CSS.Label n) :
    CSS.exchange e l d.2 < CSS.exchange e l d.1 ↔ l d.2 < l d.1 := by
  obtain ⟨x,y⟩ := e
  obtain ⟨u,v⟩ := d
  obtain ⟨ha, hxy⟩ := mem_filter.mp he
  obtain ⟨hb, huv⟩ := mem_filter.mp hd
  change f x = y at hxy
  change f u = v at huv
  subst y
  subst v
  have nx : u ≠ x := by intro h; exact ne (by rw [h])
  have ny : u ≠ f x := by
    intro h
    rw [h, hf.1 x] at hb
    exact H.orient _ _ ha hb
  have fx : f u ≠ x := fun h => ny (hf.1.injective (h.trans (hf.1 x).symm))
  have fy : f u ≠ f x := fun h => nx (hf.1.injective h)
  simp [CSS.exchange, Equiv.swap_apply_of_ne_of_ne nx ny, Equiv.swap_apply_of_ne_of_ne fx fy]

def CSS.desc (D : Finset (CSS.Arc n)) (l : CSS.Label n) :=
  (D.filter fun e => l e.2 < l e.1).card

theorem CSS.exchange_rest (H : CSS.Graph p A) {e : CSS.Arc n} (he : e ∈ CSS.inner A f)
    {D : Finset (CSS.Arc n)} (sub : D ⊆ CSS.inner A f) (out : e ∉ D)
    {l : CSS.Label n} (hl : CSS.mate l = f) :
    (CSS.back A (CSS.exchange e l)).card + CSS.desc D (CSS.exchange e l) =
    (CSS.back A l).card + CSS.desc D l := by
  have hf : CSS.matching f := hl ▸ CSS.mate_matching l
  simp only [CSS.back, CSS.desc, CSS.exchange_blocks he hl]
  congr 2
  exact filter_congr fun d hd => CSS.different H he (sub hd) (fun h => out (h ▸ hd)) hf l

noncomputable def CSS.term (A D : Finset (CSS.Arc n)) (l : CSS.Label n) : Polynomial ℤ :=
  X ^ ((CSS.back A l).card + CSS.desc D l)

theorem CSS.insert_term {e : CSS.Arc n} {D : Finset (CSS.Arc n)}
    (out : e ∉ D) (l : CSS.Label n) :
    CSS.term A (insert e D) l =
      CSS.term A D l * (if l e.2 < l e.1 then X else 1) := by
  unfold CSS.term CSS.desc
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => out (mem_filter.mp h).1), ← add_assoc, pow_succ]
  · rw [mul_one]

theorem CSS.pair_terms (H : CSS.Graph p A) {e : CSS.Arc n} (he : e ∈ CSS.inner A f)
    {D : Finset (CSS.Arc n)} (sub : D ⊆ CSS.inner A f) (out : e ∉ D)
    {l : CSS.Label n} (hl : l ∈ CSS.fiber f) :
    CSS.term A (insert e D) l + CSS.term A (insert e D) (CSS.exchange e l) =
      CSS.term A D l * (X+1) := by
  have hs : CSS.term A D (CSS.exchange e l) = CSS.term A D l := by
    unfold CSS.term
    rw [CSS.exchange_rest H he sub out ((CSS.mem_fiber _ _).mp hl)]
  rw [CSS.insert_term out, CSS.insert_term out, hs, ← mul_add]
  have ne : l e.1 ≠ l e.2 :=
    fun h => H.diff (mem_filter.mp he).1 (congrArg p (l.injective h))
  simp only [CSS.exchange, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rcases lt_or_gt_of_ne ne with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), add_comm (1 : Polynomial ℤ)]
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h)]

theorem CSS.extract (H : CSS.Graph p A) {D : Finset (CSS.Arc n)} (sub : D ⊆ CSS.inner A f) :
    (∑ l ∈ CSS.fiber f, CSS.term A D l) * 2 ^ D.card =
      (∑ l ∈ CSS.fiber f, (X : Polynomial ℤ) ^ (CSS.back A l).card) * (X+1)^D.card := by
  induction D using Finset.induction_on with
  | empty => simp [CSS.term, CSS.desc]
  | @insert e D out ih =>
    obtain ⟨he, hs⟩ := insert_subset_iff.mp sub
    have reindex : (∑ l ∈ CSS.fiber f, CSS.term A (insert e D) l) =
        ∑ l ∈ CSS.fiber f, CSS.term A (insert e D) (CSS.exchange e l) := by
      symm
      apply sum_bij (fun l _ => CSS.exchange e l)
      · exact fun _ hl => CSS.exchange_fiber he hl
      · exact fun _ _ _ _ h => (CSS.exchange_inv e).injective h
      · exact fun l hl => ⟨_, CSS.exchange_fiber he hl, CSS.exchange_inv e l⟩
      · exact fun _ _ => rfl
    have two : (∑ l ∈ CSS.fiber f, CSS.term A (insert e D) l) * 2 =
        (∑ l ∈ CSS.fiber f, CSS.term A D l) * (X+1) := by
      rw [mul_two]
      nth_rw 2 [reindex]
      rw [← sum_add_distrib, sum_mul]
      exact sum_congr rfl fun l hl => CSS.pair_terms H he hs out hl
    rw [card_insert_of_notMem out, pow_succ' (2 : Polynomial ℤ), ← mul_assoc, two,
      pow_succ (X+1), ← mul_assoc, ← ih hs]
    ac_rfl

theorem CSS.split_arcs (H : CSS.Graph p A) {l : CSS.Label n} (hl : CSS.mate l = f) :
    CSS.desc A l = (CSS.back A l).card + CSS.desc (CSS.inner A f) l := by
  have eq : (A.filter fun e => l e.2 < l e.1) = CSS.back A l ∪
      ((CSS.inner A f).filter fun e => l e.2 < l e.1) := by
    ext ⟨x,y⟩
    simp only [mem_filter, CSS.back, CSS.inner, mem_union]
    by_cases h : (x,y) ∈ A
    · have ne : x ≠ y := fun e => H.diff h (congrArg p e)
      have same := CSS.block_iff l x y
      rw [hl, or_iff_right ne] at same
      simp only [h, true_and, ← same, CSS.block]
      omega
    · simp [h]
  have dis : Disjoint (CSS.back A l)
      ((CSS.inner A f).filter fun e => l e.2 < l e.1) := by
    apply disjoint_left.mpr
    intro e h g
    have he := (mem_filter.mp (mem_filter.mp g).1).2
    have same := CSS.block_mate hl e.1
    rw [he] at same
    exact (ne_of_lt (mem_filter.mp h).2) same
  unfold CSS.desc
  rw [eq, card_union_of_disjoint dis]

noncomputable def CSS.quotient (p : Fin n → Fin m) (A : Finset (CSS.Arc n))
    (f : Fin n → Fin n) : Polynomial ℤ :=
  (∑ l ∈ CSS.fiber f, X ^ (CSS.back A l).card) *
    2 ^ (A.card - (CSS.inner A f).card) *
    (X+1)^((CSS.inner A f).card - CSS.oddParts p / 2)

theorem CSS.factor (H : CSS.Graph p A) (hf : CSS.matching f) :
    (∑ l ∈ CSS.fiber f, (X : Polynomial ℤ) ^ CSS.desc A l) * 2^A.card =
      CSS.quotient p A f * (X+1)^(CSS.oddParts p / 2) := by
  have he : (∑ l ∈ CSS.fiber f, (X : Polynomial ℤ) ^ CSS.desc A l) =
      ∑ l ∈ CSS.fiber f, CSS.term A (CSS.inner A f) l :=
    sum_congr rfl fun l hl => by rw [CSS.split_arcs H ((CSS.mem_fiber _ _).mp hl), CSS.term]
  have le : (CSS.inner A f).card ≤ A.card := card_le_card (filter_subset _ _)
  have e : (2 : Polynomial ℤ)^A.card =
      2^(CSS.inner A f).card * 2^(A.card - (CSS.inner A f).card) := by
    rw [← pow_add, Nat.add_sub_of_le le]
  rw [he, e, ← mul_assoc, CSS.extract H (Subset.refl _), CSS.quotient,
    mul_assoc _ ((X+1)^(_ - _)) _, ← pow_add, Nat.sub_add_cancel (CSS.threshold H hf).1]
  ac_rfl

noncomputable def CSS.allMatch (n : ℕ) :=
  (univ : Finset (Fin n → Fin n)).filter CSS.matching

theorem CSS.decompose (H : CSS.Graph p A) :
    completeMultipartiteEulerianPolynomial A * 2^A.card =
      (∑ f ∈ CSS.allMatch n, CSS.quotient p A f) * (X+1)^(CSS.oddParts p / 2) := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := CSS.allMatch n) (g := CSS.mate)
    (fun l _ => mem_filter.mpr ⟨mem_univ _, CSS.mate_matching l⟩)
    (fun l => (X : Polynomial ℤ) ^ CSS.desc A l)
  change (∑ l, (X : Polynomial ℤ) ^ CSS.desc A l) * _ = _
  rw [← h, sum_mul, sum_mul]
  exact sum_congr rfl fun f hf => CSS.factor H (mem_filter.mp hf).2

noncomputable def CSS.choice (A : Finset (CSS.Arc n)) (f : Fin n → Fin n) : ℕ :=
  if h : (CSS.fiber f).Nonempty then (CSS.back A h.choose).card else 0

theorem CSS.eval_min (H : CSS.Graph p A) (h : CSS.minimal p univ f) :
    (CSS.quotient p A f).eval (-1) =
      (CSS.weight n : ℤ) * (-1 : ℤ) ^ CSS.choice A f *
        2 ^ (A.card - CSS.oddParts p / 2) := by
  have hf : CSS.matching f := ⟨h.1, fun x y => h.2.2.1 x (mem_univ _) y (mem_univ _)⟩
  have eq := (CSS.threshold H hf).2.mpr h
  have hn : (CSS.fiber f).Nonempty := card_pos.mp (by rw [CSS.fiber_size hf]; exact CSS.weight_pos n)
  have sg (l : CSS.Label n) (hl : l ∈ CSS.fiber f) :
      (-1 : ℤ) ^ (CSS.back A l).card = (-1 : ℤ) ^ CSS.choice A f := by
    rw [CSS.choice, dite_eq_left hn]
    exact CSS.sign H h ((CSS.mem_fiber _ _).mp hl) ((CSS.mem_fiber _ _).mp hn.choose_spec)
  simp only [CSS.quotient, eq, Nat.sub_self, pow_zero, mul_one, eval_mul, eval_pow,
    eval_finsetSum, eval_X, eval_ofNat]
  rw [sum_congr rfl sg, sum_const, CSS.fiber_size hf, nsmul_eq_mul]

theorem CSS.nonvanish (H : CSS.Graph p A) :
    (∑ f ∈ CSS.allMatch n, CSS.quotient p A f).eval (-1) ≠ 0 := by
  have sub : CSS.configs p univ ⊆ CSS.allMatch n := by
    intro f hf
    have h := (mem_filter.mp hf).2
    exact mem_filter.mpr ⟨mem_univ _, h.1, fun x y => h.2.2.1 x (mem_univ _) y (mem_univ _)⟩
  have vanish (f : Fin n → Fin n) (hf : f ∈ CSS.allMatch n)
      (ho : f ∉ CSS.configs p univ) : (CSS.quotient p A f).eval (-1) = 0 := by
    obtain ⟨le, eq⟩ := CSS.threshold H (mem_filter.mp hf).2
    have ne : (CSS.inner A f).card ≠ CSS.oddParts p / 2 :=
      fun e => ho (mem_filter.mpr ⟨mem_univ _, eq.mp e⟩)
    have pos : (CSS.inner A f).card - CSS.oddParts p / 2 ≠ 0 := by omega
    simp [CSS.quotient, zero_pow pos]
  rw [eval_finsetSum, ← sum_subset sub vanish]
  have he (f : Fin n → Fin n) (hf : f ∈ CSS.configs p univ) :=
    CSS.eval_min H (f := f) (mem_filter.mp hf).2
  rw [sum_congr rfl he, ← sum_mul, ← mul_sum]
  have ho : Odd (CSS.configs p univ).card := Nat.odd_iff.mpr (CSS.odd_configs p univ)
  have hw : (CSS.weight n : ℤ) ≠ 0 := by exact_mod_cast (CSS.weight_pos n).ne'
  exact mul_ne_zero (mul_ne_zero hw (CSS.odd_sign_sum _ _ ho)) (pow_ne_zero _ (by decide))

theorem wishpool_solution : wishpool_target_prop := by
  intro n m p A _ complete orient
  have H : CSS.Graph p A := ⟨complete, orient⟩
  have h := CSS.exact_order _ _ _ (CSS.decompose H) (CSS.nonvanish H)
  have hn : completeMultipartiteEulerianPolynomial A * 2 ^ A.card ≠ 0 := by
    rw [CSS.decompose H]
    refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
    · intro e
      exact CSS.nonvanish H (by rw [e, eval_zero])
    · simpa using (X_sub_C_ne_zero (-1 : ℤ))
  have h2 : rootMultiplicity (-1 : ℤ) ((2 : Polynomial ℤ) ^ A.card) = 0 := by
    apply rootMultiplicity_eq_zero
    simp [Polynomial.IsRoot]
  rw [rootMultiplicity_mul hn, h2, add_zero] at h
  exact h
