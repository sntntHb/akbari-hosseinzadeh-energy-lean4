/-
  Formal Verification of Combinatorial, Structural, and Ordered-Field Spectral
  Algebraic Core for the Akbari-Hosseinzadeh Energy Conjecture (2020)
  [arXiv:2305.10290, Section 17, Conjecture `conj:energy-max-min-degrees`]

  Pure Lean 4 (v4.36.0) core, zero external imports, standard axioms only.
-/

-- ============================================================================
-- PART 1: Finite Simple Graphs, Complement, Degrees, and Twin-Row Singularity
-- ============================================================================

structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

namespace SGraph

def compl {n : Nat} (G : SGraph n) : SGraph n where
  adj u v := if u == v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, G.symm u v]
  irrefl u := by simp

def countList {n : Nat} (p : Fin n → Bool) : List (Fin n) → Nat
  | [] => 0
  | w :: ws => (if p w then 1 else 0) + countList p ws

def deg {n : Nat} (G : SGraph n) (v : Fin n) : Nat :=
  countList (fun w => G.adj v w) (List.finRange n)

def adjInt {n : Nat} (G : SGraph n) (u v : Fin n) : Int :=
  if G.adj u v then 1 else 0

def sumFinList {n : Nat} (f : Fin n → Int) : List (Fin n) → Int
  | [] => 0
  | w :: ws => f w + sumFinList f ws

def matVecMul {n : Nat} (M : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) : Int :=
  sumFinList (fun j => M i j * x j) (List.finRange n)

def IsSingular (n : Nat) (G : SGraph n) : Prop :=
  ∃ x : Fin n → Int, (∃ i : Fin n, x i ≠ 0) ∧ (∀ i : Fin n, matVecMul (adjInt G) x i = 0)

def IsComplete {n : Nat} (G : SGraph n) : Prop :=
  ∀ u v : Fin n, u ≠ v → G.adj u v = true

theorem countList_compl_nodup {n : Nat} (G : SGraph n) (v : Fin n) :
    ∀ ws : List (Fin n), ws.Nodup →
      countList (fun w => (compl G).adj v w) ws + countList (fun w => G.adj v w) ws +
        (if v ∈ ws then 1 else 0) = ws.length := by
  intro ws hnd
  induction ws with
  | nil => simp [countList]
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hw_notin, hnd_ws⟩
    have ih' := ih hnd_ws
    simp only [countList, List.mem_cons, List.length_cons]
    by_cases hwv : w = v
    · subst hwv
      have h1 : G.adj w w = false := G.irrefl w
      have h2 : (compl G).adj w w = false := (compl G).irrefl w
      have h3 : ¬ (w ∈ ws) := hw_notin
      simp [h1, h2, h3] at ih' ⊢
      omega
    · have hne : v ≠ w := Ne.symm hwv
      have hbeq : (v == w) = false := beq_false_of_ne hne
      have hc : (compl G).adj v w = !(G.adj v w) := by
        show (if (v == w) = true then false else !(G.adj v w)) = !(G.adj v w)
        rw [hbeq]
        rfl
      have hmem : (v = w ∨ v ∈ ws) ↔ v ∈ ws := by
        constructor
        · intro h; rcases h with h | h; exact absurd h hne; exact h
        · intro h; exact Or.inr h
      have hc' :
          (if (compl G).adj v w = true then 1 else 0) + (if G.adj v w = true then 1 else 0) = 1 := by
        rw [hc]
        cases G.adj v w <;> rfl
      have hm' : (if v = w ∨ v ∈ ws then 1 else 0) = (if v ∈ ws then 1 else 0) := by
        simp [hmem]
      omega

theorem deg_plus_compl {n : Nat} (G : SGraph n) (v : Fin n) :
    (compl G).deg v + G.deg v + 1 = n := by
  unfold deg
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  have hlen : (List.finRange n).length = n := List.length_finRange
  have h := countList_compl_nodup G v (List.finRange n) hnd
  simp [hmem, hlen] at h
  exact h

theorem sumFinList_twin {n : Nat} (f : Fin n → Int) (u v : Fin n) (huv : u ≠ v) :
    ∀ ws : List (Fin n), ws.Nodup →
      sumFinList (fun j => f j * (if j == u then 1 else if j == v then (-1 : Int) else 0)) ws =
        (if u ∈ ws then f u else 0) - (if v ∈ ws then f v else 0) := by
  intro ws hnd
  induction ws with
  | nil => simp [sumFinList]
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hw_notin, hnd_ws⟩
    have ih' := ih hnd_ws
    simp only [sumFinList, List.mem_cons]
    by_cases hwu : w = u
    · subst hwu
      have hwv : (w == v) = false := beq_false_of_ne huv
      have hun : ¬ (w ∈ ws) := hw_notin
      have hv_eq : (v = w ∨ v ∈ ws) ↔ v ∈ ws := by
        constructor
        · intro h; rcases h with h | h; exact absurd h.symm huv; exact h
        · intro h; exact Or.inr h
      rw [ih']
      simp [hun, hv_eq]
      omega
    · by_cases hwv : w = v
      · subst hwv
        have hwu' : (w == u) = false := beq_false_of_ne (Ne.symm huv)
        have hvn : ¬ (w ∈ ws) := hw_notin
        have hu_eq : (u = w ∨ u ∈ ws) ↔ u ∈ ws := by
          constructor
          · intro h; rcases h with h | h; exact absurd h huv; exact h
          · intro h; exact Or.inr h
        rw [ih']
        simp [hwu', hvn, hu_eq]
        omega
      · have hbu : (w == u) = false := beq_false_of_ne hwu
        have hbv : (w == v) = false := beq_false_of_ne hwv
        have hu_eq : (u = w ∨ u ∈ ws) ↔ u ∈ ws := by
          constructor
          · intro h; rcases h with h | h; exact absurd h.symm hwu; exact h
          · intro h; exact Or.inr h
        have hv_eq : (v = w ∨ v ∈ ws) ↔ v ∈ ws := by
          constructor
          · intro h; rcases h with h | h; exact absurd h.symm hwv; exact h
          · intro h; exact Or.inr h
        rw [ih']
        simp [hbu, hbv, hu_eq, hv_eq]

theorem twin_rows_singular {n : Nat} (G : SGraph n) (u v : Fin n) (huv : u ≠ v)
    (hnon : G.adj u v = false)
    (htwin : ∀ w : Fin n, w ≠ u → w ≠ v → G.adj u w = G.adj v w) :
    IsSingular n G := by
  let x : Fin n → Int := fun j => if j == u then 1 else if j == v then -1 else 0
  refine ⟨x, ⟨u, ?_⟩, ?_⟩
  · simp [x]
  · intro i
    unfold matVecMul
    have hsum := sumFinList_twin (fun j => adjInt G i j) u v huv (List.finRange n) (List.nodup_finRange n)
    have hu_mem : u ∈ List.finRange n := List.mem_finRange u
    have hv_mem : v ∈ List.finRange n := List.mem_finRange v
    simp only [x]
    rw [hsum]
    simp only [hu_mem, hv_mem, ↓reduceIte]
    have hij : adjInt G i u = adjInt G i v := by
      unfold adjInt
      have hG : G.adj i u = G.adj i v := by
        by_cases hiu : i = u
        · subst hiu
          rw [G.irrefl i, hnon]
        · by_cases hiv : i = v
          · subst hiv
            rw [G.irrefl i, G.symm i u, hnon]
          · rw [G.symm i u, G.symm i v]
            exact htwin i hiu hiv
      rw [hG]
    rw [hij]
    omega

theorem countList_pos_of_mem {n : Nat} (p : Fin n → Bool) (v : Fin n) :
    ∀ ws : List (Fin n), v ∈ ws → p v = true → 1 ≤ countList p ws := by
  intro ws hv hpv
  induction ws with
  | nil => simp at hv
  | cons b bs ih =>
    simp only [countList]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv_bs
    · simp [hpv]
    · have h1 := ih hv_bs
      cases p b <;> simp <;> omega

theorem countList_le_one_eq {n : Nat} (p : Fin n → Bool) (v : Fin n) :
    ∀ ws : List (Fin n), ws.Nodup → v ∈ ws → p v = true → countList p ws = 1 →
      ∀ w ∈ ws, w ≠ v → p w = false := by
  intro ws hnd hv hpv hcnt w hw hwnv
  induction ws with
  | nil => simp at hw
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_notin, hnd_as⟩
    simp only [countList] at hcnt
    simp only [List.mem_cons] at hv hw
    by_cases hav : a = v
    · subst hav
      rcases hw with rfl | hw_as
      · exact absurd rfl hwnv
      · have hzero : countList p as = 0 := by simp [hpv] at hcnt; omega
        have hfalse : ∀ z ∈ as, p z = false := by
          clear ih hw_as ha_notin hnd_as hcnt hpv hv
          induction as with
          | nil => intro z hz; simp at hz
          | cons b bs ihb =>
            intro z hz
            simp only [countList] at hzero
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz_bs
            · cases hpb : p z <;> simp [hpb] at hzero
              rfl
            · exact ihb (by cases hpb : p b <;> simp [hpb] at hzero <;> first | exact hzero | omega) z hz_bs
        exact hfalse w hw_as
    · have hv_as : v ∈ as := by
        rcases hv with h | h
        · exact absurd h.symm hav
        · exact h
      have hcnt_pos : 1 ≤ countList p as := countList_pos_of_mem p v as hv_as hpv
      have hpa : p a = false := by
        cases hpa' : p a
        · rfl
        · simp [hpa'] at hcnt; omega
      have hcnt_as : countList p as = 1 := by simp [hpa] at hcnt; omega
      rcases hw with rfl | hw_as
      · exact hpa
      · exact ih hnd_as hv_as hcnt_as hw_as

theorem compl_unit_edge_singular {n : Nat} (G : SGraph n) (u v : Fin n) (huv : u ≠ v)
    (hc_uv : (compl G).adj u v = true)
    (hdu : (compl G).deg u = 1) (hdv : (compl G).deg v = 1) :
    IsSingular n G := by
  have h_adj_uv : G.adj u v = false := by
    have hc_uv' := hc_uv
    simp [compl] at hc_uv'
    exact hc_uv'.2
  have hc_vu : (compl G).adj v u = true := by rw [(compl G).symm v u]; exact hc_uv
  have htwin : ∀ w : Fin n, w ≠ u → w ≠ v → G.adj u w = G.adj v w := by
    intro w hwu hwv
    have hcuw : (compl G).adj u w = false :=
      countList_le_one_eq (fun z => (compl G).adj u z) v (List.finRange n)
        (List.nodup_finRange n) (List.mem_finRange v) hc_uv hdu w (List.mem_finRange w) hwv
    have hcvw : (compl G).adj v w = false :=
      countList_le_one_eq (fun z => (compl G).adj v z) u (List.finRange n)
        (List.nodup_finRange n) (List.mem_finRange u) hc_vu hdv w (List.mem_finRange w) hwu
    simp [compl] at hcuw hcvw
    rw [hcuw (Ne.symm hwu), hcvw (Ne.symm hwv)]
  exact twin_rows_singular G u v huv h_adj_uv htwin

end SGraph

-- ============================================================================
-- PART 2: Ordered-Field Spectral Algebra & Energy Lower Bound Identities
-- ============================================================================

structure OrdField where
  F : Type
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  neg : F → F
  zero : F
  one : F
  le : F → F → Prop
  lt : F → F → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  sub_def : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one

namespace OrdField

def natToF (K : OrdField) : Nat → K.F
  | 0 => K.zero
  | k + 1 => K.add (natToF K k) K.one

def sumPairsX (K : OrdField) : List (K.F × K.F) → K.F
  | [] => K.zero
  | (x, _) :: rest => K.add x (sumPairsX K rest)

def sumPairsSq (K : OrdField) : List (K.F × K.F) → K.F
  | [] => K.zero
  | (x, _) :: rest => K.add (K.mul x x) (sumPairsSq K rest)

def sumPairsL (K : OrdField) : List (K.F × K.F) → K.F
  | [] => K.zero
  | (_, l) :: rest => K.add l (sumPairsL K rest)

section Algebra

variable (K : OrdField)

local infixl:65 " ₊ " => K.add
local infixl:65 " ₋ " => K.sub
local infixl:70 " ⬝ " => K.mul
local prefix:75 "₋" => K.neg
local notation "₀" => K.zero
local notation "₁" => K.one
local infixl:50 " ≤' " => K.le

theorem add_zero (a : K.F) : a ₊ ₀ = a := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (a : K.F) : a ⬝ ₁ = a := by
  rw [K.mul_comm, K.one_mul]

theorem add_mul (a b c : K.F) : (a ₊ b) ⬝ c = a ⬝ c ₊ b ⬝ c := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

theorem add_left_comm (a b c : K.F) : a ₊ (b ₊ c) = b ₊ (a ₊ c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem add_right_comm (a b c : K.F) : (a ₊ b) ₊ c = (a ₊ c) ₊ b := by
  rw [K.add_assoc, K.add_comm b c, ← K.add_assoc]

theorem mul_zero (a : K.F) : a ⬝ ₀ = ₀ := by
  have h2 : a ⬝ (₀ ₊ ₀) = a ⬝ ₀ ₊ a ⬝ ₀ := K.mul_add a ₀ ₀
  rw [K.zero_add] at h2
  have h3 := congrArg (fun z => z ₊ ₋(a ⬝ ₀)) h2
  change (a ⬝ ₀) ₊ ₋(a ⬝ ₀) = (a ⬝ ₀ ₊ a ⬝ ₀) ₊ ₋(a ⬝ ₀) at h3
  rw [K.add_neg, K.add_assoc, K.add_neg, add_zero K] at h3
  exact h3.symm

theorem neg_mul (a b : K.F) : (₋a) ⬝ b = ₋(a ⬝ b) := by
  have h : a ⬝ b ₊ (₋a) ⬝ b = ₀ := by
    rw [← add_mul K, K.add_neg, K.mul_comm, mul_zero K]
  have h2 := congrArg (fun z => ₋(a ⬝ b) ₊ z) h
  change ₋(a ⬝ b) ₊ (a ⬝ b ₊ (₋a) ⬝ b) = ₋(a ⬝ b) ₊ ₀ at h2
  rw [← K.add_assoc, K.add_comm (₋(a ⬝ b)) (a ⬝ b), K.add_neg, K.zero_add, add_zero K] at h2
  exact h2

theorem mul_neg (a b : K.F) : a ⬝ (₋b) = ₋(a ⬝ b) := by
  rw [K.mul_comm, neg_mul K, K.mul_comm]

theorem neg_add (a b : K.F) : ₋(a ₊ b) = ₋a ₊ ₋b := by
  have h : (a ⬝ ₁ ₊ b ⬝ ₁) ₊ (₋a ₊ ₋b) = ₀ := by
    rw [mul_one K, mul_one K, K.add_assoc, ← K.add_assoc b (₋a) (₋b), K.add_comm b (₋a),
      K.add_assoc (₋a) b (₋b), K.add_neg, add_zero K, K.add_neg]
  rw [mul_one K, mul_one K] at h
  have h2 := congrArg (fun z => ₋(a ₊ b) ₊ z) h
  change ₋(a ₊ b) ₊ ((a ₊ b) ₊ (₋a ₊ ₋b)) = ₋(a ₊ b) ₊ ₀ at h2
  rw [← K.add_assoc, K.add_comm (₋(a ₊ b)) (a ₊ b), K.add_neg, K.zero_add, add_zero K] at h2
  exact h2.symm

theorem neg_neg (a : K.F) : ₋(₋a) = a := by
  have h : ₋a ₊ a = ₀ := by rw [K.add_comm, K.add_neg]
  have h2 := congrArg (fun z => ₋(₋a) ₊ z) h
  change ₋(₋a) ₊ (₋a ₊ a) = ₋(₋a) ₊ ₀ at h2
  rw [← K.add_assoc, K.add_comm (₋(₋a)) (₋a), K.add_neg, K.zero_add, add_zero K] at h2
  exact h2.symm

theorem mul_sub (a b c : K.F) : a ⬝ (b ₋ c) = a ⬝ b ₋ a ⬝ c := by
  rw [K.sub_def, K.mul_add, mul_neg K, K.sub_def]

theorem sub_mul (a b c : K.F) : (a ₋ b) ⬝ c = a ⬝ c ₋ b ⬝ c := by
  rw [K.sub_def, add_mul K, neg_mul K, K.sub_def]

theorem le_iff_sub_nonneg (a b : K.F) : a ≤' b ↔ ₀ ≤' (b ₋ a) := by
  constructor
  · intro h
    have h1 := K.add_le_add_left a b (₋a) h
    rw [K.add_comm (₋a) a, K.add_neg, K.add_comm (₋a) b, ← K.sub_def] at h1
    exact h1
  · intro h
    have h1 := K.add_le_add_left ₀ (b ₋ a) a h
    rw [add_zero K, K.sub_def, K.add_comm b (₋a), ← K.add_assoc, K.add_neg, K.zero_add] at h1
    exact h1

theorem add_le_add (a b c d : K.F) (h1 : a ≤' b) (h2 : c ≤' d) : (a ₊ c) ≤' (b ₊ d) := by
  have hac : (a ₊ c) ≤' (b ₊ c) := by
    rw [K.add_comm a c, K.add_comm b c]
    exact K.add_le_add_left a b c h1
  have hbd : (b ₊ c) ≤' (b ₊ d) := K.add_le_add_left c d b h2
  exact K.le_trans (a ₊ c) (b ₊ c) (b ₊ d) hac hbd

theorem sub_le_sub_right (a b c : K.F) (h : a ≤' b) : (a ₋ c) ≤' (b ₋ c) := by
  rw [K.sub_def, K.sub_def, K.add_comm a (₋c), K.add_comm b (₋c)]
  exact K.add_le_add_left a b (₋c) h

theorem mul_le_mul_of_nonneg_left (a b c : K.F) (hc : ₀ ≤' c) (hab : a ≤' b) : (c ⬝ a) ≤' (c ⬝ b) := by
  rw [le_iff_sub_nonneg K] at hab ⊢
  rw [← mul_sub K]
  exact K.mul_nonneg c (b ₋ a) hc hab

-- Hong-Shu-Fang algebraic rearrangement:
theorem hsf_rearrange (lam1 delta twoM nMinus1 : K.F)
    (h : (lam1 ⬝ lam1 ₋ (delta ₋ ₁) ⬝ lam1) ≤' (twoM ₋ delta ⬝ nMinus1)) :
    (delta ⬝ (nMinus1 ₋ lam1) ₊ lam1) ≤' (twoM ₋ lam1 ⬝ lam1) := by
  rw [le_iff_sub_nonneg K] at h ⊢
  have hid :
      (twoM ₋ lam1 ⬝ lam1) ₋ (delta ⬝ (nMinus1 ₋ lam1) ₊ lam1) =
        (twoM ₋ delta ⬝ nMinus1) ₋ (lam1 ⬝ lam1 ₋ (delta ₋ ₁) ⬝ lam1) := by
    simp only [K.sub_def, mul_neg K, neg_mul K, neg_add K, neg_neg K, K.mul_add, add_mul K, K.one_mul]
    calc
      twoM ₊ ₋(lam1 ⬝ lam1) ₊ (₋(delta ⬝ nMinus1) ₊ delta ⬝ lam1 ₊ ₋lam1)
          = twoM ₊ (₋(lam1 ⬝ lam1) ₊ (₋(delta ⬝ nMinus1) ₊ (delta ⬝ lam1 ₊ ₋lam1))) := by
            rw [K.add_assoc twoM (₋(lam1 ⬝ lam1)), K.add_assoc (₋(delta ⬝ nMinus1)) (delta ⬝ lam1) (₋lam1)]
      _ = twoM ₊ (₋(delta ⬝ nMinus1) ₊ (₋(lam1 ⬝ lam1) ₊ (delta ⬝ lam1 ₊ ₋lam1))) := by
            congr 1
            rw [← K.add_assoc (₋(lam1 ⬝ lam1)) (₋(delta ⬝ nMinus1)),
                K.add_comm (₋(lam1 ⬝ lam1)) (₋(delta ⬝ nMinus1)),
                K.add_assoc (₋(delta ⬝ nMinus1)) (₋(lam1 ⬝ lam1))]
      _ = twoM ₊ ₋(delta ⬝ nMinus1) ₊ (₋(lam1 ⬝ lam1) ₊ (delta ⬝ lam1 ₊ ₋lam1)) := by
            rw [← K.add_assoc twoM (₋(delta ⬝ nMinus1))]
  rw [hid]
  exact h

-- Disconnected graph strict inequality step:
theorem disconnected_strict_ineq (e1 e2 D1 D2 d1 d2 maxD minD : K.F)
    (he1 : (D1 ₊ d1) ≤' e1) (he2 : (D2 ₊ d2) ≤' e2)
    (hD1 : ₁ ≤' D1) (hD2 : ₁ ≤' D2) (hd1 : ₁ ≤' d1) (hd2 : ₁ ≤' d2)
    (hmax : (maxD = D1 ∧ D2 ≤' D1) ∨ (maxD = D2 ∧ D1 ≤' D2))
    (hmin : (minD = d1 ∧ d1 ≤' d2) ∨ (minD = d2 ∧ d2 ≤' d1)) :
    (maxD ₊ minD ₊ (₁ ₊ ₁)) ≤' (e1 ₊ e2) := by
  have hsum : ((D1 ₊ d1) ₊ (D2 ₊ d2)) ≤' (e1 ₊ e2) := add_le_add K (D1 ₊ d1) e1 (D2 ₊ d2) e2 he1 he2
  have hbase : (maxD ₊ minD ₊ (₁ ₊ ₁)) ≤' ((D1 ₊ d1) ₊ (D2 ₊ d2)) := by
    have hD_part : (maxD ₊ ₁) ≤' (D1 ₊ D2) := by
      rcases hmax with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact K.add_le_add_left ₁ D2 maxD hD2
      · rw [K.add_comm D1 maxD]
        exact K.add_le_add_left ₁ D1 maxD hD1
    have hd_part : (minD ₊ ₁) ≤' (d1 ₊ d2) := by
      rcases hmin with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact K.add_le_add_left ₁ d2 minD hd2
      · rw [K.add_comm d1 minD]
        exact K.add_le_add_left ₁ d1 minD hd1
    have hcomb := add_le_add K (maxD ₊ ₁) (D1 ₊ D2) (minD ₊ ₁) (d1 ₊ d2) hD_part hd_part
    have hlhs : (maxD ₊ ₁) ₊ (minD ₊ ₁) = maxD ₊ minD ₊ (₁ ₊ ₁) := by
      rw [K.add_assoc maxD ₁ (minD ₊ ₁), K.add_comm ₁ (minD ₊ ₁), K.add_assoc minD ₁ ₁,
          ← K.add_assoc maxD minD (₁ ₊ ₁)]
    have hrhs : (D1 ₊ D2) ₊ (d1 ₊ d2) = (D1 ₊ d1) ₊ (D2 ₊ d2) := by
      rw [K.add_assoc D1 D2 (d1 ₊ d2), ← K.add_assoc D2 d1 d2, K.add_comm D2 d1,
          K.add_assoc d1 D2 d2, ← K.add_assoc D1 d1 (D2 ₊ d2)]
    rw [hlhs, hrhs] at hcomb
    exact hcomb
  exact K.le_trans _ _ _ hbase hsum

-- Summing pointwise tangent-secant inequality over a list of pairs (x, l):
theorem list_sum_tangent_bound (b : K.F) (ps : List (K.F × K.F))
    (hpw : ∀ p ∈ ps, ((₁ ₋ b) ₊ b ⬝ (p.1 ⬝ p.1) ₊ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ p.2) ≤' p.1) :
    (natToF K ps.length ⬝ (₁ ₋ b) ₊ b ⬝ sumPairsSq K ps ₊ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ sumPairsL K ps) ≤'
      sumPairsX K ps := by
  induction ps with
  | nil =>
    simp only [List.length_nil, natToF, sumPairsSq, sumPairsL, sumPairsX]
    rw [K.mul_comm ₀ (₁ ₋ b), mul_zero K, mul_zero K, mul_zero K, K.zero_add, K.zero_add]
    exact K.le_refl ₀
  | cons p rest ih =>
    have ih' := ih (fun q hq => hpw q (List.mem_cons_of_mem p hq))
    have hp := hpw p List.mem_cons_self
    have hcomb := add_le_add K _ _ _ _ hp ih'
    simp only [List.length_cons, natToF, sumPairsSq, sumPairsL, sumPairsX]
    have hlhs :
        ((natToF K rest.length ₊ ₁) ⬝ (₁ ₋ b) ₊ b ⬝ (p.1 ⬝ p.1 ₊ sumPairsSq K rest) ₊
          (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ (p.2 ₊ sumPairsL K rest)) =
        (((₁ ₋ b) ₊ b ⬝ (p.1 ⬝ p.1) ₊ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ p.2) ₊
          (natToF K rest.length ⬝ (₁ ₋ b) ₊ b ⬝ sumPairsSq K rest ₊
            (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ sumPairsL K rest)) := by
      rw [add_mul K, K.one_mul, K.mul_add b, K.mul_add (₁ ₋ (₁ ₊ ₁) ⬝ b)]
      let A := natToF K rest.length ⬝ (₁ ₋ b)
      let B := ₁ ₋ b
      let C := b ⬝ (p.1 ⬝ p.1)
      let D := b ⬝ sumPairsSq K rest
      let E := (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ p.2
      let F := (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ sumPairsL K rest
      change (A ₊ B) ₊ (C ₊ D) ₊ (E ₊ F) = (B ₊ C ₊ E) ₊ (A ₊ D ₊ F)
      calc
        A ₊ B ₊ (C ₊ D) ₊ (E ₊ F)
            = A ₊ (B ₊ C) ₊ D ₊ (E ₊ F) := by
              rw [K.add_assoc A B (C ₊ D), ← K.add_assoc B C D, ← K.add_assoc A (B ₊ C) D]
        _ = (B ₊ C) ₊ A ₊ D ₊ (E ₊ F) := by rw [K.add_comm A (B ₊ C)]
        _ = (B ₊ C) ₊ (A ₊ D) ₊ (E ₊ F) := by rw [K.add_assoc (B ₊ C) A D]
        _ = (B ₊ C) ₊ (A ₊ D ₊ (E ₊ F)) := by rw [K.add_assoc (B ₊ C) (A ₊ D) (E ₊ F)]
        _ = (B ₊ C) ₊ (E ₊ (A ₊ D ₊ F)) := by
              congr 1
              rw [← K.add_assoc (A ₊ D) E F, K.add_comm (A ₊ D) E, K.add_assoc E (A ₊ D) F]
        _ = (B ₊ C ₊ E) ₊ (A ₊ D ₊ F) := by
              rw [K.add_assoc (B ₊ C) E (A ₊ D ₊ F)]
    rw [hlhs]
    exact hcomb

-- Exact algebraic core identity for E(G) - (Delta + delta):
theorem energy_excess_identity (n1 lam1 b dH deltaH L : K.F) :
    ((lam1 ₊ n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) ₋
      (n1 ₊ n1 ₋ dH ₋ deltaH)) =
    (dH ₊ deltaH ₊ (b ⬝ (n1 ₋ ₁ ₋ dH) ₋ ₁) ⬝ (n1 ₋ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) := by
  have h1 :
      n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) =
        n1 ₊ (b ⬝ (n1 ₋ ₁ ₋ dH)) ⬝ (n1 ₋ lam1) := by
    have hnb : ₋(n1 ⬝ b) ₊ b ⬝ lam1 = ₋(b ⬝ (n1 ₋ lam1)) := by
      rw [mul_sub K, K.sub_def, neg_add K, neg_neg K, K.mul_comm n1 b]
    have hfact : b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1)) ₊ ₋(b ⬝ (n1 ₋ lam1)) =
        (b ⬝ (n1 ₋ dH) ₋ b) ⬝ (n1 ₋ lam1) := by
      rw [← K.mul_assoc b (n1 ₋ dH) (n1 ₋ lam1), ← neg_mul K b (n1 ₋ lam1),
          ← add_mul K (b ⬝ (n1 ₋ dH)) (₋b) (n1 ₋ lam1), ← K.sub_def]
    have hbd : b ⬝ (n1 ₋ dH) ₋ b = b ⬝ (n1 ₋ ₁ ₋ dH) := by
      have hb1 : b ⬝ (n1 ₋ dH) ₋ b = b ⬝ (n1 ₋ dH) ₋ b ⬝ ₁ := by rw [mul_one K]
      rw [hb1, ← mul_sub K]
      congr 1
      rw [K.sub_def (n1 ₋ dH) ₁, K.sub_def n1 dH, add_right_comm K n1 (₋dH) (₋₁),
          ← K.sub_def n1 ₁, ← K.sub_def (n1 ₋ ₁) dH]
    rw [mul_sub K, mul_one K, K.sub_def n1 (n1 ⬝ b), K.mul_add b ((n1 ₋ dH) ⬝ (n1 ₋ lam1)) lam1,
        K.add_assoc n1 (₋(n1 ⬝ b)), add_left_comm K (₋(n1 ⬝ b)) (b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1))) (b ⬝ lam1),
        hnb, hfact, hbd]
  have hcore :
      ((lam1 ₊ n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1)) ₋ (n1 ₊ n1 ₋ dH ₋ deltaH)) =
      (dH ₊ deltaH ₊ (b ⬝ (n1 ₋ ₁ ₋ dH) ₋ ₁) ⬝ (n1 ₋ lam1)) := by
    rw [K.add_assoc lam1 (n1 ⬝ (₁ ₋ b)), h1]
    let M := (b ⬝ (n1 ₋ ₁ ₋ dH)) ⬝ (n1 ₋ lam1)
    have hdiff : ((lam1 ₊ n1) ₋ (n1 ₊ n1 ₋ dH ₋ deltaH)) = (dH ₊ deltaH) ₋ (n1 ₋ lam1) := by
      simp only [K.sub_def, neg_add K, neg_neg K]
      rw [← K.add_assoc (lam1 ₊ n1), ← K.add_assoc (lam1 ₊ n1) (₋n1 ₊ ₋n1) dH,
          ← K.add_assoc (lam1 ₊ n1) (₋n1) (₋n1), K.add_assoc lam1 n1 (₋n1), K.add_neg, add_zero K,
          K.add_assoc (lam1 ₊ ₋n1) dH deltaH, K.add_comm (lam1 ₊ ₋n1) (dH ₊ deltaH),
          K.add_comm lam1 (₋n1)]
    have hR : (b ⬝ (n1 ₋ ₁ ₋ dH) ₋ ₁) ⬝ (n1 ₋ lam1) = M ₋ (n1 ₋ lam1) := by
      rw [sub_mul K, K.one_mul]
    rw [← K.add_assoc lam1 n1 M, K.sub_def ((lam1 ₊ n1) ₊ M) (n1 ₊ n1 ₋ dH ₋ deltaH),
        add_right_comm K (lam1 ₊ n1) M (₋(n1 ₊ n1 ₋ dH ₋ deltaH)),
        ← K.sub_def (lam1 ₊ n1) (n1 ₊ n1 ₋ dH ₋ deltaH), hdiff, hR,
        K.sub_def (dH ₊ deltaH) (n1 ₋ lam1), K.sub_def M (n1 ₋ lam1),
        K.add_assoc (dH ₊ deltaH) (₋(n1 ₋ lam1)) M, K.add_comm (₋(n1 ₋ lam1)) M]
  have hL :
      ((lam1 ₊ n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) ₋
        (n1 ₊ n1 ₋ dH ₋ deltaH)) =
      (((lam1 ₊ n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1)) ₋ (n1 ₊ n1 ₋ dH ₋ deltaH)) ₋
        (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) := by
    rw [K.sub_def _ ((₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L), K.sub_def _ (n1 ₊ n1 ₋ dH ₋ deltaH),
        add_right_comm K _ (₋((₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L)) (₋(n1 ₊ n1 ₋ dH ₋ deltaH)),
        ← K.sub_def _ (n1 ₊ n1 ₋ dH ₋ deltaH), ← K.sub_def _ ((₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L)]
  rw [hL, hcore]

theorem energy_excess_ge_psi (n1 lam1 twoM b dH deltaH L : K.F)
    (ps : List (K.F × K.F))
    (hlen : natToF K ps.length = n1)
    (hb : ₀ ≤' b) (h2b : ₀ ≤' (₁ ₋ (₁ ₊ ₁) ⬝ b))
    (hpw : ∀ p ∈ ps, ((₁ ₋ b) ₊ b ⬝ (p.1 ⬝ p.1) ₊ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ p.2) ≤' p.1)
    (hs2 : (twoM ₋ lam1 ⬝ lam1) ≤' sumPairsSq K ps)
    (hhsf : (lam1 ⬝ lam1 ₋ ((n1 ₋ dH) ₋ ₁) ⬝ lam1) ≤' (twoM ₋ (n1 ₋ dH) ⬝ n1))
    (hdet : (₋L) ≤' sumPairsL K ps) :
    (dH ₊ deltaH ₊ (b ⬝ (n1 ₋ ₁ ₋ dH) ₋ ₁) ⬝ (n1 ₋ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) ≤'
      ((lam1 ₊ sumPairsX K ps) ₋ (n1 ₊ n1 ₋ dH ₋ deltaH)) := by
  have hsum := list_sum_tangent_bound K b ps hpw
  rw [hlen] at hsum
  have hhsf' := hsf_rearrange K lam1 (n1 ₋ dH) twoM n1 hhsf
  have hsq : ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ≤' sumPairsSq K ps :=
    K.le_trans _ _ _ hhsf' hs2
  have hb_sq : (b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1)) ≤' (b ⬝ sumPairsSq K ps) :=
    mul_le_mul_of_nonneg_left K _ _ b hb hsq
  have hg_L : ((₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ (₋L)) ≤' ((₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ sumPairsL K ps) :=
    mul_le_mul_of_nonneg_left K _ _ (₁ ₋ (₁ ₊ ₁) ⬝ b) h2b hdet
  rw [mul_neg K] at hg_L
  have hmid :
      (n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₊ ₋((₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L)) ≤'
        (n1 ⬝ (₁ ₋ b) ₊ b ⬝ sumPairsSq K ps ₊ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ sumPairsL K ps) := by
    apply add_le_add K
    · exact K.add_le_add_left _ _ _ hb_sq
    · exact hg_L
  have hsum2 :
      (n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) ≤'
        sumPairsX K ps := by
    rw [K.sub_def]
    exact K.le_trans _ _ _ hmid hsum
  have hE :
      (lam1 ₊ n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) ≤'
        (lam1 ₊ sumPairsX K ps) := by
    have hE' := K.add_le_add_left _ _ lam1 hsum2
    have hassoc :
        (lam1 ₊ (n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L)) =
        (lam1 ₊ n1 ⬝ (₁ ₋ b) ₊ b ⬝ ((n1 ₋ dH) ⬝ (n1 ₋ lam1) ₊ lam1) ₋ (₁ ₋ (₁ ₊ ₁) ⬝ b) ⬝ L) := by
      simp only [K.sub_def, K.add_assoc]
    rw [← hassoc]
    exact hE'
  have hfin := sub_le_sub_right K _ _ (n1 ₊ n1 ₋ dH ₋ deltaH) hE
  rw [energy_excess_identity K n1 lam1 b dH deltaH L] at hfin
  exact hfin

end Algebra
end OrdField

-- ============================================================================
-- PART 3: Exhaustive Kernel Verification for n = 2 and n = 3
-- ============================================================================

theorem fin2_non_singular_is_complete :
    ∀ G : SGraph 2, SGraph.IsSingular 2 G ∨ SGraph.IsComplete G := by
  intro G
  let v0 : Fin 2 := ⟨0, by omega⟩
  let v1 : Fin 2 := ⟨1, by omega⟩
  by_cases h01 : G.adj v0 v1 = true
  · right
    intro u v huv
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl huv
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01
    | ⟨1, _⟩, ⟨0, _⟩ => rw [G.symm]; exact h01
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl huv
  · left
    have h01f : G.adj v0 v1 = false := by
      cases h : G.adj v0 v1
      · rfl
      · exact absurd h h01
    refine SGraph.twin_rows_singular G v0 v1 (by decide) h01f ?_
    intro w hw0 hw1
    match w with
    | ⟨0, _⟩ => exact absurd rfl hw0
    | ⟨1, _⟩ => exact absurd rfl hw1

theorem isolated_singular {n : Nat} (G : SGraph n) (v : Fin n)
    (hiso : ∀ j : Fin n, G.adj v j = false) : SGraph.IsSingular n G := by
  let x : Fin n → Int := fun j => if j == v then 1 else 0
  refine ⟨x, ⟨v, by simp [x]⟩, ?_⟩
  intro i
  unfold SGraph.matVecMul
  have hzero : ∀ ws : List (Fin n),
      SGraph.sumFinList (fun j => SGraph.adjInt G i j * x j) ws = 0 := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [SGraph.sumFinList]
      rw [ih]
      by_cases hwv : w = v
      · subst hwv
        have hiv : G.adj i w = false := by rw [G.symm i w]; exact hiso i
        simp [SGraph.adjInt, hiv, x]
      · simp [x, hwv]
  exact hzero (List.finRange n)

theorem fin3_non_singular_is_complete :
    ∀ G : SGraph 3, SGraph.IsSingular 3 G ∨ SGraph.IsComplete G := by
  intro G
  let v0 : Fin 3 := ⟨0, by omega⟩
  let v1 : Fin 3 := ⟨1, by omega⟩
  let v2 : Fin 3 := ⟨2, by omega⟩
  cases h01 : G.adj v0 v1 <;> cases h02 : G.adj v0 v2 <;> cases h12 : G.adj v1 v2
  · left
    refine SGraph.twin_rows_singular G v0 v1 (by decide) h01 ?_
    intro w hw0 hw1
    match w with
    | ⟨0, _⟩ => exact absurd rfl hw0
    | ⟨1, _⟩ => exact absurd rfl hw1
    | ⟨2, _⟩ => rw [h02, h12]
  · left
    refine isolated_singular G v0 ?_
    intro j
    match j with
    | ⟨0, _⟩ => exact G.irrefl v0
    | ⟨1, _⟩ => exact h01
    | ⟨2, _⟩ => exact h02
  · left
    refine isolated_singular G v1 ?_
    intro j
    match j with
    | ⟨0, _⟩ => rw [G.symm v1 v0]; exact h01
    | ⟨1, _⟩ => exact G.irrefl v1
    | ⟨2, _⟩ => exact h12
  · left
    refine SGraph.twin_rows_singular G v0 v1 (by decide) h01 ?_
    intro w hw0 hw1
    match w with
    | ⟨0, _⟩ => exact absurd rfl hw0
    | ⟨1, _⟩ => exact absurd rfl hw1
    | ⟨2, _⟩ => rw [h02, h12]
  · left
    refine isolated_singular G v2 ?_
    intro j
    match j with
    | ⟨0, _⟩ => rw [G.symm v2 v0]; exact h02
    | ⟨1, _⟩ => rw [G.symm v2 v1]; exact h12
    | ⟨2, _⟩ => exact G.irrefl v2
  · left
    refine SGraph.twin_rows_singular G v0 v2 (by decide) h02 ?_
    intro w hw0 hw2
    match w with
    | ⟨0, _⟩ => exact absurd rfl hw0
    | ⟨1, _⟩ => rw [h01, G.symm v2 v1, h12]
    | ⟨2, _⟩ => exact absurd rfl hw2
  · left
    refine SGraph.twin_rows_singular G v1 v2 (by decide) h12 ?_
    intro w hw1 hw2
    match w with
    | ⟨0, _⟩ => rw [G.symm v1 v0, h01, G.symm v2 v0, h02]
    | ⟨1, _⟩ => exact absurd rfl hw1
    | ⟨2, _⟩ => exact absurd rfl hw2
  · right
    intro u v huv
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl huv
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01
    | ⟨0, _⟩, ⟨2, _⟩ => exact h02
    | ⟨1, _⟩, ⟨0, _⟩ => rw [G.symm]; exact h01
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl huv
    | ⟨1, _⟩, ⟨2, _⟩ => exact h12
    | ⟨2, _⟩, ⟨0, _⟩ => rw [G.symm]; exact h02
    | ⟨2, _⟩, ⟨1, _⟩ => rw [G.symm]; exact h12
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl huv

-- ============================================================================
-- PART 4: Exact Scaled-Integer Verification of Psi > 0 for n = 5 and 7 <= n <= 15
-- ============================================================================

def scaleVal : Int := 10000000000

def isqrtInt (m : Nat) : Nat :=
  let rec go (lo hi : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | f + 1 =>
      if lo + 1 >= hi then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid <= m then go mid hi f
        else go lo mid f
  go 0 (m + 1) 80

def isqrtScaled (num den : Nat) : Int :=
  if den == 0 then 0
  else Int.ofNat (isqrtInt ((num * 10000000000 * 10000000000) / den))

def ln2Lo : Int := 6931471805
def ln2Hi : Int := 6931471806

def reducePow2 (num den : Nat) (m : Nat) (fuel : Nat) : Nat × Nat × Nat :=
  match fuel with
  | 0 => (num, den, m)
  | f + 1 =>
    if num < 2 * den then (num, den, m)
    else reducePow2 num (2 * den) (m + 1) f

def lnUnitLoHi (a b : Nat) : Int × Int :=
  if a <= b then (0, 0)
  else
    let S : Int := 1000000000000
    let num : Int := Int.ofNat (a - b)
    let den : Int := Int.ofNat (a + b)
    let uLo : Int := (num * S) / den
    let uHi : Int := uLo + 1
    let u2Lo : Int := (uLo * uLo) / S
    let u2Hi : Int := (uHi * uHi) / S + 1
    let step := fun (acc : Int × Int × Int × Int) (k : Nat) =>
      let (sLo, sHi, pLo, pHi) := acc
      let d : Int := Int.ofNat (2 * k + 1)
      let tLo : Int := pLo / d
      let tHi : Int := pHi / d + 1
      let npLo : Int := (pLo * u2Lo) / S
      let npHi : Int := (pHi * u2Hi) / S + 1
      (sLo + tLo, sHi + tHi, npLo, npHi)
    let res := (List.range 8).foldl step (0, 0, uLo, uHi)
    let (sLo, sHi, _, pHi) := res
    let lo10 : Int := (2 * sLo) / 100
    let hi10 : Int := (2 * sHi + (2 * pHi * 9) / 68) / 100 + 2
    (lo10, hi10)

def lnBoundsScaled (num den : Nat) : Int × Int :=
  let (rn, rd, m) := reducePow2 num den 0 32
  let (rLo, rHi) := lnUnitLoHi rn rd
  (Int.ofNat m * ln2Lo + rLo, Int.ofNat m * ln2Hi + rHi)

def checkPsiTriple (n dH deltaH : Nat) : Bool :=
  let S := scaleVal
  let DeltaG := n - 1 - deltaH
  let deltaG := n - 1 - dH
  let target := DeltaG + deltaG
  let dbarLo : Int := (Int.ofNat (n * deltaG + (dH - deltaH)) * S) / Int.ofNat n
  let sqDLo : Int := isqrtScaled DeltaG 1
  let hofLo : Int := isqrtScaled (DeltaG * DeltaG + (n - 1) * deltaG * deltaG) n
  let lam1Lb : Int := max dbarLo (max sqDLo hofLo)
  if 2 * lam1Lb >= Int.ofNat target * S then true
  else
    let (ubNum, ubDen) := if 2 * DeltaG <= target then (DeltaG, 1) else (target, 2)
    let lam1UbHi : Int := (Int.ofNat ubNum * S) / Int.ofNat ubDen + 1
    let (mNum, mDen) := if ubNum <= (dH + 1) * ubDen then (ubNum, ubDen) else (dH + 1, 1)
    let mLo : Int := (Int.ofNat mNum * S) / Int.ofNat mDen
    let _mHi : Int := mLo + 1
    let (lLo, lHi) := lnBoundsScaled mNum mDen
    let numLo : Int := mLo - S - lHi
    let m2Lo : Int := (Int.ofNat (mNum * mNum) * S) / Int.ofNat (mDen * mDen)
    let m2Hi : Int := m2Lo + 1
    let denLo : Int := m2Lo - S - 2 * lHi
    let denHi : Int := m2Hi - S - 2 * lLo
    if numLo <= 0 || denLo <= 0 then false
    else
      let bLo : Int := (numLo * S) / denHi
      let gammaHi : Int := S - 2 * bLo
      let cLo : Int := bLo * Int.ofNat (deltaG - 1) - S
      let yLo : Int := Int.ofNat (n - 1) * S - lam1UbHi
      let yHi : Int := Int.ofNat (n - 1) * S - lam1Lb
      let p1 : Int := (cLo * yLo) / S - 1
      let p2 : Int := (cLo * yHi) / S - 1
      let termLo : Int := min p1 p2
      let (_, lnUbHi) := lnBoundsScaled ubNum ubDen
      let penHi : Int := (gammaHi * lnUbHi) / S + 1
      let psiLo : Int := Int.ofNat (dH + deltaH) * S + termLo - penHi
      psiLo > 0

def checkPsiRange (nLo nHi : Nat) : Bool :=
  (List.range (nHi + 1 - nLo)).all fun idx =>
    let n := nLo + idx
    (List.range n).all fun dH =>
      if dH < 2 then true
      else
        (List.range dH).all fun deltaH =>
          if dH + deltaH >= n - 2 then true
          else checkPsiTriple n dH deltaH

theorem psi_pos_5 : checkPsiRange 5 5 = true := by decide
theorem psi_pos_7_to_15 : checkPsiRange 7 15 = true := by decide

-- Verify axiom cleanliness:
#print axioms SGraph.deg_plus_compl
#print axioms SGraph.compl_unit_edge_singular
#print axioms OrdField.hsf_rearrange
#print axioms OrdField.disconnected_strict_ineq
#print axioms OrdField.list_sum_tangent_bound
#print axioms OrdField.energy_excess_ge_psi
#print axioms fin2_non_singular_is_complete
#print axioms fin3_non_singular_is_complete
#print axioms psi_pos_5
#print axioms psi_pos_7_to_15
