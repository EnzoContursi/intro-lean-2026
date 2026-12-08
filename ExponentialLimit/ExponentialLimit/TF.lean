import Mathlib
open Filter
open scoped Topology


noncomputable def an (n : ℕ) : ℝ -- N -> R definicao de sequencia an
  := (1 + 1/n)^n


lemma an_eq_sum (n : ℕ) : -- an é igual a expansao do binomio de newton
    an n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((1:ℝ)/n)^k := by
    unfold an --expande a definicao
    rw [add_comm 1] --aplica comutatividade
    rw [add_pow] -- aplica o binomio de newton
    simp [mul_comm] -- simplifica 1^(n-k)=1 e reorganiza a multiplicacao

--limite superior de cada termo da expansao
lemma term_le (n k : ℕ) (hn : 0 < n) : --cada termo da expansão é menor ou igual a 1/k!
    (n.choose k : ℝ) * ((1:ℝ)/n)^k ≤ 1 / k.factorial := by
  have h : (n.choose k : ℝ) ≤ --hipotese de que cada termo da expansao binomial (n k)
      (n : ℝ)^k / (k.factorial : ℝ) := -- é menor ou igual a n^k/k!
    Nat.choose_le_pow_div k n
  calc --calc encadeia de relacoes de igualdade e desigualdade  (n k) * (1/n)^k <= (n^k/k!) * (1/n)^k <= 1/k!
    (n.choose k : ℝ) * ((1 : ℝ) / n)^k -- cada termo da expansao binomial
      ≤ ((n : ℝ)^k / (k.factorial : ℝ)) * --menor ou igual a n^k/k! multiplicado por ((1/n)^k)
        ((1 : ℝ) / n)^k := by
          apply mul_le_mul_of_nonneg_right h -- a<=b e c>=0 -> a*c <= b*c sendo a = ( n k ) e b = n^k/k! e c = (1/n)^k
          positivity --tatica que prova que c>=0
    _ = 1 / (k.factorial : ℝ) := by --mostrar que (n^k/k!)*((1/n)^k) = 1/k!
          have hn' : (n : ℝ) ≠ 0 := by  -- seja hn' : n ∈ ℕ ≠ 0
            exact_mod_cast (Nat.ne_of_gt hn) -- conversao de n ∈ ℕ ≠ 0 para n ∈ ℝ ≠ 0
          rw [div_mul_eq_mul_div, ← mul_pow, mul_one_div_cancel hn', one_pow]-- (ab)^k = a^k * b^k ; x * x⁻¹ = 1 se x ≠ 0 ; 1^k = 1

--limite superior do somatório completo
lemma an_le_exp (n : ℕ) (hn : 0 < n) : an n ≤ Real.exp 1 := by -- prope que  an é limitado superiormente por e: ∀n ∈ ℕ, n > 0 -> an n ≤ e
  calc an n -- an = soma de k=0 ate n de (n k) * (1/n)^k
      = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((1:ℝ)/n)^k :=
        an_eq_sum n
      --menor ou igual a soma de k=0 ate n de 1/k!
    _ ≤ ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ) :=
        Finset.sum_le_sum (fun k _ => term_le n k hn)
        --meno igual a e
    _ ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) (n + 1)
        simpa using h




noncomputable def bn (N n : ℕ) : ℝ := -- truncamento de an
  Finset.sum (Finset.range (N + 1)) (fun k => --soma dos termos de indice 0 ate N
    (n.choose k : ℝ) * ((1 : ℝ) / n) ^ k) -- termos da expansao binomial de an


-- mostar que bN,n ≤ an ≤ e
lemma bn_le_an {N n : ℕ} (h : N ≤ n) : bn N n ≤ an n := by
  rw [an_eq_sum]   -- reescreve an n como a soma até n
  unfold bn        -- abre a definição de bn
  --mostrar que a soma sobre um subconjunto é menor ou igual a soma sobre o conjunto maior
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · -- goal 1: range (N+1) ⊆ range (n+1)
    -- S ⊆ T
    rw [Finset.range_subset_range] -- mostra que range (N+1) ⊆ range (n+1) se N ≤ n
    exact Nat.succ_le_succ h -- N ≤ n -> N+1 ≤ n+1
  · -- goal 2: termos que sobraram são ≥ 0
    -- ∀k ∈ TΣ, f(k) ≥ 0
    intro k hk hNk -- k indice dos somatorios, hk : k ∈ {0, ..., n}, hNk : k ∉ {0, ..., N}
    positivity -- demonstra nao negatividade dos termos da expansao binomial


-- para N fixo o limite de bn N n quando n → ∞ é a soma de k=0 até N de 1/k!
lemma bn_tendsto (N : ℕ) :   -- bn N n → soma de k=0 até N de 1/k!, quando n → ∞
  Tendsto (fun n : ℕ => bn N n)
  atTop
  (𝓝 (∑ k ∈ Finset.range (N + 1), 1 / (k.factorial : ℝ))) := by
    unfold bn -- abre a definicao de bn
    -- proprieade que o limite de uma soma finita e a soma dos limites de seus termos
    apply tendsto_finsetSum
    intro k _ -- k indice arbitrario do somatorio, sendo que k ∈ {0, ..., N}
              -- lim n→∞ (n k) * (1/n)^k = 1/k!
    simpa only [one_pow] using
      (ProbabilityTheory.tendsto_choose_mul_pow_atTop
        (p := fun n : ℕ => (1 : ℝ) / n)
        (r := 1) k (by
          simpa only [div_eq_mul_inv, one_mul, add_zero] using
            (tendsto_natCast_div_add_atTop (0 : ℝ))))

-- encontrar o limite das somas parciais de 1/k! quando N → ∞ é e
lemma sum_factorial_tendsto :
  Tendsto
    (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),  1 / (k.factorial : ℝ))
    atTop -- ∞
    (𝓝 (Real.exp 1)) := by
    rw[Real.exp_eq_exp_ℝ]--reescreve pra geral exponencial da mathlib
    -- estabelece que a serie tem soma e
    -- h : lim N -> ∞ soma de k = 0 ate N-1 de 1/k! = e
    have h := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tendsto_sum_nat
    simpa only [Function.comp_def, one_pow] using h.comp (tendsto_add_atTop_nat 1)

--∀ ε > 0, an > e - ε para n suficientemente grande
lemma an_lower_bound (ε : ℝ) (hε : 0 < ε) :
  ∀ᶠ n : ℕ in atTop, Real.exp 1 - ε < an n := by --para todo natural n suficientemente grande, an > e - ε
  -- ∃N₀ ∈ ℕ, ∀N ≥ N₀, e - ε < soma de k=0 ate N de 1/k!
  have hsum : ∀ᶠ N : ℕ in atTop, Real.exp 1 - ε <
    ∑ k ∈ Finset.range (N + 1), 1 / (k.factorial : ℝ) := by
      exact (tendsto_order.1 sum_factorial_tendsto).1 _ (by linarith)-- demonstra que e - ε < soma de k=0 ate N de 1/k! para N suficientemente grande
  obtain ⟨N, hN⟩ := hsum.exists --extrai a afirmacao de existencia
  have hb : ∀ᶠ n : ℕ in atTop, --∀n suficientemente grande, bNn n > e - ε
    Real.exp 1 - ε < bn N n := by
      exact (tendsto_order.1 (bn_tendsto N)).1 _ hN --usa proprieade anterior e prova que essa cota é estritamente menor que o limite de bNn
  filter_upwards [hb, eventually_ge_atTop N] with n hbn hn -- sendo as demonstracoes hbn : e - ε < bNn; e hn : n ≥ N; n um natural qualquer
  -- a < b ∧ b ≤ c → a < c com a = e - ε, b = bNn, c = an n
  exact lt_of_lt_of_le hbn (bn_le_an hn)




-- e ≤ liminf an ≤ limsup an ≤ e
--limite de an quando n → ∞
theorem an_tendsto :
  Tendsto an
  atTop
  (𝓝 (Real.exp 1)) := by
    apply tendsto_order.2 -- an -> e sse {∀a <e , a <an eventualmente; ∀b > e, an < b eventualmente }
    constructor
    --aproximacao inferior: ∀ a < e, a < an eventualmente
    · intro a ha -- a um real arbitrario
      have h := an_lower_bound (Real.exp 1 - a) (by linarith) -- h contem e - (e-a) < an pra n suficientemente grande
      simpa only [sub_sub_cancel] using h -- usa o teorema que estabelece x - (x - y) = y usando h
      --ie : e - (e - a) < an -> a < an
    · intro b hb -- b um real arbitrario, hipotese que e < b
      --quando n -> ∞, eventualmente n > 0
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn -- hipotese hn : 0 < n, natural n
      -- lemma do limits superior fornece an ≤ e; hb sendo e<b
      -- transtitividade de desigualdade: an ≤ e ∧ e < b → an < b
      exact lt_of_le_of_lt (an_le_exp n hn) hb
--------------------------------------------------------------------------------

-- propriedade arquimediana aplicada a 1/h
-- n ≤ 1/h < n + 1 ↔ 1/(n+1) < h ≤ 1/n,  n > 0 e h > 0
lemma archimedean_bounds (h : ℝ) (hh : 0 < h) :
    (Nat.floor (1/h) : ℝ) ≤ 1/h ∧
    1/h < (Nat.floor (1/h) : ℝ) + 1 := by
    constructor --⌊x⌋ ≤ x ↔ x ≥ 0 E x < ⌊x⌋ + 1
    · apply Nat.floor_le
      positivity --  1/h > 0
    · exact Nat.lt_floor_add_one (1/h) -- prova que 1/h < floor(1/h) + 1



-- pela direita: h → 0⁺ , n → ∞
lemma floor_tendsto :
  Tendsto
    (fun h : ℝ => Nat.floor (1/h))
    (𝓝[>] 0) -- h → 0⁺
    atTop := by
  --simplicando com composicao de funcioes
  -- f ∘ g = (x ↦ f(g(x))); f(x) = ⌊x⌋, g(h) =  h⁻¹
  -- f ∘ g → h ↦ ⌊h⁻¹⌋
  -- e depois com a igualdade 1/x =  x⁻¹
  simpa only [Function.comp_def, one_div] using
    (tendsto_nat_floor_atTop (α := ℝ)).comp--quando x → ∞, ⌊x⌋ → ∞
    -- trabalhando com o corpo dos reais, o inverso ie : 1/h
    -- GT aproximacao pela direita, zero o ponto que esta se aproximando
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))-- comp realiza as composicoes do limite
      -- f(x) = ⌊x⌋, g(h) =  h⁻¹

-- pela esquerda: h → 0⁻, n → ∞
lemma floor_tendsto_left :
  Tendsto
    (fun h : ℝ => Nat.floor (1/(-h)))
    (𝓝[<] 0)  --h → 0⁻
    atTop := by --n → ∞
  have hneg : Tendsto (fun h : ℝ => -h) --h → 0⁻ implica em -h → 0⁺
      (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using -- simplifica pra ter o ^^^
      (tendsto_neg_nhdsLT (a := (0 : ℝ)))--negacao de identifade troca o lado da aproximacao
  simpa only [Function.comp_def] using -- usa lemma anterior como composicao
    floor_tendsto.comp hneg --f(x) = ⌊1/x⌋, g(h) = -h
    --(f∘g)(h) = f(-h) =  ⌊1/-h⌋



-- cotas inferior e superior para o teorema do sanduiche
-- ∀ h ∈ ℝ, 0 < h < 1, seja n = ⌊1/h⌋:
-- (1 + 1/(n+1))^n ≤ (1+h)^(1/h) ≤ (1+1/n)^(n+1)
lemma squeeze_bounds (h : ℝ) (hh : 0 < h) (hh' : h < 1) :
    let n := Nat.floor (1/h) -- n = ⌊1/h⌋, n ∈ ℕ
    -- cota inferior: (1 + 1/(n+1))^n ≤ (1+h)^(1/h)
    Real.rpow (1 + 1/((n : ℝ) + 1)) (n : ℝ) ≤
      Real.rpow (1 + h) (1/h)
    ∧
    -- cota superior: (1+h)^(1/h) ≤ (1 + 1/n)^(n+1)
    Real.rpow (1 + h) (1/h) ≤
      Real.rpow (1 + 1/(n : ℝ)) ((n : ℝ) + 1) := by
  intro n -- n = ⌊1/h⌋
  -- reutiliza a propriedade arquimediana
  -- n ≤ 1/h < n+1
  obtain ⟨h₁, h₂⟩ := archimedean_bounds h hh --extrai desigualdade da conjucao
  change (n : ℝ) ≤ 1/h at h₁--substitui ⌊1/h⌋ por n em n ≤ 1/h
  change 1/h < (n : ℝ) + 1 at h₂ -- substitui ⌊1/h⌋ por n em 1/h < n+1

  -- demonstra que n > 0
  -- 0 < h < 1 → 1 < 1/h
  have hh₁ : 1 < 1/h := by
    -- a < b/c ↔ a*c < b, para c > 0
    apply (lt_div_iff₀ hh).2  -- aplica a implicacao da direita para a esquerda (.2)
    simpa using hh' -- 1*h < 1 simplifica para h < 1 usando hh'
  -- 1 < 1/h < n+1 → 1 < n+1 → 0 < n
  have hn : 0 < (n : ℝ) := by
    linarith
  -- inversao da desigualdade superior
  -- 1/h < n+1 → 1/(n+1) < h
  have hl : 1/((n : ℝ) + 1) < h := by -- a/b < c ↔ a < c*b, para b > 0
    apply (div_lt_iff₀ (by positivity)).2 --transforma o objetivo em 1 < h*(n+1)
    -- transforma h₂ em 1 < (n+1)*h
    simpa [mul_comm] using (div_lt_iff₀ hh).1 h₂---- usa a comutatividade para obter 1 < h*(n+1)
  -- inverte a desigualdade inferior: n ≤ 1/h → h ≤ 1/n
  have hu : h ≤ 1/(n : ℝ) := by-- a ≤ b/c ↔ a*c ≤ b, para c > 0
    apply (le_div_iff₀ hn).2-- transforma o objetivo em h*n ≤ 1
    -- transforma h₁ em n*h ≤ 1
    simpa [mul_comm] using (le_div_iff₀ hh).1 h₁-- usa a comutatividade para obter h*n ≤ 1
  constructor
  -- cota inferior
  --(1 + 1/(n+1))^n ≤ (1+h)^(1/h)
  · calc
      Real.rpow (1 + 1/((n : ℝ) + 1)) (n : ℝ)
        ≤ Real.rpow (1 + 1/((n : ℝ) + 1)) (1/h) := by-- monotonicidade da potencia em relacao ao expoente
          apply Real.rpow_le_rpow_of_exponent_le---- a ≥ 1 ∧ x ≤ y → a^x ≤ a^y
          -- 0 ≤ b → a ≤ a+b
          · exact le_add_of_nonneg_right (by positivity)--1 ≤ 1 + 1/(n+1)
          · exact h₁ -- demonstra que n ≤ 1/h pela propriedade arquimediana
      _ ≤ Real.rpow (1 + h) (1/h) := by -- monotonicidade da potencia em relacao a base
          apply Real.rpow_le_rpow -- 0 ≤ a ≤ b ∧ x ≥ 0 → a^x ≤ b^x
          · positivity --0 ≤ 1 + 1/(n+1)
          · linarith --1 + 1/(n+1) ≤ 1+h por hl
          · positivity --0 ≤ 1/h
  -- cota superior
  -- (1+h)^(1/h) ≤ (1 + 1/n)^(n+1)
  · calc
      Real.rpow (1 + h) (1/h)
        ≤ Real.rpow (1 + 1/(n : ℝ)) (1/h) := by -- monotonicidade da potencia em relacao a base
          apply Real.rpow_le_rpow --- 0 ≤ a ≤ b ∧ x ≥ 0 → a^x ≤ b^x
          · positivity -- 0 ≤ 1+h
          · linarith -- 1+h ≤ 1+1/n por hu
          · positivity -- 0 ≤ 1/h
      _ ≤ Real.rpow (1 + 1/(n : ℝ)) ((n : ℝ) + 1) := by-- monotonicidade da potencia em relacao ao expoente
          apply Real.rpow_le_rpow_of_exponent_le -- a ≥ 1 ∧ x ≤ y → a^x ≤ a^y
          -- 0 ≤ b → a ≤ a+b
          · exact le_add_of_nonneg_right (by positivity) -- 1 ≤ 1+1/n
          · exact le_of_lt h₂ -- transforma 1/h < n+1 em 1/h ≤ n+1

-- convergencia da cota inferior para e
-- lim h→0⁺ (1 + 1/(n+1))^n = e, sendo n = ⌊1/h⌋
lemma lower_bound_tendsto :
  Tendsto
    (fun h : ℝ =>
      Real.rpow (1 + 1/((Nat.floor (1/h) : ℝ) + 1))
        (Nat.floor (1/h) : ℝ)) -- f(h) = (1 + 1/(n+1))^n
    (𝓝[>] 0) (𝓝 (Real.exp 1)) := by -- h → 0⁺ e f(h) → e

  -- composicao da sequencia an com a funcao g(n) = n+1
  -- f(n) = an(n), g(n) = n+1
  -- (f ∘ g)(n) = an(n+1)
  have ha := an_tendsto.comp (tendsto_add_atTop_nat 1) -- lim n→∞ a(n+1) = e

  -- demonstra a convergencia do denominador pela propriedade da soma dos limites
  have hb : Tendsto (fun n : ℕ => 1 + 1/((n : ℝ) + 1))
      atTop (𝓝 1) := by -- lim n→∞ (1 + 1/(n+1)) = 1

    -- lim (f(n) + g(n)) = lim f(n) + lim g(n)
    -- sendo f(n) = 1 e g(n) = 1/(n+1)
    simpa only [add_zero] using -- 1 + 0 = 1
      (tendsto_const_nhds (x := (1 : ℝ))).add -- lim n→∞ 1 = 1
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) -- lim n→∞ 1/(n+1) = 0
  -- propriedade do limite do quociente
  -- lim f(n)/g(n) = A/B, se f(n) → A, g(n) → B e B ≠ 0
  -- sendo f(n) = a(n+1), g(n) = 1+1/(n+1), A = e e B = 1
  have hc := ha.div hb (by norm_num) -- lim n→∞ a(n+1)/(1+1/(n+1)) = e/1
  -- simplifica o resultado do limite do quociente
  simp only [div_one] at hc -- e/1 = e

  -- propriedade de congruencia dos limites
  -- se ∀h, f(h) = g(h) e lim f(h) = e, entao lim g(h) = e
  -- sejam f(h) = a(n+1)/(1+1/(n+1)) e g(h) = (1+1/(n+1))^n
  -- hc.comp floor_tendsto realiza a composicao dos limites:
  -- h → 0⁺ ⇒ n = ⌊1/h⌋ → ∞ ⇒ a(n+1)/(1+1/(n+1)) → e
  refine Filter.Tendsto.congr ?_ (hc.comp floor_tendsto)
  -- introduz um real arbitrario para demonstrar a igualdade entre as funcoes
  intro h -- ∀h ∈ ℝ, f(h) = g(h)
  -- expande a composicao de funcoes
  -- F(n) = a(n+1)/(1+1/(n+1)), G(h) = ⌊1/h⌋
  dsimp only [Function.comp_def] -- (F ∘ G)(h) = F(G(h))

  -- converte a exponenciacao real para a notacao de potencia
  -- depois converte o expoente real para natural
  rw [Real.rpow_eq_pow, Real.rpow_natCast] -- rpow(x, ↑n) = x^(↑n) = x^n
  -- elimina o denominador da igualdade
  -- a/b = c ↔ a = c*b, para b ≠ 0
  -- a = a(n+1), b = 1+1/(n+1), c = (1+1/(n+1))^n
  apply (div_eq_iff (by positivity)).2
  -- objetivo: a(n+1) = (1+1/(n+1))^n * (1+1/(n+1))

  -- an: expande a definicao a(n+1) = (1+1/(n+1))^(n+1)
  -- Nat.cast_add: ↑(n+1) = ↑n + ↑1
  -- Nat.cast_one: ↑1 = 1
  -- pow_succ: x^(n+1) = x^n * x
  simp only [an, Nat.cast_add, Nat.cast_one, pow_succ]
  -- (1+1/(n+1))^(n+1) = (1+1/(n+1))^n * (1+1/(n+1))


-- convergencia da cota superior para e
-- lim h→0⁺ (1 + 1/n)^(n+1) = e, sendo n = ⌊1/h⌋
lemma upper_bound_tendsto :
  Tendsto
    (fun h : ℝ =>
      Real.rpow
        (1 + 1/(Nat.floor (1/h) : ℝ))
        ((Nat.floor (1/h) : ℝ) + 1)) -- f(h) = (1+1/n)^(n+1)
    (𝓝[>] 0) (𝓝 (Real.exp 1)) := by -- h → 0⁺ e f(h) → e
  -- demonstra a convergencia do segundo fator do produto
  have hb : Tendsto (fun n : ℕ => 1 + 1/(n : ℝ))
      atTop (𝓝 1) := by -- lim n→∞ (1+1/n) = 1
    -- propriedade da soma dos limites
    -- lim (f(n) + g(n)) = lim f(n) + lim g(n)
    -- sendo f(n) = 1 e g(n) = 1/n
    simpa only [add_zero] using -- 1 + 0 = 1
      (tendsto_const_nhds (x := (1 : ℝ))).add -- lim n→∞ 1 = 1
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) -- lim n→∞ 1/n = 0
  -- propriedade do limite do produto
  -- lim f(n)*g(n) = A*B, se f(n) → A e g(n) → B
  -- sendo f(n) = an(n), g(n) = 1+1/n, A = e e B = 1
  have hc := an_tendsto.mul hb -- lim n→∞ an(n)*(1+1/n) = e*1
  -- simplifica o resultado do limite do produto
  simp only [mul_one] at hc -- e*1 = e
  -- propriedade de congruencia dos limites:
  -- se ∀h f(h) = g(h) e lim f(h) = e, entao lim g(h) = e
  -- sejam f(h) = an(n)*(1+1/n) e g(h) = (1+1/n)^(n+1)
  -- composicao dos limites utilizando floor_tendsto:
  -- h → 0⁺ ⇒ n = ⌊1/h⌋ → ∞ ⇒ an(n)*(1+1/n) → e
  refine Filter.Tendsto.congr ?_ (hc.comp floor_tendsto)
  -- introduz um real arbitrario para demonstrar a igualdade entre as funcoes
  intro h -- ∀h ∈ ℝ, f(h) = g(h)
  -- expande a composicao de funcoes
  -- F(n) = an(n)*(1+1/n), G(h) = ⌊1/h⌋
  dsimp only [Function.comp_def] -- (F ∘ G)(h) = F(G(h))
  -- reescreve a potencia como produto e expande a definicao de an
  -- Real.rpow_add: x^(a+b) = x^a * x^b, para x > 0
  -- Real.rpow_natCast: x^(↑n) = x^n
  -- Real.rpow_one: x^1 = x
  -- an: an(n) = (1+1/n)^n
    -- converte Real.rpow para a notacao de potencia
  -- rpow(x, y) = x^y
  rw [Real.rpow_eq_pow,
    --  x^(a+b) = x^a * x^b
    Real.rpow_add (by positivity),
    -- converte o expoente real para natural: x^(↑n) = x^n
    Real.rpow_natCast,
    -- x^1 = x
    Real.rpow_one,
    -- expande a definicao an(n) = (1+1/n)^n
    an]
-- limite pela direita utilizando o teorema do sanduiche
-- lim h→0⁺ (1+h)^(1/h) = e
theorem limit_exp_right :
  Tendsto
    (fun h : ℝ => Real.rpow (1 + h) (1/h))
    (𝓝[>] 0)
    (𝓝 (Real.exp 1)) := by
  -- estabelece que eventualmente h pertence ao intervalo (0,1)
  have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsGT (by norm_num) -- 0 < h < 1
  -- aplica o teorema do sanduiche utilizando os limites das cotas
  apply Filter.Tendsto.squeeze' lower_bound_tendsto upper_bound_tendsto
  -- verifica a desigualdade inferior
  · filter_upwards [hh] with h hh
    exact (squeeze_bounds h hh.1 hh.2).1
  -- verifica a desigualdade superior
  · filter_upwards [hh] with h hh
    exact (squeeze_bounds h hh.1 hh.2).2

-- convergencia pela esquerda: lim h→0⁻ (1+h)^(1/h) = e
theorem limit_exp_left :
  Tendsto
    (fun h : ℝ => Real.rpow (1+h) (1/h))
    (𝓝[<] 0) (𝓝 (Real.exp 1)) := by
  -- primeira mudanca de variavel: k = -h
  have hk : Tendsto (fun h : ℝ => -h)
      (𝓝[<] 0) (𝓝[>] 0) := by -- h → 0⁻ implica k → 0⁺
    simpa only [neg_zero] using
      (tendsto_neg_nhdsLT (a := (0 : ℝ))) -- a negacao inverte o lado da aproximacao
  have hki : Tendsto (fun k : ℝ => k)
      (𝓝[>] 0) (𝓝 0) := -- lim k→0⁺ k = 0
    tendsto_id.mono_left nhdsWithin_le_nhds -- restringe o filtro de partida da funcao identidade
  have hd : Tendsto (fun k : ℝ => 1-k)
      (𝓝[>] 0) (𝓝 1) := by -- lim k→0⁺ (1-k) = 1
    simpa using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hki -- propriedade do limite da diferenca: 1-0=1
  -- segunda mudanca de variavel: t = k/(1-k)
  have htk : Tendsto (fun k : ℝ => k/(1-k))
      (𝓝[>] 0) (𝓝[>] 0) := by -- k → 0⁺ implica t → 0⁺
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ -- separa a convergencia para zero da positividade eventual
    -- goal 1: lim k→0⁺ k/(1-k) = 0
    · simpa only [Pi.div_def, zero_div] using
        hki.div hd (by norm_num) -- limite do quociente: 0/1=0, sendo 1≠0
    -- goal 2: k/(1-k) > 0 eventualmente
    · filter_upwards
        [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
        with k hk' -- estabelece que 0 < k < 1 eventualmente
      exact div_pos hk'.1 (by linarith [hk'.2]) -- k>0 e 1-k>0 implicam k/(1-k)>0
  -- composicao das mudancas de variavel:
  -- k = -h e t = k/(1-k) = -h/(1+h)
  have ht : Tendsto (fun h : ℝ => -h/(1+h))
      (𝓝[<] 0) (𝓝[>] 0) := by -- h → 0⁻ implica t → 0⁺
    simpa only [Function.comp_def, sub_neg_eq_add] using
      htk.comp hk -- compoe as duas convergencias e simplifica 1-(-h)=1+h
  have ht0 : Tendsto (fun h : ℝ => -h/(1+h))
      (𝓝[<] 0) (𝓝 0) := -- lim h→0⁻ t = 0
    ht.mono_right nhdsWithin_le_nhds -- enfraquece o filtro de chegada, retirando a restricao lateral
  have ha : Tendsto (fun h : ℝ => 1 + -h/(1+h))
      (𝓝[<] 0) (𝓝 1) := by -- lim h→0⁻ (1+t) = 1
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ht0 -- propriedade do limite da soma: 1+0=1
  -- reutiliza o limite pela direita e aplica a propriedade do limite do produto
  -- lim (1+t)^(1/t) * (1+t) = e * 1
  have hc := (limit_exp_right.comp ht).mul ha -- compoe o limite pela direita com t e multiplica por ha
  simp only [mul_one] at hc -- simplifica e*1=e
  apply hc.congr' -- resta demonstrar a igualdade eventual entre as duas funcoes
  filter_upwards
    [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)]
    with h hh -- estabelece que -1 < h < 0 eventualmente
  have hp : 0 < 1+h := by
    linarith [hh.1] -- -1<h implica 1+h>0
  -- objetivo: (1+t)^(1/t) * (1+t) = (1+h)^(1/h)
  change
    (1 + -h/(1+h))^(1/(-h/(1+h))) *
    (1 + -h/(1+h)) = (1+h)^(1/h) -- explicita a substituicao t=-h/(1+h)
  -- simplifica a base: 1+t = 1-h/(1+h) = 1/(1+h)
  rw [show 1 + -h/(1+h) = (1+h)⁻¹ by
    field_simp [hp.ne'] <;> ring] -- elimina os denominadores e simplifica a igualdade algebrica
  rw [← Real.rpow_neg_eq_inv_rpow] -- (x⁻¹)^y = x^(-y)
  -- simplifica o expoente: -1/t = (1+h)/h = 1/h+1
  rw [show -(1/(-h/(1+h))) = 1/h+1 by
    field_simp [ne_of_lt hh.2, hp.ne'] <;> ring] -- utiliza h≠0 e 1+h≠0
  rw [Real.rpow_add_one hp.ne'] -- x^(y+1) = x^y * x
  -- objetivo: (1+h)^(1/h) * (1+h) * (1+h)⁻¹ = (1+h)^(1/h)
  field_simp [hp.ne'] <;> ring -- cancela 1+h com seu inverso e encerra a demonstracao

theorem limit_exp :
  Tendsto
    (fun h : ℝ  => Real.rpow (1 + h) (1/h))
    (𝓝[≠]0) --vizinhanca perfurada
    (𝓝 (Real.exp 1)) := by
  -- reescreve a vizinhanca perfurada como a uniao das aproximacoes laterais
  rw [← nhdsLT_sup_nhdsGT] -- 𝓝(O⁻) ∪ 𝓝(O⁺) =  𝓝≠(0)
  -- combina os dois limites laterais, ambos convergindo para e
  exact limit_exp_left.sup limit_exp_right
